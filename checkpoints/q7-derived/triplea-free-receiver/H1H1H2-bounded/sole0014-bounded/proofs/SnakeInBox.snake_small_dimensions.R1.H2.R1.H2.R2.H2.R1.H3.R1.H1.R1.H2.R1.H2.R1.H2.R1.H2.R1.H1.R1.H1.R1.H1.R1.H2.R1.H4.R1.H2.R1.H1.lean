import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b633c668cb)) (.fork (leaf 0x1f21e43a869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10a20c02803)) (.fork (leaf 0x17a2d459835) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x104e02262))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43d86d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf21a42c849)) (.fork (leaf 0x16e29c4b837) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd214424845) (leaf 0x2023f4788e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xb7d68236)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf21041c835) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11518d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x16e25c1b817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x14621c42883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2944682d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x19a31446885)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x64048)) (.fork (leaf 0x1e22c454831) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xbcd722e2)) (leaf 0x3883906a0cc19031461044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e434839) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c23644c859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x13624c4581b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa2043e875) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225442815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x1d638c35863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c4f85f)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c230450899) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11c888)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [73, 69, 13] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1131a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x14624c43883) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc688b1)) (.fork (leaf 0x13a2544681d) (leaf 0x133836))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xb4d622c2)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1762ac5182b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2cc51893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141f5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xbfd7823a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [67, 73, 81] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 1 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e434839) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea394718c5)) (.fork (leaf 0x15a23445885) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3a05406805)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1622b45288d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x2023c4708d1)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e238468851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4708c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1c22844e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xb956b2d4)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d474879)) (.fork (leaf 0x1ce2dc53887) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22844888f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x720d414825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3846e8db)) (.fork (leaf 0x11621441803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2f45682d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11a884)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b817) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x1c236450899)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3)) (.fork (leaf 0x16e2d459833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11d88a)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e2a453887) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2344280d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2c45682d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xb0559232)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba35469895)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13225444885)) (.fork (leaf 0x17a2ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x18e23c43883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xbbd70238)) (leaf 0x1ca35462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 3 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1c2344678cd)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a626c49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1021e420839)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xb6d662ca)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1622b45588d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c4688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213424811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762dc59833) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2a452885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11e80c)) (leaf 0x3a06c0d019231844048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 1 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19e3346584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b452885) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x19626c4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x9211404805)) (.fork (leaf 0x16a2cc52835) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404))) (.fork (.fork (leaf 0xd219424829) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a444829) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a454869)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023e4788e1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xb85692d0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 2 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x2023e47a879)) (.fork (leaf 0x16e29c51827) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c42883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2f45688d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x114a27)) (.fork (leaf 0x1ba2744d81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3d877) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c43817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c23746c8a1)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x78070)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xbdd742e6)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1d636c6584b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0xf35df258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x119802)) (.fork (leaf 0x1121bd) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1151df)) (.fork (leaf 0x12e23c43883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x5a034)) (.fork (leaf 0x1e2304588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c629c528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xbb56f238)) (leaf 0x1ca33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(bitC h 29 1 2 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 3 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf21d41c835)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14624c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xb5d642c6)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe2043f85f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1622b4558a5) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x115197) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x110189) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a29451885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xc0d7a2f2)) (leaf 0x1d232462849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1d63346588b)) (.fork (leaf 0x1f22043c859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x15a29442825) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e21c07807)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23846c899)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1622b45282d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x106605408))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x2023e4788e9)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43a86d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1161e9)) (.fork (leaf 0x16a2644a885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x42004)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1c22844e891) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xba56d2d8)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 2 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a626c4a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x15229c14827)) (.fork (leaf 0x17e2dc59897) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12621441803) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0xb4561234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1d62b45582b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e25c49887) (leaf 0x130830))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1c23745089d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c2364688a1)) (.fork (leaf 0x15226448889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10e1f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0xbed7623a)) (leaf 0x19231c43847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 4 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2a453827) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043e841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744d88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xb155b2b4)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea35469895)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x19231444885)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3185309611021c41006) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x43)) (.fork (leaf 0x1822c454831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac538a3) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xbc571238)) (leaf 0x1aa31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e2384688cf)) (.fork (leaf 0x10817b) (leaf 0x122894))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a62cc49883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213424845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x18a29444885) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424847) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11b886)) (leaf 0x1822fc50841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1ec3783f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820e418821) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b45686d)) (.fork (leaf 0x1422644b889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d638c51863)) (.fork (leaf 0x19623c4688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1201c02803)) (.fork (leaf 0x17a2d459895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a452825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21d434859) (leaf 0xc1d7c23c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 5 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1ca2a452885) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5209404805)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1b235464899)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18220420839) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x17a2b45582d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f43d85d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a452829) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a413825) (leaf 0x1e23a464869)) (.fork (leaf 0x13225449885) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f4708c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xb8569236)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 28] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16e29c51887) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422444788d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f636c6989b)) (.fork (leaf 0x10e21441803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1131ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1d232454889)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444885) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6604c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c62cc558a3) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xbd5732e4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1d636c6588b)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1111f7)) (.fork (leaf 0x15229c51827) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x17a2c45682d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17626c4981b) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3783f0600bd1742d04e03c) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b235469895)) (.fork (leaf 0x1fa2043e85d) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1021f43c875)) (.fork (leaf 0x17e2f45d89b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x18e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x54028)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1822844c821) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xbad6e238)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 94 [93, 96, 90, 78, 126, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 3 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x14624c45883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xb55632c4)) (leaf 0x37c3f8600bf1742b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ce39471863)) (.fork (leaf 0x3103205409011221842008) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2cc51833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1161f5)) (.fork (leaf 0x15a29451885) (leaf 0x13683c))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xc057923a)) (leaf 0x1d2324638c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 1 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 4 5 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1b63346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ca2b452885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x6a0940a805)) (.fork (leaf 0x17a2d452895) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c236464859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x2023f4708dd)) (.fork (leaf 0x17a2d45689d) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ae35469853)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1131e9)) (.fork (leaf 0x13a2644a815) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6785f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744c821) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xb9d6c2d6)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e29c43827) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625c4a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x720dc14827)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14624c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2b44682d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e23bc768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xb3d60234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe2043f87b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b817) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1822f45089d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7c078)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15a2a4528a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xbe57523a)) (leaf 0x1ce32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 1 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 4 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1131cb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x120810))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x17a2b45288d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1422744d895) (leaf 0x108609264))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822fc5d83f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1181fb)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13225c49817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x15229444885)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x14e25c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x60040)) (.fork (leaf 0x1e2304588a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d45a875)) (.fork (leaf 0x1c629451883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e2344678c9)) (.fork (leaf 0x104a07) (leaf 0x122814))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1d22a453829) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1021fc2083f)) (.fork (leaf 0x17e2dc53837) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x14a25444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423845) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11b806)) (leaf 0x1822fc5e841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12589a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15623c4688b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2cc51893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11e88c)) (leaf 0x3a06c0c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11221404805)) (.fork (leaf 0x1ea2d459895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822f45689d) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1e238468891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13a2644a885) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023e478881)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1822844e899) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xb8d6a2d2)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 2 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622844888f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1c628c31823)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c42883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11a804)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762b45582b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x1422744c895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c2374688a1)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x73)) (.fork (leaf 0x16e2d459893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1c62cc51883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11d80a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x1d632c4584b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a2944a835) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622b44682d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17626c4581b) (leaf 0x132834))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x119882)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1141fb)) (.fork (leaf 0x1762bc568ab) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13225c49887) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x14e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xbb56f2dc)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(up h 101 [117, 69, 37] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 3 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2d83b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x820fc1c837)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x108a0f) (leaf 0xb65652c8)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c64899)) (.fork (leaf 0x1fe2043f83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1422644b895) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c51863)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xc157b2f4)) (leaf 0x3a06c0d019231044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 4 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1d63346584b)) (.fork (leaf 0x1f22043c839) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15a24446885) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd212414809)) (.fork (leaf 0x17a2d452835) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23846c859)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x17a2c45688d) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17626c4988b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x2023fc788ef)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a85d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1ce38c33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4c018)) (.fork (leaf 0x1e22c4578a9) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844c891) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11c808)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1de3446788f)) (.fork (leaf 0x1f61f43d83b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a625449883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x820e418829)) (.fork (leaf 0x17e2dc59837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14621441803) (leaf 0x12789e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10c16d) (leaf 0xb45612c0)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1fe2043f877) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762ac5188b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e25c49817) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1622b4548a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1922a44c889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1111f5)) (.fork (leaf 0x15229451885) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xbf57723a)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 1 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1ce2a453827) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12621c42883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x17a2b45282d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822fc5b83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15a2ac5188b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b817) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x15a29446885)) (.fork (leaf 0x1f62f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x13222443885) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc3)) (.fork (leaf 0x1e22c454891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xbc5712e0)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43d875) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1622a452829) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23c474869)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1151dd)) (.fork (leaf 0x18a2944a885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xb214424845) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xb7567236)) (leaf 0x1822f450841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17a2b45588d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2a04c02803)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a452885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21d434839) (leaf 0xc257d23c)) (leaf 0x3a06c0d019231862088))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 2 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 5 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318c05acc53016b311405acc3d016b15dc567401382ae004e00980b580d602d60a780b582aa02d60be80b5830202d666780b598d202d666880b5997202d60bf80b5994a02d664580b5816e02d660080b5982602d605a818d984606366198c4682ff32f40bfcc9302ff2c9464a40b580d602d60a780b582aa02d60c080b5997a02d664580b5991a02d663c80b598f602d663980b598be02d605b80b5980202d660980b5984602d661980b5988602d661d80b5987a02d605a817f8b362b4205bcc7b016f31e405bccbd016f2fe405bcbfb016f02dc0bfc59d15a1004e0ab8013802632ea0abccad02af055c6574013802605fe0be817f802e05fe654817f995605fe649817f992a05fe0bf818d988a0636631818d83060636645818798f2061e5918c7a830731a463a417f992a05fe649817f987605fe58f8c3c802f05f400bc017189505f60be817f830230d20bec17d02ff0554612417d829e05f60be8c14802701ac009414f80d6053e0a78c0280d701ac0bfc15317dd01ae035817f803e05fe0bd817f97b205fe5ed817f979e05fe5e8817f978205fe5d6817f974e05fe5838ba88027004c0bfc14f02ff05f40bfc01702ff06040bfc15502ff32440bfcc6902ff31d40bfcc8f02ff31ec0bfcc7902ff300c0bfcc1502ff30940bfcc3502ff312c0bfcc6302ff31140bfcc4702ff30ec0bfcc3d02ff30cc0bfcc2302ff304c0bfcc0102ff2fe40bfcbfb02ff02f40bfc59f15a1005e00b817f830230da00bc01702ff0554613401782fa005e00b8c1682fb053c0bec187180d053e0a7817d82a62fc20a7c06b029f060c5ef406b803e01ae0bf8bc2803f2eec00fc14f1779004e009801f98d231da009c01f0027061c009c01700270604009c1550027054c009c17f00273194009cc6700273144009cc53002701ac009cbf10027301c009cc170027309c009cc3700273124009cc4b002730f4009cc3500273094009cc150027300c009cbef0027004c0becbc302fb2f640becbd102fb15e456740139776004e0098bbc80d7060c035c17f00d72f74035cbdf00d72f44035cbc300d701ac5de401f82fa007e0c0801f82aa007e00b801f830e007e0a9801f8306007e0bf801f82f6007e626801f989e007e61d801f986e007e613801f982e007e602801f980e007e5fc801f97e2007e5ee801f97be007e5e7801f978a007e00f818d974e2eb20c3c153030f06345f9415397ce054e0a98be882fb06040bec17d187106066158181800630b20bec15502fb05f46144155983605560aa8c1c82fb005c0bec17d1831005e0c88017831a005e60480179816005e5fc801797e6005e5f38017802e2fa20bec17d03030644606417d830205f60be8bf68303061c0c0c18117c9061e0c78187830e2f320c7c193031f063c5dc41939f3a064e7cd8ba4832305f40c8c18d17e905f60c0817d82fa2f8a0c0c187030306045e54187831e061e0c38bb6831f3e6c0c7cf99174506360be818d83062f820bec18102fb05f45e44181830e06060c08bb4830f3e640c3cf971741060e0be818382fe2f1a0bec18102fb05f45d941819f2e06067ca8b9e82ff05f40bfc17b176105f67ca817d9f262e720bdcf9302f73e445cd417582ea3d420bccf4f02eb2b9c7a6400b801638d20b9c00b1c6505c60058e3082df002c717416b801638b20b4ce2b00172b7471440098012002e5a8800a82cf00240b3cb4f0015001e0048007969a002a002c005000f2d2c0034165800a05965a4800682c700140b1cb47000d0576004815d964e002a001c00500072c7400340018002000e58d800282b300040accb190005055e0008157962e000a0aac00102ab2c5400141538002054e5888002829f00040a7cb0d00050536574814d95be2bea0a5cae702972b7457c414995be05265748af6828f2b740a3cae715e905164af800a82872574005413d92b6002a09dc959001504ce4ab800a825725540054125929e002a090c91f0015047e48e800a823b246c005411b922e002a082c9150015040e488800a8203243c00540f59216002a079c905001503c6480800a81df002c077c8fd001103b600580ed91f20022075c00b01d723dc00440e9801603a647a800881cf228400340e5913e001a070c89d000d037e44c800681bb21b400340db90ce001a06cc85d000d035e42c80068193001c064c84f0009031e00380c7909a0012062c007018b212c00240c3906e000a060c835000502fe419800281771b1c00140b98d8a000a056c6c30005028e35e8002813f179400540998bc6002a043c5dd001502162ed800a8107175c00540818baa002a03fc5bd000501f6299800680f714bc00340798a56001a03bc505000501d627e800280e713ec001407189f2000a037c4f7000501b626d800280d7133c001406987360022032c395001101761c8800880b7002402dc35d00150166004805986b2002a02bc00900af0d5c005405586720012029c32f000901461968004809f0c84002404d863a0012025c31b0009012618a8004808f0c44002403f8616001201ec309000900ee002803b8602001a01cc00500730bfc003403781e2002201ac0eb001100ce06d8000805b035c0004025810a0012011c083000900860408004803b01fc002401b80ea001200cc04d0001005e0258000802700ec000400f80720002006c0350001) (ReplayFast.packedGroup 6 0x3d6c1b4c3d71eb90d9e3938ad486cb3e047c243639eb60d8e1368f5c8493092456c43618046051a09bc585159d049e0938137826e052a1afc32106bf2dcc4e4435d95ca0d7649e833486b731441adc56918a50d6667b83598c3a33e21abc61915e50d5657983558c320d56270865086a71304566434b81220d2e046834b959e0d2e56683478ac20d1e26f8584867724f45694339843e0ce6569833984420ce649e8aea854724fc151c2a315d50cde0a980b6866b271c57242898fa60a2215bce37056f1f5c71c42ab9c9a0aae72782ab85560ade15b8af0866706c4199c215035d0c8e191831e86632b44198c2f90663033c198c09306250cbe2ac832f8ace0522196c433028d0cae030832b811a0be20d2c1b9034b03dc0f241a1834a06860d08ada86472b8c191cb6110550c864e18ae4863f209c571431d85f20c6e0468acc86332dac3e143178e9a2b5a0f4c1e915a90c56569831589de0c564a3864686270294189c0af028d0c465758311911a0c461368a30825f25ec097c8431385048e09781238246052a187c6b1061f1ab4187c13d04bd0c3656a830d836207a2135c80304d72034579426584ca09ae135830d95b60c363cf8ad68197019c065430b95d60c2e55e8a34825b04a4096c12d15e10936459824c827f04fc0a542df85be2b5a184c43515dd0bae1758ae28037006c184cb0500610c1e5198aea80372b3400dc01b060f008401440d381a62b42182ca2b15d5092e171824a8417082c56b4303882a2baa180c5f70d590bfe1238ad8822b2b4c08ac111022b045417fcacd05fb13943234233877e08ce1198aea85f72bac17dc93b14550be60658ad085ef2b5c17bc6e305ef1e8c3a642f584ba2bba179cae512f109c6308827085e3146c174c9830d590b9e24b82e584aa0a3a171c99105c7262c0a642e184ca0b8612a82e1858a0b7e3718ad884732b5c11cc2390e990af649e82bd857a2b4a16ecad305bb185416ec6cb0c9d00ae0158acc85a30b4476942cf859e3c8216bc2d11da90b561688ed685a70b3c79142d19d9e0b460b28ed0859f3c74167c1671e3d09ee332827a859b0974166cad7059b0974166c255059b0994166cad9059b1b8c3a542af855e3b9a165c2af1dd10b261578eea858f2744163c9d303c7078c56a42c58ee22b62095c6ad02571adc095c12b04f50b0e42482c3908a0b0e1668ae085831b4c569415f82be2b4a15fc7970f850af649e82bd927e057a15dc235057728ac15dc103057724bc0a641b595b206d656b81b58df206d209cc61d027304e456b42b391520ace4578148855f3b8c157c0051dc90aa61e282a793c62b52151c38905472514569429d94622baa14bc8b1052f260c53c4295918e05220d0c1a1052b1b74569429195aa0a464e887228513273c144c8b710bd0a1e2b3828795ae0a1e12e8aee84f719740a6427980be2b3213bc25515dd09d63708ae484e7270457240e381c609ce2e58ad0847308e4138c61b029909be32f826f8cd20532136ca0304db2b5c136c3e515dd09a65728269928609a642289be84c313bc323425f8c0e097e2f8814c84b727445404259877a09661e28a8084af17ec12bc5eb0299094e2138aee84a32b64128ca4504a316643b8424d95a2093645a824d91620936067824d80ce2b8a125c49115dd090e0b3814a8483079c56a423f891e2bba11ccad70473184411cc6e50e9908de2a6871c841b2b5c106c219041b04bc106423595d608d65188235971a28ba119c9db04670f3456a42319f1a3e7a0c1c1831d5d08be0c18eac844f060c755421d83063aa20acc1591ad5083e0ac8d68841305646b3420782b23592101c1591ac508060ac8d608027004c67a40b5816a337a0ffc0b519b907f605a8cda83f302d466c41f7816a335a0abc157197107c60ab8cb683df055c65a41eb82ae32ca0f0c1571961005e00b8ca683bf005c652417d82fa32220ecc17d190d053e0a78c5c83af053c62d418f831e31020eac18f187d06060c08c3083a70604617415582aa30820e8c155183d01ae0358c10816f02dc5ff41cf816e2ff20a9c15317d907360a98bea803f007c5e041cb803e2efa0bdc17b175d071e0bd8bac838b3e445cc41c195d229420dfcae9141906d657381c680232b7400841af83d62b52018c031159906b61068ad6835317dc38e40a38172028e05181a995ca06a64e381a992e206a64b281a88357093c10641a98c1e06a630b814c83472bac0d1c9d11455066e1478ada8333184c0ccc61f0299065e57081979086065e424819795c6065e14c82c4832b08840cac21f032b2b3c0cacaeb032b2b4c0cac88d032b24f451541939166064e3c88a7883232b940c8c843032325ec4df418d93a206364e981e683073a940c1c0011d4d05666ae815982b2357a00bc17d002f323400bc017030505f60a7817d82fa063200bc17d002f005c631414f831e053e0a78c4282fb053c0bec17d188d063e61d818f987a0246048818f95a2063e2a58ace812302440c7cacd031f1544567418d98be06366348c72829f053c0c6c1811865053e0a7818d82aa308a0a7c06b029f053c609406b816e01ae0358c00816f2fe405bcbfb00c7018c05bc51d15a1018e03180b78a322b32009c0b50027004c67040b599a602d60ae8cd48027005c009c17d002731a4009c013016b31d405acc61016b)) (q (ReplayFast.packedGroup 6 0xb3c1f342cb85960e02167c2cf07d10b2e1658382859f0b4416942cb85960b3a168cf1307d50b2e788838485930b241f642af855e0fba107c20f06910b2616a82c8855f0b44165420f841e0aba16ac2d51dc10b461688ede841f083c76e42d587160b52168c38905ad083e10782d087173b0c1f843899d820fd2107cebf071105a6709816884130fec1ef420787fa0fda101c3ff07f1080620a840e83ef105c1c541e1881a07866ee841083ab36d420c415982b20f920e9c20f08110746104840a839f081c21141cd8406109a0e5c38d0397351c100418f997e07da0c0cc9703c101ae035818e82ab05540ea406b80d606020aac1cb03a501ae0358154839707440e5cc0f0397073c0e5cbd3039907160e581c5838a2eaa1bfc30906fd12364458ae085770aec575431d8a360c721bdc37b15a90dde1bb8ad4834b069456a411581fe0452144c163051104be0978ae48917174456d4197908a065a0f3c1e715a90c6618c8ada85cf0b9c56d4245848a2b62244c77515b1121e3b58ad88827104c575402980522b320b0c16115a5056e0ad8ad289031d1c56b447f945a2baa23eca3515d511ee3b98ad888ef1c8456a44758e9e2b5a239c74d15ad11be3a48ad688d71c9456a44618e462b5222fc00511491176004896288b7000c29f445982ca21ba22bc7fb15c111562468aee88a71224577445189262bba227c82b15c5001e003890c83cb079456a41bf84da06fa149c29315b511363278ad2883b1074575441b88362baa145c28b15b50a3e1478ada8897192456944478ca22b4a221c64715a511063258ad2819f033c568443f8e3a2b52068c0d115a10bb61768ae285df0bbc57140cd819a2b42017c02f1599009e0138acc810f04f404341b7836e10fe37c8ad68773067c1dc443d89d22b3a21dc92f060d10e64128ae2886b2afc21ac9d114f110be0b1885e885b0974577442b95ca10ae422842b928226fa043c11d010d0de6569837984e2193a136c26d15dd059e0b38378803f007c5eb4429803e2f521c6c38d1ae1109e1c68d7288470e346ba44219b96373a20fcdcb1ba110666e58dcc882f37cc6fb44159be637e2208cdf31be90e2e1c58e06881f0e2c704440d871638121c4c3891d910d261a48ef0870b0e1478c438387063ca21c0c3811e610da61b48f5686c70d8c7af437d86fa3dc2205c38d1aed10261c68d78880f372c6e944059b963752201cdcb1bad0ffe6f98dfa87fb37cc6fe43fb9be637fa1fcc38b1c150fde1c58e0c87eb0e2476543f187123b321f7c3491de50fb61a48ef487d70e1478d43e987063caa1f3c3811e650f961c68d7a87bf0e2c70743dd86fa3dca00bc01719e10f6e1b48f5887b30d8c7b040138026343a130c26115a50f5e33683d78cc205321e6c0f7079b04240a5426d87ae09b61368aea878f2bac1e3c88d14610f0e1d883c38766052a123c313048d08ce11983c3877a28aa19dc33b15c90f0656a83c1812609021dfc41915d50a8e1518ae487772b4c1ddc64907770204323433b92f20cee0ef89be83432b940d0c1a10677067c19dc33b137d0ee656983b983420ee657283b9927a191a1d7c73315ad0eb64df8ae4873f1ab41cfc6b1073f020c1cf431d95a20c76031831d8a2e0c72160cae505830ce4160c21f05810eae2728acc874f13b41d3c4e115e50e9608e814c835706ac56b437781fa0dda043c08702990e8656a83a18dce0e862a28726873f04f40a641a995aa06a63c681a8873717e41cdc5150d590e6617e8ad2872f022c0a343958dc61c9a1c9c11115990e465758391844a0e461c3841285830b044df438f843e0e3e112838f95aa0e3e4e88aea83bf1b6457241c78bfa071e2fb81e282ff14240bfc6b102ff1ab40bfc60b04dd05ee1348ae082af2b3c0abc58502af02440abc0e302af2d9c17c41538cba1ad205bc0b3028d02d66348c708027004c00bc0b5002f005c05bc14f016f063c05bc181016f055405bc06b016f02dc0a9c15302af007c0abcbd502af2f440abc15702f72b4c0bdc17b02ff2b340bfc043179d05ee00b817b829e05ee0c7817b830205ee0aa817b80d605ee05b817b82a605ee00f817b97aa05ee5e8817b959e05ee2748bce82af005c0abc14f02af063c0abc18102af05540abc06b02af02dc0abc15302af007c0abcbd502af2f440abcbcf02af13c45674017802e055e0be815798d231c200bc01702af33340abc1f102af332c0abc17f1941007e00f815782f6055e0e28157972e055e5ca8157838e055e5d3815796022ea200bc157002f005c0efc1d903bf31ec0efcc7903bf077c1c7cc93071f2c8c64a438d95ca0e366b7838d8db235b21c5caef0717380c1c5c2651c010e26762838982c63b1a1a4c34907132b8c1c4c8b11ddd0d261c4834995a20d26777834986923bb21c4ceef071322ec77643859e2a0e160038f1687073c9c1c1cae507070a8c79243819e5a0e060048f2e86fb3db41becf6f06fb0df41bfca4715b10df67b7837d86123db21b4cf5306d30da41becaeb06fb0aa47aa43699ea60da67aa89d286c72bbc1b1c36306d30da457541e783ce0df659481e486f708541bdc1b103cd0dde0dc81e486eb150c0a443739c6e0dce3e48e3886e317dc323436f8e962b5a1b6cad906db164c1b6c6ed05890a361468ada86d700140a441c38dd2070e0e18ad686d3) (q (ReplayFast.packedGroup 6 0xa4c264cb3b0515130e57184c39d26130e261829b9c6e0a6e14d8e3882db34b40b6c16d1a55131e57284c78dbe131e42383ac898b0cec14543578c2a0d5a261ce410987102c261ce5b09873ae4261ce6f0987123c261ce850987103c261c40909873c24261ceb7082900b656b802d865e00b60a4802d8dee11d2007c1ab001f082c007c00f005b00b457844c19a5a13061eb8d2a84f3152413cc54d04f309e45684161979e05860218bd082b735f40adc1c31afd04fe79f813f85c63cf2098ccf9026304c467b409d82b602765958160812f027404bc097028d04e609c813e89531ad4254c153095112e656984b995d612e649484b988fe12e6090844c896f143425bc26f0d6512d663d84b5816231e215ace4f056b0ad472644b395aa12ce0f184b396620792258cad5096317e4258c5fd09632b34258c08d03c91296258833488430cbc210ca0106dd0d4e56a8353842a0c32041c08306a719941a944198f8e0ba21bac31d0d590d4e4938352836706cc0d74353926a05320f3cad503cf2b440f3c08b03cf03440f3c02303cd0ba604882e9811a0d4a0fcc54f06e907ae28b82e8839b0c140e6c1030539053e575814f91260bea00fc1eb003f007c0a7c2d7029f07f40a7cced029f053c0e6c18f039b346c0e6c369039b073c0e6c419039b07fc0e6ccef039b34140e6cd21039b005c0e6c1f1039b342c0e6cd23039b05640e6cd3d039b0e140e6c421039b07e40e6cd39039b0e0c0e6cd91039b36340e6c1cd094b36a4252cda5094b3684252c3f9094b0fac252c3e7094b0b54252c3ef094b0fdc252c3f5094b0fc4252c423094b0ffc252c3fd094b0fec252ce45094b390c252ce41094b3974252ce59094b3954252ce73094b39bc252ce6b094b1034252ce8b094b3a1c25244b1970e09ca256c2a3075912a6332814c894f397c253ce5b094f10a4253ce73094f39bc253ce89094f3a14252c40b094b1024252ceb9094b3adc252c48f094b1054252cf09081d128e57284a39242128e19a84a3823611fa21ec0411599010e021843d887a2b32249c0890927023c0a34405865210164478aea87bf39a474143d99cd239fa1c6ce3d1ca105560aa8e5683c338f472b416f83c205ba0b4c1e102d10b566ce83de83ab0b540ea438b9b3a07520e5c1cb1b0507360e68d888703345c69843699a2e34da1b1cce919f9063e6748d02830306040c741f7880a05560aa816b82d607de0fb834987b20b561c681f9871607360e681f9870207e61b481eb86c607ae1a4814f83f2053e0a781ea803f007c249406b85aa01aa0ebc2d503ad02d616a80b489430b54249440585aa10120aac2d502a905ae16a816a83ef0b540fb43d985aa0f621c6c2d507190e2e16a838a839b0b540e6438185aa0e021b4c2d506d10d8e16a836286930b541a441f985aa07e20f5c2d503d5053e16a814e893f1ee452d449d91ae235224ac8d70ae90ede4d289a282fb28545094015876e005205ac0b502f9124e05a8c8283af075c249406b80d631fa249c06b1909053e035814e87bb0f747be449187ba3dea0bacf4502e9105e7a18174859f0b3c79d440f881e3cea164c2c9082d123e1648f0083073a3c0c1440d9d1e1032214ce8d0819109e7318e768847398473b44039cc639e2005c00b1c910fbe2018e4884130fbc10443f987de0fe21f6c3ed07f110866ca8dac883f364c6d643899b2636ba0accd4302b10cde6a183888027004c69441f18026349a0ecc1d903e105f60be83368833076419b406b80d631b20e2cba703890b465d382d088232ea416842cb85963ce2157c2af0821105e1578f02882b0abc77e420f841e3bea208c20f1dfd01ae0358c56816b01ac05a43dd9ed20f721becf6706f905d67a5817482f33d240bc42cf9e1e0b3a207cf0d059d0b2675e82c883073a8c0c1440d9d42060a117ce9f045d102e74e822e844f3a6c11344099d32089a10ece970439101e74a821c880b1014729415582aa38fa202c1551c75002e713800a8807389400541739c4605ca1ffce2102e505c670f817087fb38740b8416f9c3605ba1fdce1902dd05ae1fd816a82d338540b5415582aa05a21fdc1551c2d08266f8820887f337bc10442079bda081a1fbcdeb040d080e6f4820287eb379c10142019bca08021f8cde3040107de1f881f683c3377c0fb415582aa07821f8c1551bc10fbe6e4840287db371c20143eb9b8a10121f4cdc308090f9e6e0840687cb36fc20343df9b7a107a1edcdbb083d0f661ec842083ab36dc210415582aa07521eccdb902ab05546cd438d9b3e05560aa8d80871705546c241599ab205621c4cd5b02b1074e6ab81d2870b35540e941d19aa607421c1cd5103a1073e6a681ce839b0e0c0e641cb9a9207320aac15503950e0e6a5815582aa34ba1c0cd3302ab055468a43699a3205560aa8cfa86c733fc0aac15519cd0d260aa8cea83ff33240ff41fd998a07f20fcc34903f1063e66081f882ab05540c7434982aa330a0f8cca303e10cde65081f083df327c0f742d7993a07ba0f5c2d703d5060664c81ea82ab05540c042d7993605560aa8c7c829f055464040b5829e02d20ebc1d701690556635815582aa315200fc01f066d0b56214833684633e2411842d39f1608c20e2cb9503890b465cb81c482eb05d41ec417982f20d8a0bac17507b505e60bc8368859f) (ReplayFast.packedGroup 6 0x3c1c298c2cb1e8107f60fe859a840f34b4103c6671a5506661fb8199840e06666ed819987ca06662988198881f3ae4207c2c9081f105420745a58886169622585a58bee169613885a58aaa2b52220c44b08832dbc22045a392f22b92152cad5054b041c2af429b854a0a6e14d8acc8b430b242d0c2af081f3c24207459f99f2167e26d8cf68b070d14231455b95aa156e2c1814c8417156c105459d815204b20adcd7d02b735fc0adc15b0b3b1bbc56c41779a5a05de69581778cce05de0bb8ad88b07097c2c1c6eb08d515d6567857596ce04da2b2c6150acb18642b2c26b04e113c645584f1900e117a261c36b098722a4261c32f0ac90dae53e836b94f20dae280836b93be0bd213ac28d04eb0a3c13ac27506d72cbc22140978ab6025a128cad904a31b8c12840978ad6025e1b58096894f212457243d587aa2bba200c2a30803100418242fd85fa2b4a1a4cad5069304442af43378aea0cde2c184a6857315d415cc583098505862c181618aea0ae200fc4f1003f160c00fc161003f15d400f42af8b060aba0fbc4f103ef05840fb416b89e205ae0b0816a82b313c40acc1610691004e009815883ff004c19b406b82c201aa0ebc16103ad063e278818e816b02d40ff44a182c212820aac4f102ab05840aa42c98b060b22167c575059d0d8e2788362881f15d420742cb8aea0b2a20ac5830829083e2c1820e83ab13c40eac16103a9166e2788cec8b2b13c46774017802e342a2c9c277051d157e2af8ad489e71134279c11509e5071e0e385938bee2b5217ac27105eb0bd456b4329865212322c8c32f06dd0f164e983c5878a2baa1f9c26d07e70fcc23f410f8c1a043e0878acc8b1f2b942c7c93d032116362e48ace875313841d4c3a90b17077c35a45898a9211822c3caeb0b0f21e42c3ca0104690c2e575830b92420c2e4fe830a8b0b210c57245518cc6154632b8af28a7f018429fc34505f1149603185258a2e149629f82f887b32b541ecc3bd07b308840f44391865e0e460a4839194020b3218dc55106371b8c56a421d880e087610e831b8a520f620f8caeb03e30e440f8c3270635033604880cd80c603362d780cc83b3291453e41bd84260c320dbc091036f1c6c2924187837a061e0db8ad88027005c009c1f10027344c009cd110027004c0c3ccf7030f2cb467c40b582c202d605a8187992a061e6498187830e0762294ce910a5314a474945839db2160e2c1858595c216162028eda8b073b642c1c88b1db515d679b857589c23cd200bc01709e315d4278cacd09e313c42c1cad30b0733942c1c10f19c515d667285758c1a338a278cce309e317f46724161959e05865e88161979e05860b084f189e22b4a009cd090025076625081d88a4f33e4293c62519ed0a6e14d85278a4e2b82288c0630a2115c6569857189ca15c62fc84428adf2d0420d44a592ce12961d284a48adb31442b6c09718a50c6e1928146838f17e40e3c31b038d15a671b8569854238e22b1cad30ac711342b1c44b0ac7133c2b1c5fd0ac5091e1238ad88acb10b456b4563959a158e030855c82731d0c09cc1390359026e5bc8a7e812b025404dc09b028d007600e81468ac30e040e5455f811a078a1c9c067072713941c9c3930abb13bc2aecae10abb13942aecacd0abb02342abc4f10aaf1394176cacd05db0a6401342eb85d60bb659e82ec8aab084c56b4551836e154637181ae8a972b642a5c27b08f513864be8ae4836703dc0d9412b92fe04ae09584e18be613822a0c5f9159914fe1a28ae28a7b0994577453b95d614ee4ff847e8a73036c16641b9837214e607e81ae89a70bdc26945379c9e14de59f8e4c854b38dc152c2a51c7114d656d8535893214ce12e828e8a6335f4298c1b71afd148e56a85238a462b4a297cc7b0a5f162c63c44cb87e2132e69a84cb87b6132e2658da08a5b3bdc296cef90a570d3c295c34d028d0d7e1af8ae48a5339f4294cb431cf5149e71b85278f9e38e2292cad50a4b03fc0f1452386f2148e1b385238dca148649285219266053208dc11b05ed0ac672782b18562393228fc33d0a3f0c4c067451d80c6147645a8510895f1c3c257c71914f10e6e3c8839a85a30b44257c4af0389146618985068a2713d4289c6ad0a2316dc17c40d585f2035659180d48a1b034c286c2f90a17008c19e450781a6141e58980d08a0b2b4c282c4470a0b110c282c93304e1140e223850396e61102065c8b5019722c4065c8b30197032c571433d867a140e1a081468a03290c26a42db9cfa0b6e16d8e7a89ff00140a344fd853e13f608b802689f729e427dcb81150506666c58da48273066409cc009027113e60b2814889d3042c274c10709d313a435644f7924213de4ff830689eb018c27ac1890d5913ce04386b489db021c35944eb84ae1132274c515159913864b584e192fe053226dc62d09b50b6673e82d985b239ea025c04b0415137609d831e891f33e4247c12719ed0ae672d82b99cde0ae674582b988160ae675c82b9891e0ae620782b99e120ae620a82b99d6e0ae620482b99d0a0ae674382b99cfa0ae673d82b99cd60ae616c82b99caa0ae60a382b99c9e0ae615c8e4c89b718940a644d99e7e13661e18f3c89af22c457144d595de134e12a8ad889a3210c0d044cf95a6133e22684cf96b6112a266c6fb08e9132e0e78d868993)))) (q (q (ReplayFast.packedGroup 6 0xbc622182f1959e0bc656982f195a20bc627282f1959a0bc604682f18a7e0bc619582f1916a0bc64bc82f195820daa0f5c0f103d70a8c0f5c25103d72b440f5c05303d72b8c0f5c9d103d72bac0f5c71903d71c4c0f5c3c503d70bc40f5cad303d72dcc0f5c92503d70db40f5cadb03d708840f5c41b03d70b3c0f5c1eb06eb16dc4bc41eb84da07ae4e881eb95d607ae11081eb847207ae56981eb84a207ae02981eb95c607ae07181eb8e1207ae38981eb85ea07ae56c81eb83d6152a1b6c5d1159d0c9e2e88ace85e30bc4193c5d1159d0bd656882f586620bd619e82f586820bd6045844085e30a8c178c3c505e32744178caeb05e3088c178c41b05e309b4178c0f105e3038c178c71905e31c24178c71305e32b6c178c19b05e31754178c23905e30bc417ac47308590bc614582f183be0bc608282f18b220bc625482f195b20bc61728aee84a31724567423981c608e63de81f58a7a0a3a0f6c9df03db2b640f6c53d03db0b140f6ca5d03db10b40f6c33503db021c17b41eb948607ae1ea823880a7038c029c9d100a72bac029c71900a71c4c029c5bf00a7014c0f5cacd03d707b40f5c1eb03eb077c0fac5d703eb174456741ed80a607b656681ed916207b638981ed8e1207b638c81ed93a207b64ef81ed8b7e07b607181ed95d607b60f681f595b607d62eb81f58baa07d611081f5930607d60ef81f595a607d614781f595ca07d629e81f5908607d656081f586be07d656781f589ca07d622381f585ea07d61b581f5810e07d628081f58b8611ea0f6c5d1159d014e4e8805380a607b656b81ed95d607b610b81ed81c607b60f681f58a6a2bba0f6c5d1159d014e02981ed8ba22b3a029c3c500a71c4c029c70900a71c64029c9d100a72784029c9df00a716fc029c1ed00a707d4029c98300a71634029c0e300a72bac029cadb00a7175c029c22100a7077c029c58b00a713d4029c28f00a70dd4029c2f100a714f4029c05304a30b9457740539306014e458805393be014e56c805384f6014e029825195822b92029c0d300a70944029cad900a72784029c053064f2994193cacf064f0cbc193c513064f048423a405381a6014e029832795a20c9e53e832786da0c9e1a1832782920c9e0b285a483eb038c0facaeb03eb085c0fac1f5064f14d457741f58ba22b3a0f6c58d03db16fc0f6c0e303db2bac0f6c11103db0c9c0f6c21703db07b40fac1f509870a3c261c5d1159d0c9e2c683278b7e0c9e071832795d60c9e2ec83278bb60c9e56d83278baa0c9e110832793060c9e5698327851e0c9e57283278a7a0c9e421832795820c9e1d6832788560c9e151832795c20c9e20d832788260c9e1678327959e0c9e1368327864e130e2e484c386de130e23984c38472130e56884c3865e130e26185dd8a02177602f85dd800a16922edc5d1159d176607185d995d617660ef85d98bae17662e88ace8baf2b6c2ebc221051516fe57585bf8bae16fe56d85be8baf174456740e381c62b3a2d2c0d30b4b2b442d2c4290b4b051c2d2c0a705890dd62d2837585160dd60ef83748bab2b6c2eac5a50b3513a628a84e88b1b02342c6c58d15a114ce24b85328b0b16140d045d392760eb22c8c97915c9144e3ad859089e717f427942cb916a144a0bac2cb02e9005e00b8d248b2b005c69140b5816a16522d2c0e3159d04663068119959a046608c85a58c122b52071c5d301c7038c56d455b8f02156a292c5a515a504e61368138894b25cc252451f8a3e2b42274c52515a103fe07f84e88947128c57542e585ca2b6a0d9c1b315a914fe29f8ad08b13162456a41b983722b52258c5f7096113c652084f08803274c200409b81362a0a0dec1bd15a913d60ef84f48a0f141c568409d813a2b4a168c2d1159913462e084d1930613462688ae48b9b070c12445cb8e62140e2818ad28b870b9c57745c1958a2b922dfc49915dd099e73582679cda099e1338e66852b230c14a437385360dce1b98ae28b7b172456842a7878a0a9a2ddc5d115b516e62e88ada8a3335f428cc1871afd110628c8ad081bf096c06fc0df14f110662208ad2871b023420c42679cca099e29b838c841709b4105c32f04170374105cad704170524105c215041706c4105c267041511be56b846f865e11ba20ccacd0833139c20c45b780c616de03386ac8b6b3adc2074419811a106656684198a2e106205bc0a7016d16be11785af881e16be75b85ab881216ae11385ab8a523a0225cc4b90951164656b85918b5616463b385908217041c085c10b0b5f03fc2d7c1eb159916b619784748b5722ac0ec455b9486156a240c32f090108de302823686570cac568404d959a0136083804d80c20136020804d85320136046802680970134025410f8962043e569810f821e0d4a194caeb0653088c194c329082506de1e281b6810303d4040c0810299169e4598a7c8b37087c2cdc19f05151586031856180ce158603085618d5a15863058acc88532b44214c2f90853034c214c34306250b3e20982cf8092106a164c97915c907ee13681fb83f611ba154c2a90593274420d42af88520abe74482af88160abe75c82af9d0a0abe20482af9d6e0abe16482af9d020abe20382af9d6a0abe15782cf859e15867828f0884871304121c177048508061f88201840215866ed85618716158610385608a63) (q (ReplayFast.packedGroup 6 0x2bac2ecc78d0869172e24b8aee8b5f038c147446b9cbe11ae20180b286e30dc4569440f8232103e083846a853f0dfc14fc97915010436566810d853e0436086802687ab182c1eac5f3029902ce25780b39cbe02ce72d80b39cea02ce74480b3881602ce0c180b3881e02ce19b80b39d6e02ce05983d48b4f2b842d3ce670b4f0ad411342fb910e0bea2cacc510b2b2c846294441895e11021efcadb07bf087c1efc19f052508761ef821c8a33172456741d7816a075e2e181d782b6075e14d81d7895e075e68281d79a3e075e69c81d78706075e6c581d79b4a075e1f281d783ae146616b851983fa146668085199a36146669a8519839e14666c385199b4214661ed8519840614661fe85199c86146656c85199bb6146625a851987e21466035851987f614660c085199c8214661b185199cb614661c085199cde14660e585199d1614661c58519830614660b4851983c2146673584419d0e16ba0ddcad9037706ec220cad90883029417f435586aa2b4a211c0630847145c211c2f515c50e5e15a839785620e5e1e68397872e078a113c0b5044f004c113c017044f056c113c29b044f12bc113cd3d044f0e14113cd8f044f36a4113c389044f0fe4113c3ef044f344c113cd07044f347c113cd39044f0e0c113cd8b044f3694113c3eb044f0fdc113c3ff044f3914113c427044f063c113cd1b044f34d4113c1cf044f361c113cda1044f0f9c113c3f5044f0ff4113ce43044f397c113ce73044f2b4c113c1ff044f0fc4113c3fb044f3904113ce5b044f39bc113ce8b044f060c113c2b7044f3954113c529044f39ac11341ff82b607fa204c78108810dce3c885a685ab126416ac88d08fd0ade05a82b7802e0ade00982b7895e0ade14d82b782b60ade20f82b79a7a0ade1c282b79b1e0ade6d482b787f20ade1f782b788460ade68982b79a0e0ade68f82b79a720ade1c182b79b160ade6d282b787d60ade1fb82b787fe0ade72282b79cba0ade73982b7881a0ade56982b7831e0ade68d82b79a6a0ade0e782b79b0e0ade6d082b787ce0ade1fa82b787fa0ade72182b79cb20ade73782b79d160ade20582b7881e0ade75b82b788120ade74382b79cd60ade72a82b79c820ade1fd82b787e207fe1ed81ff85aa07fe6d881ff839607fe098816d86c60e02009c017002707fc009c01302db081c56c4013802e004e0ff8013802605b60b68d44802f02d400bc017056f341415bc2b706e72b5c1b9c59506e704c468842b7816a0ade00b82b79a0a0ade2ca82b786b2344a0adc15b056f146456a429b86e60a6e570829b85360ade15b8ae283ff34f40ff40eb81de03ae07585cb95a6172e138850288772bac21dcabd0877273421d40b5816a170e0718cbc8ad3075c2b4c2d70ad307bc2b4cc930ad312d403542b7856e15a62b48acc8b7f172c09b45b58dc616d63be84608b5b168c12d45a595aa16963c785a58a9210fa2cec51315c9166e4b5858c8b2f036c0a445918a7a16463cb828c8b1b290c53e436b95ae0dae29e836b86d6163626185ac8ac33bdc2b0c2951df114de1e9841c8a630e0c298c1d10a633514298c16d1a69144e1128513959e144e110851384c22b5226ac597090d134e20a84d3841e134e784853089970f4c11f445d930e1172261ca4509a9098656982619282098636982618bee09821cbc093072d089e74282279d02089e1178227844e16d221bcad9086f2b5421bc1e9086f094421bc3c1086f0c4c21bc3cd086f10dc17f409f813e130e04286b4895f3acc257c4a71d6111de1c3847689131e24244c78109130b9456c4481854e12061de84fa82f7077c0bdc38702f511ee08c847b895e078a23bc47715c9032655f88f0818b2b5c062ca01018b0324062c0c5090111de4228ae088e709b4239c2a308e7288420d444181ea11065af84a881eb1ac407ac6ad01eb03d413d443d83be10f636a828a87ab39541eac40907ab39c474243c584ba134a1c8cac314f10dd656c83759bb20dd610384ca864f1184193cb7108ed0bc612e82f187222b5a176c43d05d908de57582378b8200c64468304805300c4014cb05005107ae11b8ad482570184095c06702572b34095c063025704ac0f5c56103d709ec358412783d6049a019cad9006706c4019c2ff006700cc2ce42eb95d60bae1c3830284a32b54128c1b104a30dec128c3c1072d01a62a180698a8a01a60268ad480bb2b8c02ec05d00d301a417541ed8b362b6a0f5c00909b503b60268ae28167399c059c5371cc900f601e80b395b602ce2e88ace807b274401ecaeb007b00f4059c49915dd029e082833480a72b64029c0ed00a7290c2a5403d95ca00f64bc803d93a200f6575803d864e00f656d803d844200f61e2803d85e200f620d803d84da00f6167803d882600f6128803d95a200f6071803d851600f60ef803d847200f60cd803d95ca00f60f5803d80a600f6571803d8e3200f6384803d8e2600f62db803d85ea00f60f6803d807a029e28380a7819e029e045833c807b2b4401ec0a7007b02cc01ec33d007b051c01ec03d05f107b60f6848885e30944178c32705e32b6c178c0e305e32744178caeb05e30884178c28b05e3077c178c19b05e32b94178c1eb05e3014c178cae305e31c64178c71305e30bc41bac38706eb2b841bac97906eb2b941bac84506eb2b041d642f1889a) (ReplayFast.packedGroup 6 0x16662e8828e8b032b04572456b895e15ae2b5858189322bba2b5c0e30ad712bc2b5cad70ad7086c2b5c5d1051d083e23b820e8843174456d405b9d26016e571805b80b6108616d842189b2108229ccc510a73025c62944af8ba22b6a00dc01b15c911ae27a82f888832244220c88d060510860598416882b078420ace71082b099c20ace8b0829107e56b841f8842052220ac18308810dd6090836e86d30f941b4c3e706d336cc1b4cda106d30d641b4c59706d30d8c1b4c369039d0c3e1fe849a86032afc14b40b798f602de05b8c7885d7344c175cad305d734d4175c1cf05d7165c175cda105d70f9c175c1ff05d70fd4175c3f105d70ff4175c3fb05d7126c175c57f08d50b860e7859685bf314416fc56b18a509e61fd857e84eb10b413ac25505bd00a60148acc841f0a8c1d6417583c205d6738817584ce05d674281758b5605d6740817585c605d62038175882a05d62b781759e1205d610781759e0e05d2132c2710ca505d67a381748037006c56040e195d6038611280e19112038644880e18af6038657080e185d6038613682cc81b7097406dcad701b7052406dc32f0a71006e421801b8036036e2a680db959a036e2a980db8a8a036e18080db81b6038603180e184f2038603080e184ea03864bd80e18536038656980e195de038659d80e181c603862c080e181c20996178826595d609961128265887a0c3a070c8a701c323c4070c0e1063d036e18080db9086036e00d80db8a92036e2a980db8a8a036e04880db95de036e13280db86ea036e12a80db84ba036e56c80db95ae036e37180db81c6036e2c080db8aee036e17c80db81a6036e1b780db916a036e47880db81b60b860a482e18b320b8607282e086eb174456d430180360c063c283018ef60c0656d830195b20c0612a8aee846f2bac11bc93d046d0a6e369830082b7056c1ba42678536099a0fec5c303f90abe25782ae8403056c1004337895e0cda15cc4af057105862578160803f170c00fc29b003f12bc00f41f782b607de2e181f7853607da0b5c15b02d7170c0b5415982b605662e181588303170c0c0400b8536002a0aac15b02ab170c0aa41e1853607820eac5c303ab056c0ea43ef85360fba0e5c15b0395004e009841f82b6107a1c4c15b0713004c1c4459782b6361a2bfc29b1c8115be2578eb4802f005c69e40b5816a341a289c0171a7d140e0ad8d8a894b056c6c7449b8536390a22ac29b1c890b8e2578eb681d712bc75c4051816a341200dc0eb0037006c028caeb00a32b14028c05105c72bbc171cb5505c70b8c22ac0e308ab15fc22ac5d108ab0a3422acadb08ab077c22acb2f08ab2b4c22ac93d06e10b8e07582e380360b8e57582e3958a0b8e02882e395de0b8e5aa82e28037006c22ac06308ab09e422ac97b08ab09d422ac4550937089424dcad309371b4c24dc5f709371ab43c6445584ea1156075845595821156028845589360b8e07182e38ba20a3a13ac5d115b5006e2a4801b8122006e00d827581c60be2028c8b10a05006e560801b803601464bd8051916a014607580518a0601465778051884a014656c80518ef6014602882758ade09d656b82758b7609d6112827595a609d62fb82758da609d2028c0e305c5006e560801b81c6006e22a801b81d6006e45a801b8a06006e421801b95de006e2e8801b95b6006e112801b95a6006e5aa801b851a006e0ef801b8036014649e80518afe129200dc8b50037210c00dcaef003703ac00dc50300372d5400dc54d0037115400dc5d100370a3400dc1df0037152400dc0910037034c00dcadb0037089400dc51300372b8400dc05100370d0c00dc449003715fc00dc4a500370a8c00dc01b0b2f051c29bc3250a6d006e0c2801a894b0eb4252c3bb094b1294225456f8436122a281c37f0a0725dc281ca7d0a071c4454143bf8ade0efa22ac0e305c72bbc171c2e308ab126422ac5d1051d0b8e2e88ada81d703ac56042758d6a09d633282758afe1412075c5d101d72b6c075c5af01d703ac13ac27505c70b8c22ac0e305190b8e57582e383be0b8e59782e38b1e2b4a13ac54504eb154c13acaeb04eb223413ac27505c7125c577427595d609d64218275916209d6064827595d609d64bb827593a209d65418275846a08fe072859681d7210c075c5d101d72b6c075c5af01d72ce4075c22501d72b4c075c0eb047f018c11fc279047f25ec11fc6d3047f17dc11fc6b3047f038c11fc57f047f09d411fc503047f24cc11fc08706bd03ae2e880eb95b603ae2d780eb967203ae11280eb843603ae56b80eb8b9603ae28980eb95c203ae2a480eb8aa603ae2a280eb8a9a03ae07180eb908603ae04880eb85f203ae06980eb81d608fe45a823f868608fe19f823f823208fe577823f803608fe0a3823f87a608fe2c0823f847e0b8e1a788f080372b3400dc021003503ae56980eb908603ae04880eb851a03ae17c80eb83be03ae45a80eb8b0203ae2bf80eb91e203ae22180eb81d60b8e28282e3852a0b8e49982e392ce0b8e22a82e385c60d7a2e5cad30b97210c2e5c9770b9722c42e5c78d0b9729f42e5ca790b971c542e5c9df0b9715fc2e5c5030b9709c42e5c13306bd0c3e190830f875a0c3e080830e8b5f17442d7c5af0b97172c45845d983be0b2a2e5cadb0b97172c2ecc9770bb32bbc2ecc4990bb3))) (q (ReplayFast.packedGroup 6 0x20e3578083916a033203ccacf00f32b3403cc16100f32b6c03ccb3b00f3168c03ccabf00f32b6403cc1a300f307e403ccacf00f32b3403cc54700f3046403cc16100f32b6c03cc5a300f3070c03ccad500f32b4c03cc21f00f301e4041c10b0107038c086407982ca01e60e1807995aa01e60b0807995b601e65698079843e01e6048807995c601e60718079852601e628380798a1601e6142846a80d30584034cadb00d32bbc034cf4700d33dd4034cf6300d32bac034cabf00d30b4c034c36500d31244034cb3b00d33c14034c2cd00d33514034cacf00d3168c034c1c300d32b54034cad300d3087c034ce1100d33664034c01300d3344c034c09100d32a04034ca7900d30a5c034c19300d3035c034c07900d32b8c034cc9500d30aa4034cad700d336cc034c13100d30144034cd1f00d3144c034c38500d31294034cda900d30fa4034c20900d30fbc034c069010712d4041c1b101071284041c1af010705b4041c2d70107041c041c109010705dc041c1fd01072b34041cd3901073404041c54301070e0c041cd1b010731a4041c5610107140c041c199010734d4041c06b01073694041c3ff0107073c041c18101070f94041c4550107165c041c36301073684041c3db0107080c041c20101070ff4041c3fb03b101a60b08069838601a656d806995c601a65778069967601a656c8069948601a6034808395a6020e56d808395aa020e10f808381c60a4a034caeb00d32234034c16100d32b6c034c5a300d32afc034c1c300d32b54034cad300d30244034c1df00d30a14034c08300d30b2c034c06905b7013416dc3d505b70c2c15942cd82c20b3656d82cd83860b3657782cd96760b3656982cd95aa0b3656d82cd843e0b360cf82cd81c60a4a154c58705530acc154c14f055301a4570407998a601e616f807980f20aca14fc2d9028d01ee03d841084c322a4237420d99f208360938cf682eb376c0bac42702eb344c0bacad302eb075c0bac2eb02eb0b6c247405b9d26016e206805b89b2016e20b805b95c6016e296805a82db04240b6c21502db0f340b6c12302db0f840d6411f8a5a047e0b18560810722d4041cae101072bac041c09101070be4041c51101070cac041c5b7010704ac041c6b101072b34041c083023f12fc08fc4bb023f11f408fc11f08ad02ce72d80b3802602ce1f680b3802e02ce1c280b3894a02ce6d480b387d202ce1fb80b3801602ce72f80b3880602ce7a380b395ca02ce059816d82ea05b620b816d82d205b609f816d871605b6293816d82da072a0b0c5d1159d016e02d816182c2052a0ecc57f03b3126c0ecce5f04c1070e00d8ace803b007412341a3915207620cbc2fb15d504360ef829281f322d407cc8b101f30be407cc5b715c5036e0eb841680bb22d447840038a5a000e0018560805f07f4017c2d7005f07bc017cc95005f14bc035401b8f1a006e2a6801b959a006e00d802f95c600be030802f8a9200be048802f805e01761a2805d81c60be2017c421005f00bc02ecaeb00bb153402ecacd00bb006c02ecae300bb018402ec54500bb024402ec9d100bb2b9402ecabd00bb053c02ecae100bb223402ec31100bb073402ec1a300bb24bc02ec93d00bb2b4c02ec29f00bb010402ec2ed00bb03e402ec40f00bb013402ec10d00bb16b402ec97900bb156c02eca7900bb2b6402ec8b500bb0acc02ec27700bb070c02ec58700bb109402ec20d00bb01740a5402f88be00be01780db81b6065e577819784aa065e3bd8ad881b7036c57740e18082065a06dc09101b7152406dc01b01b72b8c06dc54d01b72b3406dc0db01c3038c29f40db88be036e01780db8122036e2a480db8036036e57180db8a9a036e56680db80c2036e57280db895e036e2a980db81b6038612a80e195b2038612e80e195ae038637180e192f203861b580e1916a038607182f881b7117c06dc49901b7024406dc54901b7006c06dcae301b7153406dcacd01b7018406dcae501b712bc06dc02f01b72b4c06dc22501b7038406dc97901b5038645a80e181c60be206dc25d01b72b5c06dc55301b7151406dca7901b729f406dc43501b7130c06dc0e101b7036c154c32f055323c4154c2cd055311dc154c26d05510dae1b58a7c895f2b94560445f8ba22b6a017c78d005f0244017c549005f006c017cae3005f1534017cacd005f00bc22fc0e30a7d00be017845f8122117e2a4845f8036117e571845f8a9a117e566845f80c2117e572845f957a117e4e8845f92f2117e53c845f916a117e07182f8884b173456c441d902a117a017c78d005d0cf614a833c86f3077c1bcc6db051900be2a6802f959a00be00d802f95c600be030802f8a9200be048802f805e0de61a2837981c60be219ecaef067b109426542618806016a017c4af005f00bc130c49915dd00be071802f95ca00be2c0802f8ad600be2a6802f959a00be00d802f95c600be030802f8a9200be2a9802f8a8a00be048802f8b3200be130802f95c200be17c802f959a00be14c802f95a600be369802f8bee00be4bc802f80c200be45a802f868200be53e802f94f200be153802f93be00be577802f8a0e00be1bc802f867a00be189802f804200be56c802f805e10762cd841d808a14121bcc16506f30f4c1bcc32506f305241bcc41d06f329041bcc2a306f116662578599844a) (q (ReplayFast.packedGroup 6 0x1ee1fa807b87fa01ee24d807b9cbe01ee739807b80d601ee0c0807b86c601ee68e807b9a6a01ee0e7807b8b2e01ee6d0807b87b601ee1f8807b87f601ee2bf807b9cb601ee737807b9d1601ee0c1807b810601ee0eb807b80f201ee03d811e82c32b3c0b0c5d115b504961bf8125888a2a02086cac115c9035e53e82f2819b2b0457240838816020e11780838a523a1203cc0eb00f307dc03cc15500f339b403cce8700f316ac03cc21d00f30b8c03cc56f0b4100661d6801984e600661dd801988960066092801992e20e92008c019002101a60b0806995b601a60348079892e2bba034c16100d301a403ccadb00f31264577406995ca01a6048806995a601a60e1806982c201a6575806995b601a655f806980d201e62d980798f0201e656c8079959e01e66ed80799eea01e656a8079843e01e603c8083854e020e06c8083836e020e1638083939a020e0d280838212020e12180838122020e0e1808395a6020e1bd808395ae020e10680839a8a020e7b1808395de020e0e1808395aa020e0b0808395b6020e5698083843e020e1528083959a020e2a180838ac2020e048808386f6020e6d88083992a020e25a808395ae020e1ad8083834a020e169808381060336248836481070584041cf0501073d1c041c4d901073844041c1c301073664041cd1301071284041c2d7010707f4041c0b50107347c041c51301070e14041c4a5010736a4041c3e901070fdc041c3ff01071154041cd3901070e0c041c50301073694041c3e501070fd4041c3fd0107126c041ce5f01073404041cd1b010734d4041c1cf0107165c041cda101070f6c041c3f101070fec041c57f0107396c041ce750107004c041c3ed01070fbc041c4030107105c041c415010705a4041c38b0107072c041c38101070d8c041c181010731a4035407981c601e65698079838601e60b0807995aa01e656d807995d601e655f807980d201e63c0807995b201e62d98079959e01e604180799a8a01e64468079992a01e616980799ec601e67ba8079843e01e670880799a2601e6577807986ca01e659d8079892201e614980799e8e01e60ef807980f2033656b80cd8b0e03361e380cd860a03360a780cd839a033649780cd95c2033673380cd8982033606680d78552135a066c92f019b0a8c066cad7019b36c4066cf47019b2234066cad5019b2b6c066cad3019b087c066ce11019b3664066cd13019b0244066c09b019b0dfc066c0cd01af2b3406bc04d01af010406bcae301af210c06bc12f01af23c406bc13301af15dc06bc5c501af039406bc1c101af127c06bc7b701af02ec06bc10701af057c06bc4db01af06bc06bc18708e902ee05d87b2819b376c066cad9019b12d4066c4a1019b0b5c066c1fd019b02d4066cd1f019b144c066c385019b1294066cda9019b0fa4066c3f7019b0ffc066c455019b34e4066c383019b140c066cda5019b0f94066c3f5019b0ff4066c49b019b397c066ce73019b004c066c3f9019b0fbc066c427019b24bc066c35b019b3c14066c88d019b150c066c54f019b07e4066c561019b08fc066ca41019b0324066c59f019b26b4066cc69019b3cfc06d4079833a01e60d380799e0a01e65758079911a01e656c8079896a01e66ed807995aa01e610f80799b3201e60488079826201e60d98079836201e60d78079820e01e60848079828201e6566807989b201e62a180798a9e01e620b80798ac201e603c80cd8b2a03362c380cd878e033618280cd83f2033615980cd829e03360e680cd925e033604d80cd95c2033673380cd848603361bf80cd847e033652080cd85fe033606480cd829a033605080cd8152033642180cd85a2033615580cd98d20336749801e81072b6c041cad501070f7c041c25515dd01e66ed807995b201e625a8079894201e616b807983fa01e605a80799a3e01e62898079870a01e625280799b5201e668080799a3601e669d80798a6201e628180799b4a01e61f5807987ee01e61ff807988aa01e6009807987f201e61f7807995d601e66d98079835601e61f2807984da01e61fa807987fa01e624d80799cbe01e62018079846a01e62bd8079912601e6634807998a601e621d80799cce01e612180799ce6075a034cae500d33c14034c2cd00d33514034caeb00d32b3c034c16100d32b6c034c5a300d32afc034c2d300d33d8c034cf7500d3070c034cad500d32b4c034c21f00d33844034cd9900d3004c034cd1300d30244034caef00d30d94034c49100d33d1c034c06900f30a9c03cc0d900f3063403cc2c700f3273403cc2a500f3061c03cc11900f303dc03cc10900f32b3403cc4d900f3090c03cc54700f3150c03cc41700f3005c03ccc9500f3158403cc38500f3129403ccda900f301e4041c4b501070dec041c4a101072b5c041cdb101070b5c041c35b01070834041c3e9010707f4041c05101073404041c2090107347c041cd1b01070fbc041cd39010714c4041cd350107140c041c1990107073c041cda501070ffc041c59701070f94041c45501073684041c3db0107080c041c3fd0107126c041ce5f0107100c041c083019b376c066c3f1019b0fec066c57f019b396c066ce75019b1054066c169019b0e2c066c1cb019b0e04066c363019b0604066cc6900d5020e11e80838346020e20f80838ec6020e3b0808394fa) (ReplayFast.packedGroup 6 0x3dc027c109009f1364027c417009f013c02cc79100b31e2402ccc9500b3384402cc18100b30164032c93d00cb24ec032c5a700cb2b84032ce6700cb10dc032c2b1044d0166567805986b6016656c805995aa016663480598ad201660fe8059836201660878059819a01665728059840601666ed80598426016644680599e0a016659d80599b3201666a28059821a0166014805985aa01661d680598e8a01664228059826e016657080599cce016627281c2809f2b54027c0cd009f06f4027c109009f06c4027c10f009f084c027cae5009f25e4027cb3b009f0434027c1f9009f0c24027c431009f119c027c465009f10cc027ca7d009f0f34027c123009f0844027c251009f013c02cc8e700b312b40b3404b819a012e4e8804b95aa012e109804b959e012e577804b911a012e572804b92f2012e086804b9676012e4e6804b854e012e251804b846a012e56c804b8362012e0de804b831a012e087804b9616012e566804b8406012e0b6804b80b2012e218804b886e012e124804b87c6012e025806580ca114a11ac2a7046b1e0411ac409046b12a411acacd046b04642af421d86b6087656c821d896a08766ed821d9b3208762f9821d8ae20876152821d80f20876689821d89ca09920e1c2270387169c0e14079802e01e61c28079894a01e66d4807987d201e61fb807987fe01e622a8079894201e616b807983fa01e605a80799a3e01e669c8079870601e628180799b4a01e61f2807987ea01e61fe8079893601e672f80799ce601e60358079830201e60c780799a3601e669a8079839e01e62cb80799b4201e61ed807987e201e61fd80798afe01e672d80799cde01e67458079810601e6009807987da01e60058079884e01e60c1807985a201e62938078841b1424359420395a6080e49e82fc801f02a4007420182320806066820196be08065668201809a0806020820195c6080618e8201850a02720fcc4a903f32b640fcc24f03f306c40db41f78caa07de32c814c836f1ad40dbc4a9036d078606681e1892e2bba0ecc3d70d61072e56a81cb8bee10fa0c1c40d0307060c0e5c5291d11070e1588436836f0f5c12441b383c206ce13381b39ce206ce74381b39d0206ce2d581b3880e06ce17181b38ade134a0d2c119034b13a435641999bb606660098199802e06661c28199894a06666d4819987f206661f7819995b2066625a81998942066616b819983fa066605a81999a02066669081999a7206661c181998a0606666d2819987d606661fb819987fe066622a8199884e066674981999a36066669a8199839e06662cb81999b4206661f3819987ea06661fe81998936066672f81999ce60666206819995c606661ed819983ae06661f881998ada06661fd819985b2066674482b882c3018c0b0c5a9066104e6358813996be1ad206cc8a701b322b40a440cd8b722b3a03dc92100f724bc03dc3d5095101a62f9815280732bac01cc305007304541634029805200e603480398da62b92014c16100532bbc014c49700531264014caeb00532b94014c069005324f4014c0cd00532b3c014c88d00530c14014c9cd00530a9c014c01b00532b54014c091005300a401cc115007312cc01cc2c700732b5c01cc28100730e3c01cc9790073032c01cc35d00730eb401cc84300732b8c01cc3930073158c01cc443007309c401cc13300731a7c06b402995de00a60cc802982c200a624c802995d600a6572802980d200a649e8029819a00a65678029911a00a61828029939a00a659d802992f200a61ae8029894600a601c8029805201ee2d8807b8b660e7a01cc2a70073006c01cc091007315c401cc38f0073078c01cc1510073038c1494029992a00a6034802982c200a65778029819a00a624b802995ca00a64bc8029885600a6733802995c200a624c802995d600a649e8029959e00a64468029860a00a64e68029894600a626080298b1e00a6571802986ba00a66a28029833200a6708802981b200a6153802988fe00a6169802986ca00a67ba80299ec600a624880299e0a00a67a38029967600a600d802995aa00a66cc8029812200a65668029809a00a603080299a2200a62b18029807200a62598029858e00a60f280298aae00a6014807b95ae01ee6d8807b850201ee012807b8a4a01ee1dd807b86b201ee1ad807b98d201ee195807b826601ee09f807b916a01ee20b807b81ae01ee3c0807a8073344401ccacd0073006c01ccd990073005c01cc3850073129401ccda90073004c01ccad50073046401cc0fd0073045c01cc4f30073110c01cc4d900731e0401cc5790073105c01ccad90073376c01ccc53007331a401cc4b500730fe401cc569007301ac01cc3ef007307f401cc181007302d401cc18f0073347c01ccd1b007334e401cc5310073140c01ccda500730fac01cc36900730fdc01cc3f500730ffc01cc3fd0073115401cc49b0073109c01cce5f007339cc01cc13900732b5c01ccdb100730d6401c4139842604e60d88138833317445674177916a144201cc1d7007301ec01cc039000501ee6ed807b802601ee00b807b870a01ee252807b9b5201ee1fc807b87de01ee56c807b896a01ee250807b85ae01ee0fe807b816a01ee680807b9a4201ee69c807b870601ee281807b9b4a01ee1f5807b87ee01ee1ff807b88aa01ee213807b87ca))))) (q (q (q (ReplayFast.packedGroup 6 0x166d8800595ae00165778005808e00164e88005854e00165728005927a00165698005854a0016566800592760016733800595c200166898005943200166d880059b3200166a28005939a00162608005802e00161c28005894a00166d4800587d200164bc8005846a00166ed800587ee001656c8005896a0016567800595ae00161ad8005911a001678280059e8e00164e78005821a0016014800598d200162b4800580d600160fe8005816a001668f80059a7200161c180058a0600166d2800587ca00161fa800582e6001622a800580b200163c880058f1200165388005992a00167088005830200161fe8005831e001624d80059a36001672f80059a6a00167398005839e00162cb80059b4200161ed800587e200161fd80058afe001672d80059cde00167458005810600160758005800a013e421804f935a013e032804f95c6013e749804f9e7e013e059804f882e013e16c8056800b3664002cd45000b1304002c017000b0e14002c4a5000b36a4002c3e9000b0fdc002cd13000b02d4002cd1f000b34e4002c383000b140c002cda5000b0f94002c3f5000b05cc002c455000b0ff4002c49b000b397c002ce73000b2b3c002c35b000b31a4002c06b000b0604002c18f000b346c002cd35000b073c002c597000b3684002c3db000b0fc4002c3fb000b15fc002ce5b000b39bc002ce8b000b004c002c209000b002c002c427000b060c002cad5000b2b4c002c2a5000b2b34002c88d000b2b94002c979000b3c14002cf47000b0434002c029000b0c84002c0c9000b173c002c0c3000b0424002c417000b01e4002c04f000b0534002c137000b0024002c32f000b1564002c00500ef158403bc397044d013e567804f821a013e2e7804f95ca013e4bc804f8642013e634804f959a013e260804f86b6013e782804f9a8a013e014804f80f2013e0a6804f827a013e09d804f9312013e73e804f809e01de28480778d6601de25e807788f601de4168077812601de00182b880b32b5c02ccae500b325e402cc13900b305fc02cc05900ef211c03bc83d00ef07dc027405995ca01664bc805982fe016609c805995ae01661908059873e01660568059827a016604380598a1e01660278059829a016606180598132016613088f0808f2744023c9cd008f0334023cad5008f2bbc023cae5008f25e4023c235008f2b64023cacf008f2234023cb3b008f0a9c023c10d008f0644023c335008f0eb4023c3f3008f2b8c023c845008f2b84023c059008f2b4c023c571008f158c023c1c7008f2b34023c271008f110c023c08d008f06e4023c55f008f0114023c299008f0184023c0e3008f0024023c98b008f04cc023c18d008f045c023c14b008f0dcc023c507008f0bd4023c23b008f0ab4023c453008f011c1614059819a0166577805995ca0166086805992f201661d6805983220166749805995c60166567805985aa01665008059911a016619a805993a201664e68059846a01667828059939e016615380598052016602c80778f2201de3c48077992a01de708807795aa01de5728077908a01de5708077809a01de7338077907a01de4238077898201de1ad80779e8e01de6a2807798d201de032807780ee03de00280f781ee043e02b810f882e042679e8109827e04264cd81098be60426027810984de083207bc1c701ef139407bc13701ef1cfc32940579b32015e00b8057870a015e25280579b52015e1f480579bb6015e1fb805787fe015e22a805795b2015e25a80578942015e16b805783fa015e05a805780d6015e0c08057831e015e69080579a72015e1c180578a06015e6d2805787ca015e1fa805787fa015e24d80579cbe015e73980578026015e10480578016015e56a80579a26015e15b80579a36015e1cb805780ae05d203bcd9900ef130403bc01700ef0e1403bc4a500ef36a403bc3e900ef376c03bc3f700ef0ffc03bc45500ef2b6403bc4b500ef128403bc2d700ef07f403bc0b500ef0d6c03bcc6900ef01ac03bc18100ef063c03bcd2100ef34e403bc38300ef140c03bcda500ef0f9403bc3f500ef0ff403bc49b00ef397c03bce7300ef3d1c03bcae500ef0cbc03bc14900ef04dc03bc4e500ef344c03bcd1b00ef34d403bc1cf00ef165c03bcda100ef0f6c03bc3f100ef0fec03bc57f00ef396c03bce6f00ef3a2c03bc08300ef03ac03bc0b300ef39f403bc13b00ef053403bc21d00ef1bec03bc4ab00ef105c03bc45b00ef3cf403bc07701ef266c027406591c23be202cc9d100b32b5402ccae500b3043402cc97900b30eb402cc84500b32b8402cc19100b32b8c02cc04d00b320f402cc84700b32b3c02cc88d00b30cd402cc02900b304e402cc17f00b302b4027c5c5009f0d1c579404b819a012e577804b95ca012e59d804b93a2012e56a804b8426012e025804f83be013e36a804f81c60a4a025c0cd00970784025c9d100972b54025c21300972b3c025caef00972234025cae5009725e4025cf0500973d1c025cf7500973d8c025c10d00970b4c025c36500971244025cb3b00973664025c9cd0097273c025c2a700973514025c04b009f0d6c027c4a3009f1304027c235009f2b64027cddb009f12d4027c1b1009f06f4027c18d009f0f04027c10f009f2c2c027cc69009f000c027cacd009f15a4027c06b009f080c027c1fd009f) (ReplayFast.packedGroup 6 0xa4007c00f003b007400fcad5003f1e3400fc1a9003f10fc00fc1eb003f2b3400fcae5003f2b4c00fc119003f077c00fc14f003f2b8400fc041003f027400fc2a3003f2234182401d95ca0076066801d801e0076216801d842600760ef801d8daa00760718292801f0014007c1e1001f2b3c007c10d001f00a4007cae5001f25e4007c88d001f0734007c00f003b2b5400ec78d003b10d400ec25b003b10fc00ec25f003b04cc00ec8e70641003e066800f95de003e572800f800a003e086800f959e003e446800f860a003e49e800f95a6003e497800f8546003e0cb800f95c2003e0e6800f83c2003e4bc800f9676003e023800f95b2003e0d8800f801e00763c6801d852e0076092801d836e0076571801d8c0a0132007c1e1001f0014007c0cd001f2bbc007cb3b001f2b94007c979001f2b3c007c88d001f0434007c1cd001f065c007cae1001f0c14007c2a3001f24bc007c93d001f012c007c047001f2b64007c1b1001f2b4c007c219001f0c44007cf75001f3d8c007c2d3001f0d94007c491001f3d1c007c0e3001f0a4c007c19d001f069c007c01d001f003c00fc417003f3cfc00fcf3d003f04fc00fc467003f0ed400fc3b3003f0ec400fc15d003f0bfc00fc3cd003f052c00fc0af003f02a400fc0a1003f0d4c00fc3cf003f2bc400fc12d003f0254108401d95b200760d8801d819a007610c801d9676007677b801d9df20076019801d88d200761a6801d869e0076108801d8492007600e801f84a2007e1eb801f8126007e01f801f835e007e0b0801f82321aca007c1e1001f0014007c0cd001f2bbc007cb3b001f2b94007c979001f2b3c007c88d001f0434007c1cd001f065c007cae1001f0c14007c2a3001f24bc007c93d001f012c007cad3001f0864007c193001f3254007cf75001f3d8c007c2d3001f0d94007c491001f0c44007ce67001f1304007cd13001f011c007c00f003f038c00fc293003f0d6c00fcd99003f384400fcad9003f12d400fc4a1003f0b5c00fc1fd003f06c400fcddb003f3c1400fcd45003f007c027c141009f31a4027c333009f01ac027c08b009f024c027c181009f089c027c2b1009f0cb4123401f819a007e577801f95ca007e002801f821a007e567801f911a007e182801f927a007e569801f83c2007e59d801f92f2007e0e6801f832e007e570801f8546007e497801f8096007e10c801f8052007e14e801f8326007e64a801f9eea007e7b1801f85a6007e1b2801f8922007e188801f9cce007e260801f9a26007e023801f801e007e3a2801f86b6007e6cc801f9c22007e56c801f896a007e6ed801f8262007e782801f9a8a007e49e801f95a6007e497801f98d2007e09b801f803e013e02182bc801f3844007c0e3001d012e023804b95b2012e0d8804b95a6012e086804b8f12012e1c8804b824a012e0db804b916a012e124804b84020762007c0cd001f2cec007c219001f2b64007c1b1001f06b4007c129001f36cc007cd99001f04c4007cacf001f2234007cf05001f3d1c007cd45001f00a4007c293001f31a4007c1a7001f0504007c04b001f0ccc007c08d001f024c007cacd001f013c007c417001f3cfc007cf3d001f119c007404f9bb6013e00b804f870a013e252804f80a2013e68f804f9a72013e1c1804f8a06013e6d5804f95b2013e25a804f8942013e16b804f83fa013e680804f9a36013e69a804f839e013e2cb804f9b4e013e1f5804f87ee013e6d0804f87ce013e1fa804f82e6013e22a804f87b6013e1f8804f82e2013e24d804f9cbe013e739804f8712013e1fc804f8016013e213804f83ae013e0cc804f851214e2007c3b5001f003c17f404b95b2012e0d8804b9676012e77b804b8066012e23681aa808f2b4c023c10d008f1e04023c4fb008f09ec023c4a9008f22d4023c2010d6100ce77b80339df200ce234803386a200ca00fc107003f014400fcd13003f347c00fcd39003f0e0c00fc503003f369400fc4a1003f0b5c00fc1fd003f340400fcd1b003f34d400fc1cf003f165c00fcda1003f0f9c00fc3f5003f0ff400fc49b003f01ac00fc181003f07fc00fc3f1003f0fec00fc57f003f396c00fce67003f005c00fc385003f129400fcda9003f0fac00fc3f7003f0ffc00fc455003f397c00fce73003f004c00fc3f9003f002c00fc427003f105400fc5a7003f05a400fc3cd003f056400fc009003f0b440a64005819a00165778005967600165728005800a007e0ef801f8da6007e36a801f95a6007e1c7801f81c60a4a002cacf000b012c002cad7000b0d6c002c0cd000b2bbc002c88d000b0784002cae5000b25e4002cf05000b3d1c002cf75000b3d8c002c10d000b0b4c002c365000b1244002c9d1000b3664002cad5000b2734002cd45000b00a4002c4a3000b1304002c005003f0a0c00fc38f003f0ce400fc2c1003f384400fcc69003f171400fcad3003f344400fc571003f0b5400fc191003f0cd400fc847003f20f400fc845003f019400fc359003f2b3400fcae3003f3a4c00fcae1003f399c00fc061003f158c00fc73f003f09c400fc611003f021c00fc357003f04dc00fc009003f04fc00fc55d003f18cc00fc5c9003f105c00fc0fd003f045c00fc4f3003f1acc00fcc95003f052c00fc781003f01c400fc06f003f0ad400fcddb003f31ec00fc411003d)) (q (ReplayFast.packedGroup 6 0xfe071803f852600fe0ef803f899e00fe39f800480732b5401cc0e307bd00ce572803395b600ce5778033939e00ce4e68033801e00ce49e8033821a00ce16a8033943600ce59d8033893200ce0018033854e00ce56a803395ae00ce1098033869200ce566803389ca00ce0148033800a00ce03f803381ba00ce071803385e600ce1ef8033852600ce0ef8033877200ce08a8033899e00ce1ae8033894600ce01c8033861a00ce0f48033814600ce040803380da00ce0438033837e00ce049803395b200ce0c38033948600ce50b803382fa00ce04b8033892a00ce3da80338ae600ce3d8803380fa121a016c6d30ae1007e062802c803b0ffc22a400f959e003e007801d8ba22b6a007caef001f2b54007c003001f2b4c007cacf001f2cec007c5d1001f038c1ef400b95ca002e42285d280070334001c00300172bac005c49915dd00165b4813680070334001c003000b12645774003959e000e08680038052000e0f08003800a000e007800395ae000e572800392f2000e2c380038016000e49e800395a6000e001801d95aa0076193801d8f1a0076373801d856629e2005c10d001722341824003801e000e56b8003800a000e086800389ee000e0668003843e000e57780039676000e001800b83be002e36a800b81c60a4a001c0cd00072b3c001c10d00070014001c00f00072b5c001caef00072cec001c88d00070c14001c92f0007053c001cae10007161c001c1e1000725e4001c01f00071e24001c10d00070784001c005000725e4001cacf0007003c001cad70007053c001cae100072234001c305000724bc001c01d00072b64001c0cd00072bbc001cb3b00070f1c001c5870007000c005c12f0017210c005c8b100170324005c09b00171714005c0e50017030c005c37f001704cc005c1bb00170534005c1c10017295c005ca590017127c005c3b700171274005c7b70017234c005c0bb001711c4005c52b00172684005c163001702e4005c23f0017082c2664003819a000e5678003821a000e0028003801e000e56b800395de000e59d80039c22000e071800383c2000e4bc80038b0e000e0a7800395c2000e4468003860a000e4978003803e000e3c680039b32000e00e80039eea000e7b1800385a6000e1b280038922000e49e80038326000e73380039b62000e57180039d26000e02680038066000e04d800386fe000e0dd8003809a000e06680039e0a000e7a380038982000e10f8003959e000e1ad80039a8a000e01480038b9e000e001800b882e002e79f800b9e7a002e4cc81088007376c001c01700070e14001c4a50007344c001cc9500072b64001c4b500071284001c2d7000707f4001c0b50007347c001cd3900070e0c001c503000736ac001c3e900070fdc001c3ff00071154001cd9900073694001c3e500070fd4001c3fd0007126c001ce5f000739cc001cc69000701ac001c1810007063c001cd1b000734d4001c1cf0007165c001cda100070f6c001c3f100070fec001c57f0007396c001ce6f00073a2c001c083000703ac001c0030017031c005c1630017047c005c227001702cc005c2b1053d000e6ed80039b32000e64a800395b2000e25a80038942000e16b800383fa000e634800380d6000e0c08003831e000e68d80039a6a000e0e780038b2e000e6d0800387b6000e1f8800387f6000e2bf8003816a000e68f80039a72000e1c180038a06000e6d2800387ca000e1fa800387fa000e24d8003802e000e1c28003894a000e1c4800387da000e6d5800387d2000e1fb80038016000e1ff800388aa000e2138003821a000e001803f826600fe0a1803f864200fe73e803f80ca0cda001cddb0007005c001c38500071294001cc9500072b64001c4b500071284001c2d7000707f4001c0b50007347c001cd3900070e0c001c503000736ac001c3e900070fdc001c3ff00071154001cd9900073694001c3e500070fd4001c3fd0007126c001ce5f000739cc001c38900070fb4001c00b0007109c001c59f00070534001c1d7000701e4001c003007f0a9401fc03f065500ce0028033821a00ce5678033801e00ce56b8033911a00ce1828033927a00ce689803383c200ce7ba80339ec600ce169803386ca00ce2488033925e00ce4bc8033832600ce64a8033829e00ce73380339b6200ce6ed80339a8a00ce2608033802e00ce1c28033894a00ce56c8033896a00ce250803385ae00ce0fe8033816a00ce68f80339a7200ce1c180338a0600ce6d5803387d200ce1fb803387fe00ce22a80339b4a00ce1f2803387ea00ce1fe8033893600ce72f80339ce600ce1c4803387da00ce0058033884e00ce78280339e8e00ce567803386b600ce0868033805200ce634803380d600ce2e7803391b600ce4738033830200ce77c8033864200ce0c780339a3600ce69a8033839e00ce2cb80339b4200ce1ed803387e200ce1fd80338afe00ce72d80339cde00ce7458033810600ce0758033816600ce73e8033827600ce05f80338b3e00ce08480da803f043400fc01d003f2b6400fcacf003f00a400fc125003f29e400fca81003f0a5c00fc2b3003f2b8c00fc559003f013400fc139003f0f5c00fc145003f092400fc245003f053400fc187003f02c400fc09f08b500763c0801d84f6007614b801d827203b2007c005001f2b3c007c10d001f) (q (ReplayFast.packedGroup 6 0x1be27a806f8d6a01be332806e80e72b4c039c03f00e71e04039c1a300e72b54039c48100e722bc039c32f00e701cc03ac09100eb023403ac3ab000901ce01f80738f0201ce0d1807395aa01ce2408073915e01ce1978073854e01ce14b807395c601ce12c8073948601ce45a807395a601ce1108073801e01ce0d78073863601ce03980758bf201d62fd8075959a01d6138807580c201d62b1807583f601d62ae807582ae01d6151844080e71e04039c2a700e70a5c039cae300e70964039ca4300e72b4c039c4f500e71574039c50515c901c645a807480132b3c004c11900132b54004cadb00130884004cad3001300fc004c00f001301c4004c115001303ec004c11300130444004c2a300132b94004cacd0013080c004c4e500131414004c00900e7052c039c073012b106c04ac3d115dd01ce240807383b601ce07180ca80e32b4c038c11900e300fc038c78100e31ab4038c15300e31ad4038c07300e3195c038c66500e32b94038c52100e30cec038c4c700e320f4038c5c506a901be569806f873601be272806f8ae201be223806f84e201be078806f94f201be45a806f915e01be197806f81c601be17c806f81220012032c88d065100fe567803f8ba200fe01f806595aa019656c8065801e019656d8065843e0196071806585ca2bba02dc79101fd00fe56a803f813200fe01f805b95ae016e109805b89162b3a01fcacf007f174401f40598a6e2baa01fcad3007f2b9401fc6d3007f026401fcad5007f2b6c01fcad9007f2b9401fc221007f2bac01fcacf007f223401fc00f007f0ce401fcaef007f095401fc47f007f011401fc03f00b3038c1464045959e01165698045812201160468045959a01162728045899e011639f8004807f026401fcadb007f09f401fcae5007f2b5401fcacf007f0ce401fc979007f2b6401fcad3007f088401fcaeb007f223401fcaef007f095401fc47f007f065401fc9cd007f0a9c01fc00f007f011401fc115007f00fc02cc1e500b32b8c02cc39300b3158c02cc3bb00b31cfc02cc05b00b315d402cc23b0a0d011604c804595b6011613e804595ca011656a8045959e011619c804592f201167088045842601166d8804595a6011656c8045832a0116110804595d601164e68045911a0116041804598d201167ba80459ec601160078045846201161b2804589220116577804584aa011623f804580b2011604a804581de011602d80458612011606b8045939a011604a804595aa011656c804595a6011602c804592f2011615380458b92011602280658962019611d80658a0e019634d806595c60196421806589ba272a02dc26d00b7092c1ae404595aa011656c8045854e01160168045959a01161bb804592f201164e68045862a0116221804595c20116022805b813a016e27e805b95b2016e6ed805b9b32016e688805b95a6016e1ac805b80a2016e260805b9a72016e038805b9b52016e1f4805b87ee016e00e805b896a016e250805b86b6016e035805b80ca016e680805b9a36016e69a805b80de016e6d2805b87ca016e1fa805b861e016e72f805b9a8a016e170805b9b42016e1ed805b87e2016e13c805b8026016e1f6805b87de016e201805a813b00b404ecacd013b018404ec4f5013b2b8c04eca630139016e016805b959a016e2e4805b95aa016e577805b8322016e733805b9cbe016e72d805b9cea016e571805b8a0e016e195805b814a016e782805b8682016e7a3805a813b2b4c04ec44d013b186404ec2dd013b171404ec5cf013b025404ec843013b12dc04ec26b013b272c04ec355013b021c22e409b8546026e49e8412806300c45754099959e02662e88099801e026604c809b81c6066a04ccad901332b6c04cc25515dd025e0858097858e0c0202cca6f00b329c402cc8b100b32b8c02cc8b300b322d402cc32b00b3150402c409595a6025613884ea81072bac041c9290a7501fe202848c80eb176403ac32b0a8101c62898074802f005c038405180a2347a03ec181031d01e60b7857e80ef08bc075407583a61292038c385094901be0e8850280db0e0c281406583de07f202cc8b301f1006600c8ae480af1e04095403380662b92016c02d15a5014e1ca8ad4809f1714567404b8a2a108a023c53315b500fe2e08584804303a40294005800a2b3a008c021002100e61df8aea806724bc019c9730759003e567800f8ba2003a013c8ad065d003e56d800f95de003e572800f8932003e00780278006009e5678027846e009e5698027833e009e56a8027801e009e56d802795de009e5728027821a009e0ca80279676009e0718292801f2b3c007c5d1001f003c013caeb004f2b6c013c49915dd003e567800f8ba2003e567800f95ca003e007802795b6009e019802795aa009e0018027821a009e49e802795de009e16a80279436009e01c8027871e009e17980278b8a009e01f80278726009e272802789de009e5718027959a009e57080279086009e45880278222009e02f8027811a009e022802786be009e1d680278192009e01380478d9e011e06180478542011e1d38047889e011e03a8438807f003c01fc93d007f00a401fc005007f1cfc20c4039801e00e649e803995b600e6086803995de00e616a8039967600e60198039854e00e60018039805200e61a48039959a00e627280398072) (ReplayFast.packedGroup 6 0x1aca004c009007f2b5401fcad7007f085401fc001007f038c01fc04715dd007e1d185828013174456740078d5a001e358800781e609ea000cacf00031744000c0e300032b6c000c0090003003c000cad50003087c000c28b00032b94000c03f000307b4000c7810003077c000c19b00030b24000c001000f001c00fc08d003f2b3400fcacf003f04e400fc88d003f199400fc07b003f0cec00fc847003f20f400fcaef003f097400fcad7003f0d2c00fc04f0aa1001e10f80078592001e005800795c2001e3c080078346001e57280078a7a001e04b800795c6001e02680078272001e332800780f6001e19a8007959e001e577800784ba001e56b8007808a001e4e68007939e001e043801e80032b6c000cad500030024000c21f0003003c000c1ed00030a2c000c19b00032bac000c0070003016c000c00100872b5c216400195aa00060048001843e0006164800183be000601f80018f0200060468001959a000609c8001959e00065758001841e00060d180018a7a000600780018002010e153804380ca010e20d80438696010e027804384da010e10280438086015e0c380578ece015e37b805783d2015e53e80578566015e08c8057850e015e35680578a1e015e473805791b6015e2a880578642015e060845880871e04021cad500870234021cacd008704e4021cacf00870c5c021c36f00870cbc021c9dd008708d4021c087014d000656a8001959e00060468001959a00060458001812600060488001801200060ef8001843e0006164800195d600061078001807e00063c080018346000629e8001834e00060ce8001801e0006540800194f2000621680018326000614b80018ece000645a8001915e0006577800195c60006197800184c600061b78001800a000623a800184da0006021800189be0006271800189ce0006090800180e60006181800195c2000602b800183b600061928001809e0006067800182be00060a380018aa2000609a8001815600060008af080b7002402dc00f00b72b5402dcadb00b7087c02dc28b00b7077c02dc2c900b72bac02dc20f00b700fc02dc1ed00b71e0402dc19b00b7016c033c2a700cf10b4033cacf00cf011456b405b83be016e56a805b843e016e007805b8482016e0f1805b859e016e08c805b80b6019e085806789ea019e2868ae2808b1e04022c1a3008b14f4022ca81008b29e4022c42d008b064c022c297008b22d4022c8af008b1474022cae3008b0be4022c32f008b1ac4022c057008b1d9c022c37508e9001e56d800795aa001e0048007843e001e1648007807e001e007800783da001e3c080078346001e145800795ca001e0ef8007808a001e0488007811a001e5668007959e001e272800780d2001e09c80078bf2001e0378007800a001e332800795ae001e2908007865e001e13280078fb2001e4ee8006808b0024022c151008b00fc022c781008b2b54022c21f008b0b24022c1e3008b0a9c022c481008b064c022c297008b01c45714009959e00262e8800981c60026572800992f20026567800980120116575804595a601165728045927a01160188045939e0116446804580ea011656a804595b601160078045808a019e45a80679152019e45880678196019e126806795c6019e05e80678726019e473806782ae019e0d08067865e019e2aa828a808b0024022caeb008b2b4c022cae5008b24f4022c031008b273c022c9cd008b2b54022cadb008b00fc022c00f008b0114033c28b00cf0a34033c21300cf14f4033cad700cf0254033c03f0f010116004804595d60116569804595ca011649e8045806201164e68045854e0116446804588fe011603a804595aa011656d8045807e0116007804583be011626880458342011608a8045894601161ae8045898e01165718045907a01162b1804580ce01161c98045810e01162218045810201165778045948601162c680458f060116022808395ae020e109808384ba066a022cad3008b2b54022c739008b1ccc022c04501070794041c0d301071714041c23d010713541ab407581c601d6567807595a601d657280758da601d601f80758f0201d64bc8075801201d65758075927a01d656a8075801e01d64468075805a01d60188075959a01d61538075939a01d60468075897201d608c8075896601d656b8075810601d607a80758a3a01d204ac58d012b068c04ac271003d01d627d8075939e01d64e680758f0201d62cd807584f601d60d1807584e201d612b8075803e01d62c585908013002403ac5d1159d01ce01c8073883601ce1348ae080130024039cad700e7038c037cad500df085c037c53515dd00265698009801201be368806f801e01be56a806f801201be0ef806f81c6175a004c00900df17445674009801e002656a8009801201be07185d680130b24004cacf00132b4c004cadb001301bc004cae500130024039cad500e70884039c03f00e701cc03ac55f00eb078c03acacd00eb024403ac4e500eb001403ac56700eb156403ac2b300eb2b4c03ac78100eb071c03ac59b0a0901ce01f807395aa01ce2408073915201ce4588073915e01ce5718073865e01ce1c9807380e601d6048800480e7038c065406f801201be56d806f959e01be01f806f8f0201be0d1806f95aa01be110806f95a601be039806f8abe01be0e3806f959a)))) (q (q (ReplayFast.packedGroup 6 0x3c008cacf00231744008c00900232bac008cadb00230884008c0330023077c008c5c900230ef4008c18b00230624008c2f30023118c008c0cf00230154008c0730023051c008c3d315dd0036000800d95aa0036004800d95d600361de800d81c60036567800d8b920036007800d806600362e8800d95b60036110800d800e00360e3800d83360036006801195c600461208011830e00460f18011830a004611c801183be00465728011802a0046097801192f6004603980119266004604d801188e600460f980118092004618b8011805a13b2006c1e3001b0614006c241001b077c006c345001b141c006c023001b0be4006c229001b1384006c063008100165718005830e00160f98005862e001656b80058aca0016002800d804e0c8a003cad5000f0024003caeb000f003c003c007001b00cc567400795a6001e56a80078002001e004800795d6001e1118007877a001e1528007959a001e0ef8007959e001e57280078022001e57180078a2e001e00a8007825e001e4bd800795de001e080800781c6001e00780078012001e575800795aa001e1118007806a001e006800795b2001e003848880230024008caeb00232b54008cad30023088c008c00f00230004008c3bd00232b3c008c5d100232b6c008c0e300232b94008c035002325e4008c17b00230b3c008c1df002301cc008c5c900230d14008c1e700233d1c008cc950023066c008ce1100233514008c2a500232b34008cd13002308c4008cd990023004c008caef00230d94008c00d0023011c008c3d1002311e4008c48300231214008cad900233764008cad7002336c4008c4890023007c008c46300233cf4008cef70023081c008c3ed00230d6c008c011002f0e7400bc017003b0fbc00ec093003b123c00ec3cd003b052c00ecda9003b02dc00ec147003b31a400ec051003b0f6400ec3e9003b128400ec2d9003b01ac00ec02f003b34e400ec037003b0fdc00ec07d003b01b400ec1c5003b0074021cd1b00873694021c16b00870754021c15b00870f94021c07900870fd4021c15500870c3c021c2670087397c021ce5b0087100c021ce75008739c4021c043008b3a4c022c517008b0054022c12f008b040400340439d12010e742804380ee010e7b28043855e010e20b804387ba010e1be804382f2010e78281b2808300fc56c403595aa00d6007803586da1752019c0e3006717442eb402d863a00b61a1802d8a3600b6031802d863a00b6069802d867e0d82015c781095100962fc80258a2e00fa011cad500470904011c187004714f4011c00f0047118c011c253004708ac011c2c900472b64011c78100470b14011c4f501a90026004802395a6008e5728023927a008e56a80238002008e0718023959e008e2e48023804600965668025811a009629f802595c60096369801480472b3c011c00900472b4c011cae5004724f4016401595ca0056421801592f60eb2008c1a503c5002656a8009801e002656780098012004656c801195de0036071800d8ba2003656d800d843e0b92004cacf00132b54004c009001b16ec006c21f001b0a94006cacd001b038c006c043001b145c006cae5001b25ec006c843001b2b3c006cad5001b003c006c5d1001b2b6c006c1ed001b087c006c43d001b00cc006c191001b04bc006c921001b0e7c3c0400981c600265678009854e0026004800d95aa0036000800d877a0036577800d95ca00360a7800d95c20036446800d84660036497800d927a00362c3800d839a0036188800d880200361e5800d87920036021800d90860036007800d8ba200362ea800d8b92003656d800d843e00364bd800d8472003613d800d887a0036023800d85ce0036097800d808a0036566800d809a0036046800d820e0036020800d835e003618d800d82be003601a800d824e00361e1800d88ea00362bb800d8ab2003606c800d804a003618e800d81a20036359800d863e003621c800d8046003609d800d854200360da800d85760036015800d83920036042800d801a004600a8010804b2b34012caef004b0a9c012c449004b0174012c451004b14ac012c295004b0094027c42f009f0a84015404595ca01165678045854e011656a8045800201161de80458ba2011656d8045843e01164468045846601164978045839a011600780458baa01160218045887a011613d804592f6011609c878080872b54021c00100872b3c021c009008716ec021c21f00870114021c2a500872b34021c00f00872b94021c97900872234021c0e300871744021c5d50087173c021c5c5008710f4021c05700870464021c043009f0d2c027c781009f2b94027c139009f1994027405795aa015e007805795ca015e0228057959e015e00480578b76015e4bc8057843e015e0718057887a015e2e880578336015e11c80578b8a015e2e780578baa015e1528057959a015e446805783d2015e0f18057830e015e11680578696015e57280578f02015e09c80578042013e2a8804f80f6013e41e83ac808b2b3c022cad5008b0004022c3bd008b0a9c022cae5008b2234022c233008b24bc022c1cd008b065c022c5d1008b2b54022cae3008b16ec022c21f008b038c022c00f008b1754022cae5008b0bcc022cae1008b0134022c27b008b10f4022c1390f01010e2748043887a00fe356803f96ea) (q (ReplayFast.packedGroup 6 0x965678025804600960168025802a00961c7802595a6009609b802589ca00965668025801200964bb8025804a00be031802f80be0a6a012c015004b0024012c977004b00ac012ca7d004b009c012c007004b2b3c012c023004b1724012c9d1004b2bac012c21b004b2b5c012c221004b014c012cad9004b0e3c012cad3004b00b4012c137004b1394012cacd004b038c012c01d004b1b4c012c007004b2784012c015004b2b3c012c9d1004b2bac012c21b004b2b5c012c221004b0e84012c165004b0524012c023004b014c012cad9004b277c012c38f004b148c012c025005f13c419e4009802a00260038009871e00265698009959e0026011800993a2002657580098442002610d800995ae00260168009804e002609b800989ca0026566800981c6002601580098b3a0026570800993be00264f08009854e0026571800980c2002614c8009805e00262e4800985f200260678009811e0026018800980a600261d0800995b2002636980098626002605880098a4600260b2800992ca00260a48009948200260198009875a0022019c4a700672384019c41d05dd00c60038031871e00c62fb8ad2805f001c017c38f005f2b4c017cae3005f17dc017c02d005f0d14017c341005f001c017cacf005f0e3c017cad3005f008c017c02b005f2744017caeb005f086c017cad7005f0884017c9df005f2784017c015005f014c017c367005f0e84017c6e9005f1b4c017c523005f0094017c965005f29f4017c37f005f2904017c4f9048d00b6567802d8b922b42015c02b005b22cc568402b800e00ae537802b916a00ae013802b93a200ae575802b843600ae56b802b844200ae4f0802b959e00ae011802b871e00ae569802b802a00ae459802b915200ae458802b865e00ae571802b826e00ae071802b91ce00ae272802b959a00ae030802b805600b6029802d874200b656c802d856600b617c802d82ca00b6044802d811e147a015c63d005719041d6402796d22b3a012c007004b2744012caeb004b086c012cad7004b0054012cacf004b008c012c221004b014c012cad9004b095457740238026008e000802396ce2b42009c5490025001e00380238442008e56a8023844a008e5698023959e008e2fb802395aa008e00a80238b4a008e009843e803f2b5400fc015003f0a4400fc5890027006c5684007959e001e07180078026001e00f800795a6001e5978007843e001e568800795aa001e2a4800795d6001e2e38006803f2bac00fcabd003f24f4018401381c6004e5758013957a004e00a80138002004e00d80138026007e569801f927a007e369801f8396007e2fb801f860e007e109801f8e52007e1d7844c80272cbc009c21f0025001610c800595ae00160028ace80130024577401d88520076047801d89260076189801d867e033a00ac791002b1e3400a40178daa2b9200ac00115a1004e56a8013801a001a008c5d1159d003e01e8728800b161c002400d8ba22b3a004c2a300b1001e56d800793a2001e1458007851a001e13b8007966e001e56c80078b6a2b5a002c6e702910006000800595822b92000cae500030024000c00f00032b54000c001000b2bac002cacf000b1744002cadb000b0884002c007000b0034002c011000b2b8c002c08d000b2b34002c033000b038c002c1df000b25ec002c00500270094009cad900270b9c5774005802200165718005908600164bd800580120016007800595aa0016000800595d600161de8005959e00162e8800595b600161108005800e00160e38005801a00161c6800595c2001601c800584da00160468005959a001627280058a2e001617480058faa001604580058126001604880058066001607180058336001611c800583be00162e280058b9e00160c28005806a00161ec8005802e001627f800480232b94008c00700232b54008c00f00230004008c00900232bac008cacf002300cc008c3bd00231744008cadb00230884008c013002307a4008c1510023004400ac345002b003400ac08d002b2b3400ac08b002b024c00ac1c7002b077c00ac979002b005400bc2cf002f0a8c1cc4015959a00562e8801583be00562e4801581c600560a38015802a005e03180178096005e067801795b2005e02a801788c6005e3c080178752005e0a980178cca005e2908398802b00fc00acad9002b0b9c577401395ca004e56a8013830e004e567801381c6004e00780138ba2004e004801395d6004e56d80138442004e0cd80138002004e1de80138066004e0ef801392f2004e039801383e6004e56a80138002004e00780138012004e5758013877a004e4bc8013801a004e0468013959a004e0458013800e004e56780138ba2004e56d80138442004e0e380138066004e0ef80138856004e57080138026005601d8015859e00560f8801585460e62009cad700272b3c009c00f00272b54009c00900272bac009c5d100272b6c009c22100270004009c3bd002725e4009c0330027077c009c073002709b4009c2390027001c009c3170027186c009c01100270034009c08d00272b34009c1c700271714009c5cf0027038c009c013002b012c00ac509002b2b6400ac357002b20f400ac4c5002b24cc0154013807e004e56c801385ce2bba008c00100230d14008cad500230034008c08b0023024c008c0e30023) (ReplayFast.packedGroup 5 0x76147801d94860076577801d885a007613a801d95ae0076394801d803a097a005c0e300172b44005c00100172744005c00500170034005c00700172af4005c00b003f0a3c00fc015003f25e400fca85003f10b400fcad7003f2bbc00fc275003f140400fc28b003f077c00fc01d003f097c00fc729003f006c567401d924200764ff801d866a007608e83c48017038c005cad100170004005c9d10017002c00ec005003b001c00ec019003b2b6400ec01d003f2b5c00fcacf003f1b8c00f401d801a0076147842c803300342c9400b95a2002e000800b93a2002e002800b800e002e00a800b8032002e4bc800b803a002e0ef800b8016008e5698023927a008e14d802386e2008e071802380c6008e45a80238002008e18e802382ee008e571802383ba008e2ae8ace80172b44005c01900172af4005c00100172744005c0050017001c005c01d0017077c005c97900170034005c015001722bc005c8a9001722c4005c00b00472b8c011cae100470134011c6050047038c011c28f00471764011c27700470244011cacf00472b64011c72900471bb4011c2f115dd0076006801d81c60a2a00ccad10033000400cc9d10033001400cc00d0033175400ccad100332af400ccad3003324f400cc01d0033077c00cc8b100332b8c00ccad300332b3c00cc3930033239c00c401d800200764e8801d800a0076003801d801a0076071828a800b001400ecad1003b1724567400595de001624c8005800a007611b8ace800b2cec002c497000b1264002c003000b00a4002c00d000b0004002cabd000b0054002cad3000b067c002c979000b037c002ca79000b22bc002c0e3000b0f7c002c293000b0014230400984fe001e00380098002002628c8ad0800f2b04003c00700132744004caeb0013086c004cad700130884004cacf0013008c004c38f00130054004c0270013002400ec01d004b0d9c012c57d0b7d0076003801d871e00762fb8ad28013001c004c38f00132b4c004c5f70013001c004c9d100132bac004c21b00132b5c004c22100130054004cacf0013008c004c05300132b64004c009003b25dc00ec38f003b2b4c00ec0e3003b277c00ec843003b0074012c02500570de4015c523005704cc1af402584aa2bba00ec009003b210c00ec027003b001c00ecacf003b008c00ec5c9003b274400ecaeb003b086c00ecad7003b005400ec221003b014c00ecad9003b0e8400ec38f003b2b4c00ec137003b139400ecacd003b00b400ec977003b00bc00ec0e3003b00ac00ec9e1003b29f400ec01d004b0594012c149004b0094018c0b10063039c018c05d019d00960138025800e))) (q (ReplayFast.packedGroup 4 0x2e56b800b8016005e56d80179712005e00b80208017038c005cae500170004005c00b003701fc00dc84500372b8400dc025003700a4575400b95ca002e5c4800b803a002e00d800b8002002e013800b8056002e569800b844a002e016800b83be002e567800b801600be2e8828e801714f4005c60700172dc4005cad900172b5c005c6e300172b94005c97900170cd4005c00b005f097c017c1330a9500b6008828a805717dc00040298bee00a6302802995a600a65668029870e0382013caeb004f0c144e84021803e0086000802195a2008656d80218f2e0c6200ac015004100964468ace80470014011caeb00471264577401d95ca0076002801d95d6007624c8aee80372b6400dcad700372b9400dc001003726ec00dc9bd0037006c00ec01d003f2b6c00fc777057d0076002801d95d6007624c8aee8037038c00dc01100372b6c00dcae50037001c00dcad90037000400dc77b0037000400dcad700372b6400dc6e300370a3c00dc019003714f400dc25f00410066082801982060bda005c11d023500160008005801a00164e88005800a002e003800b81c6002e145800b959e002e0058019916600660008019803600660ef801993a200660028019800e006607180198032007656c801d92f20076006801d957a007600a801d950a) (q (ReplayFast.packedGroup 3 0x12645774001801a000656d800180022bba003c0e3000f002c003caeb000f003c003c00d000f2b6c003cb39000f001c572400f801a003e56d800f89922bba005c00515c9000e008828e80030974000c2550003000c000c00100172b5c005cad900171b8c005c77b00172b3c005c0130017003c1b34005800a002e0068ada80072b64001cad700070004001cae50007002c001c10d0007000c00ac68d002b007c011400b95ca002e560800b81c6002e572800b801a002e56d800b800e002e00580158002005656b801595b2005637180158336005600b8015898a005600c8015802a097a00bc79703e9002e572800b95b2) (ReplayFast.packedGroup 1 0x2b3c000c5bd0003038c000c00d00032b6c000c00700032b94000c00500032bac000c00900030004001c0030017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000200000000010020020000000000010001000000001000000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000200000000010020020000000000010001000000001000000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x6000000200000000010020020000000000010001000000001000000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 60, 96, 112, 161, 173, 184, 225, 253, 254] 0x6000000200000000010020020000000000010001000000001000000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
