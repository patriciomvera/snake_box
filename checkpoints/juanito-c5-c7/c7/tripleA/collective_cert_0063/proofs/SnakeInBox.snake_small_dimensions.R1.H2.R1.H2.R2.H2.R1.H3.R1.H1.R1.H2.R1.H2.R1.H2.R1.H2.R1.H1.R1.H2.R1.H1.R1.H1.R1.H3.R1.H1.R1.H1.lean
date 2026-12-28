import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19e23c2780f)) (.fork (leaf 0x1021fc3c841) (leaf 0x14d86a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf45e13c0)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xca58d240)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x139842)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb255d2b8)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10a60d264)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdedb624c)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x137e6827e)) (leaf 0x1161f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1d638c35863)) (.fork (leaf 0x19a2b44888d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x12f8ae)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd5da4246)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12c6514a0)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbd5732e4)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x114621440)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe95cb252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3683d) (leaf 0x14685c)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [61, 54, 30] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xfe1dc1f837)) (.fork (leaf 0x19224444885) (leaf 0x151872))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf8dea25a)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd159b244)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13b846)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb7d68236)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10e615428)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe3dc024e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x142e7e284)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1722dc548a7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1318b2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x12581a)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13165b27a)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11ae2e26e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xefdd8256)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x157ea8290)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xc216410819)) (.fork (leaf 0x3105209411821441004) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12d8aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xcdd94242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13a8c4)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb4d622c2)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10c611420)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13be704de)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1d232454889)) (.fork (leaf 0x1622844888f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1308b0)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd85a9248)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13d8ca)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc057923a)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11762726c)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xecdd2254)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x153ea028e)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 26 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xc21742884d)) (.fork (leaf 0x15226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x123896)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x129e4c276)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11c888)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13583a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe6dc6250)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23b4688cd)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x132834)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdc5b1360)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13466127c)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc6d8630a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11de34466)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf1ddc3b6)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14b866)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 31 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 18 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x420740c815)) (.fork (leaf 0x1021f430841) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf55e33c4)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x121812)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12263d272)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11a884)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x133836)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdfdb824c)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13a66d280)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231444885)) (.fork (leaf 0x15a2344280d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xff5f725e)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x124898)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12d6534a4)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbe57523a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x115623444)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeb5cf252)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x150e9a28c)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 19 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xa213424845)) (.fork (leaf 0x15222442809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12e8ac)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd259d338)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x128e4a276)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xb956b2d4)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x110619268)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe55c3250)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x145e84286)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16a2644a893) (leaf 0x2bb))) (.fork (.fork (leaf 0x104151) (leaf 0x105e04262)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdb5af35c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x10c16f) (leaf 0x13365f27c)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc4581300)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x138840)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf0dda3b2)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x14a864)) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 15 2 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 18 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1422741081d)) (.fork (leaf 0x18e23c44887) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf7de825a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x122814)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x125643274)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xb6d662ca)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe1dbc24e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x142854)) (leaf 0x2023fc7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1722d44c895)) (.fork (leaf 0x1a62cc4a893) (leaf 0x158880))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x102dfe260)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd95ab248)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x13065927a)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13783e)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1488e0)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [128, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a23445885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfc5f125c)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd4da2246)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x107169) (leaf 0x13c848)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbbd702de)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11361f43c)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe7dc838e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x1458da)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb0559232)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xb215429815) (leaf 0x10960b264)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13f84e)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x120810)) (leaf 0x1141a1)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11f637270)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xf35df258)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x14c868)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 21 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 28 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3a06c0a813)) (.fork (leaf 0x1021f43c861) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf4de23c2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xcb58f240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12163b272)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb355f2bc)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10ae0e264)) (leaf 0x19231c44849))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdf5b724c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x140850)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1021fc3e87b)) (.fork (leaf 0x19a27446885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfe5f525e)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd65a5246)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12ce524a2)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x11d80a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x114e22442)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea5cd252)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14fe9828c)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 10 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 45 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x19226444885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf95eb3d4)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd1d9c336)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x128649276)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xb85692d0)) (leaf 0x1b22e44c819)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10f617268)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x128820)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1438d6)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2023c4608b1)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x105603262)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xdadae24a)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13e84c)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xc3d802fe)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf05d93b0)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x15aeae55a)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 2 3 (by decide))⟩,(up h 76 [92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 27 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 12 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 18 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x12e23c44887) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf75e725a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xced96242)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x124e42274)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb5d642c6)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10ce12422)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12781e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13ee764ea)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1da3345688d)) (.fork (leaf 0x1a625c4a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x101dfc260)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xd8daa248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x10216d) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11862926c)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xed5d3254)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1546a128e)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15626c4788b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xd45a1246)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x12a64d276)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbb56f238)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x112e1e26a)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x10317b) (leaf 0x149e8c288)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x119802)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x108e0a264)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdcdb2362)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x134e6227c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc7d8830e)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11ee36270)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0x12c828)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x161ebc296)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 43 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13a2540e815)) (.fork (leaf 0x14621441803) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf5de43c6)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xccd92242)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12363f272)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb4561234)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10be10266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13b66f280)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x15a29446885)) (.fork (leaf 0x15a2744680d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1005f925e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd7da8248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12de544a6)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbf57723a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11662526c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12a8a4)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0x1478de)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 26 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 29 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xf21a42c849)) (.fork (leaf 0x1922a448889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfadee25c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd2d9e33a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12964b276)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xba56d2d8)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11161b268)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe5dc4386)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x144858)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1a2334648c5)) (.fork (leaf 0x16a25449885) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106e06262)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0xdbdb035e)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x133e6027c)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xc5d84306)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11d633270)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf15db3b4)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x15e6b5294)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 31 2 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x15229c14827)) (.fork (leaf 0x19222443885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf85e925a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd0599244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126645274)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11b886)) (leaf 0x1b22e450899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x141e7c284)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1622b4548a5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x103e00260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd9dac248)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x130e5a27a)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc257d23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x119e2c26e)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x1576a7290)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [80, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 47 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ca38c32863)) (.fork (leaf 0x19a2b44688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xfcdf225c)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xd55a3246)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12be50278)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbc5712e0)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x113e2043e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14ce9228a)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xea15429815) (leaf 0x109e0c264)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12689c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x136e6627e)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc958b240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11fe38270)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf3de03be)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1656c3298)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3205c0a813)) (.fork (leaf 0x1021fc30841) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf4de2258)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcad8e240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x120e3a272)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb2d5e2ba)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10a60d418)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdedb636a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x105177) (leaf 0x13866927e)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1021f43c875)) (.fork (leaf 0x15a27446885) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfddf425e)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xd5da4346)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12ce52278)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbdd742e6)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x114e2226a)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x1468dc)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 32 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 13 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 10 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x820fc1e83b)) (.fork (leaf 0x15226444885) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf8dea3d2)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd1d9c244)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13b8c6)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xb8569236)) (leaf 0x17226444819)) (.fork (.fork (leaf 0xc216424819) (leaf 0x134838)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xe45c124e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x143856)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x2b5))) (.fork (.fork (leaf 0xc214426811) (leaf 0x104e02262)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12589a)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x13165b4b4)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc3d8023c)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11b62f26e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x157ea854e)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [68, 92, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 5 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x14226410819)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf6de625a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xce595242)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x124641274)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb55632c4)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12266)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe0dba372)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13e6754e8)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x340580a012223044010) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1015fb260)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd85a9350)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12f65727a)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc0d7a2f2)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x117e2826c)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xecdd23a2)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x153ea053e)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 33 2 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 40 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 11 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd3da0246)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x129e4c496)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xbad6e238)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1358ba)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x102a03) (leaf 0x14968b288)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023fc788ef)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x108609264)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb224a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1346614c0)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc758730c)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11e635270)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xf25dd3b8)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14b8e6)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 10 2 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 25 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1322540c815)) (.fork (leaf 0x1021e430841) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x121892)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x122e3e272)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb3d60234)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1338b6)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdfdb836e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13ae6e280)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13a25446885)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xffdf825e)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xd75a7248)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12de54278)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbed7623a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1368bc)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a824)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x14785e)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 11 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x19231c24847)) (.fork (leaf 0x19226448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfa5ed25c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd2d9e244)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x128e4a492)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb9d6c2d6)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110e1a268)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe5dc4250)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x146685286)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023fc608bf)) (.fork (leaf 0x16a2744a893) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106605262)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xdbdb024a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13365f4bc)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc4d82302)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1388c0)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db256)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14a8e4)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c628c31823)) (.fork (leaf 0x14e25c47887) (leaf 0x150870))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf7de83ce)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x122894)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda19431845) (leaf 0x125e44274)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11b806)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10de14266)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1428d4)) (leaf 0x2023fc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1822e450899)) (.fork (leaf 0x1a626c4b893) (leaf 0x158900))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1035ff260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xd95ab354)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1306594b0)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc1d7c23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1378be)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x156ea6290)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1021fc3085f)) (.fork (leaf 0x15a2744688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xfc5f13e0)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd4da2342)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13c8c8)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbc571238)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x113e2026a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x129822)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14c69128a)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb0d5a2b2)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10960b414)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13f8ce)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x120890)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11f63746c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0xf3de0258)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14c8e8)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 31 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1a624c29813)) (.fork (leaf 0x1021f43c841) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf55e3258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xcbd90240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x121e3c272)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11a804)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdf5b736c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x108177) (leaf 0x1408d0)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc4087f)) (.fork (leaf 0x19a2b446885) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfedf625e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xd65a5348)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12d653278)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x11d88a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeadce252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x15069928c)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 10 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 45 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1021f42083d)) (.fork (leaf 0x1922a444885) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12e82c)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd259d244)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x128649490)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xb8d6a2d2)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x10fe18268)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1288a0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x13a2644a893) (leaf 0x2b9))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x105603404)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xdb5af24a)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13e8cc)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xc458123c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11c63126e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xf0dda256)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x15b6af55c)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [30, 32, 62, 64] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 2 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14e23c44887) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf75e73cc)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xcf597242)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x124e42482)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xb65652c8)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10d613266)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12789e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13f6774ec)) (leaf 0x2023fc7d87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1422744c895)) (.fork (leaf 0x1a626c4a893) (leaf 0x18c711620))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1025fd260)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd8daa352)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x10316d) (leaf 0x12fe584ae)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11e80c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x118e2a26c)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1546a1540)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 33 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 46 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1962ac4788b) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfbdf03de)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xd45a1340)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x12a64d498)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbbd70238)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11361f26a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe7dc8250)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x104a07) (leaf 0x14585a)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x119882)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x108e0a412)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xdd5b324a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x134e624c2)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc8589310)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11ee3646a)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x12c8a8)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1626bd296)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 10 3 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 25 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 6 7 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 31 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13225c0c817)) (.fork (leaf 0x3105209411822042804) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x12d82a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xcd593242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13a844)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb45612c0)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10c611266)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe05b9370)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13be70280)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x16a2944a885)) (.fork (leaf 0x1422444788d) (leaf 0x15787e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x130830)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd7da834e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13d84a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xbfd7823a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x116e2626c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xec5d1254)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x15369f28e)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 17 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x19a32c2684b)) (.fork (leaf 0x1922a44c889) (leaf 0x153876))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfadee3da)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x123816)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12964b494)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11c808)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x111e1c268)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe65c5250)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a4688c9)) (.fork (leaf 0x13a2644a885) (leaf 0x63e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x107607262)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xdc5b124a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x133e604be)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc6585308)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11de34270)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf1ddc256)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x15eeb6294)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19226444887) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf85e93d0)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd0d9a244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x126e46274)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xb7567236)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe35bf24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14267d284)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1722d4548a5)) (.fork (leaf 0x1a626c49883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x131832)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd9dac356)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x130e5a4b2)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11a62d26e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x1576a754c)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 11 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2744888d) (leaf 0x15587a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12f82e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd55a3344)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12c651278)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbcd722e2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11462126a)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xe8dca252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x14d69328a)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb1d5c2b6)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x109e0c416)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xde5b524c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13766727e)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xc9d8c240)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11fe3846e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xf45e1258)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x165ec4298)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 16 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 13 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 31 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269446b88d9019a13043db4e099ba238244d14dd1932a37444cb4e099c12380c7038991132625ec4be8e051246250c63a89731c17258440b896298eb31d44ac4e0592fa25ec48c880d1235381e7018e071251380e7018df91225380e7018c7b1205380e6ff8e0311e538266fd8e089bff37ec6ff88e09bf737ec6e688cc9bf737ec7008df7116e22e445788b11142223444387eb111138267048dff1c06381c6fc8c7b12f231d44ac897712c6258447088f31206244c49489431246249448c891b1222240447888df11ae236406884c50f6d31d67038dfb1b9a37fc7018c7b1bf2347463a8dfd124e22dc4a088cd12b6238449e88f31246240c4894e079c0e37e448a4e079c0e31ec4824e079c06381c47a4e039bfe380c4724dff9bfe37344674dff9bf637fc45e4dfb9c0237ec4514e019136372c44e4dfd9bfa2522704ce091bf231ec7038e031b9a37fc4ae895f129234744a08c75124e245448288f511ca233c45d8dfd915e1fd44584c7592922464405891a9a3b2524497880f126138267048e031c0e37e463d8dcd1bf625144a3892f1262347446788e511ea241448a892712522464489890311e623844668c75114622dc04e88ae98eb226c63a889c9a3b37fc6fd88bb117a22c44518d1d113938267048df918f6381c7018dcd1bfe37ec6fb892b125a246448a890511ea238c47288d7119e22ec45e88af114a006c443888c9c07373470188d09b9b23146e688c69c1337e470489169bf324246eb890a9c1331ec704890698f723e46e788fa9c13381c70488f69c0f381c70188e711d2235c46888c518f6231a704ce091c0e23aa704ce091bf22352704ce091bfa230a704ce091c0222b2704ce091c0a2262704cc6d18d62212703cdf91c06234a6fccdfd1bf223026fece011bfa22aa700ce051c02225a702cc6b18d2220a701cdf91bfe22fa6fccdfd1bf222a26fece011bfa2252700cc6918ce22026ffcdf91bf6229a6fccdfd1bf2224a6fecc6718ca21fa6fdcdf91bee22426fccc6518c621f26fbcc6318c221ea6f9cdf3184937d66118df38f9a30826f3cde7161937c66f38b0a9bdf379c5844ded9bce2c1a6f5cde7160937a65818de78f8a2c026f2c0091082002a6f1c009107e002a6f0c009107a002a6efc0051072001a6eec005106e001a6edc005106a001a6ecc0091036002a6ebc005100e001a6eac0011002000a6e9c0010ffe000a6e8c0010ffa000a6e7c0010ff6000a6e6c0010fee000a6e5c0010fe2000a6e4c7cf0f8e1f826e3c7cd0f8a1f7a6e2c7c70f9e1f726e1c7c50f9a1f6a6e0c73f001536fe39e800a9b7b1cec0054dbb8e72002a6dcc737001536de39a800a9b6b1ccc0054db38e3e002a6d8c71d001536be38d800a9b5b1c640054dab8e2e002a6d4c7150015369e389800a9b4b1c440054da38e1e002a6d0c70b0015367e384800a9b3b1c1c0054d9b8e0a002a6ccc7030015365e380800a9b2b002c37f80089b27002c37e80089b23002c37d80089b1f002c37c80089b1b002c37b80089b171b8c0034d898dc2001a6c3c6df000d361636e80069b071b6c0034d818db2001a6bfc6d1000d35f636780069af71b340034d798d96001a6bbc6c9000d35d636280069ae71b0c0034d718d82001a6b7c6bf000d35b635e80069ad7001c35d80049ad3001c35c80049acf001c35b80049acb001c35a80049ac7001c35980049ac3001c35880049abf1a940014d5d8d46000a6adc6a1000535662c480029aaf161c0014d558b0a000a6a9c583000535462c080029a9f141c0054d4d8a0a002a6a5c50300153526280800a9a8f13fc0054d4589fa002a6a1c4fb0015350627280029a7f138c0014d3d89c2000a69dc463000d34e623080069a6f117c0034d3588ba001a699c45b000d34c622c80069a5f115c0034d2d88aa001a695c451000534a622780029a4f10dc0014d25886a000a691c41b0005348620c80029a3f105c0014d1d882a000a68dc34b001134661a480089a2f0d1c0044d15868a0022689c343001134461a080089a1f0cfc0044d0d867a0022685c33b0011342619580089a0f0ca40044d05864e0022681c32500113406191800899ff0c840044cfd863e002267dc31b001133e618c800899ef0c5c0044cf5862a0022679c313001133c60048311001533be004830f001533b6004830d001533ae004830b001533a615e800499cf0aec0024ce585720012671c2b70009338615a800499bf0acc0024cdd8562001266dc2af00093366156800499af0aac0024cd5851a0012669c28b000933461448004999f0a1c0024ccd850a0012665c283000933261408004998f09f40024cc584f60012661c2790009330613b8004997f001413a8006997b00141398006997700141388006997300141378006996f00141368006996b001413580069967096c0004cb184b20002657c257000132b60b38000995705940004ca982c60002653c161000132960af80009947042c0044ca18212002264fc1070011327608280089937040c0044c9981d2000264bc0e7000132560728000992701cc0024c9180e20012647c06f000932360368004991701ac0024c8980d20012643c0670009321603280049907018c0024c8180c2000263fc05f000131f6027800098f701340004c798096000263bc049000131d6017800098e700b40004c718056) (q (ReplayFast.packedGroup 6 0x3b7c6e14fa98c4e187c3df811702e23baa7d3c11d02421f5a7d2c46d0b4a16ea7d1c7b701b2202406d4fa18f6a104c42484109f3f00dc03b80ae9efb3df43c487be9f3b1de443187709f371edc02b80d89f331efc0ba81949f2f1d0c6e44f9584961f2a7c9c77710de1dca7c8c2a50fa1388e3de85ed1c453e3e0968dc69f1b13743db4f8b85aa035a7c4c7d1012202246e1836d053e0e527c3c0211f0b01dc7c1c0811b853e067c083af0fa93e063c887d307561f027bfc24d0f953df61bf87d09ef703843db4f7986da0e52662ccc519ba32146e14f778f7e3dbc2d381750f813dd67a38f2f1d0d3dce35587ca9ee302b43f380b09edf064c3df4f6d8c3e185c3df87c102ea064a7b5c3930fa13da63df8c871906064a7b3c50f0ae93ab675687d29ecb1f2c10b824a9ec7383402b8f619e521f2a7afc5930cb13d761b787d09eb71f2c130820f04953d663e5824d106209427abc7d5039e0dd47404f558f6e136c42584d89ea734446e34f5181ae1eda7a7c07d00ea370a7a6c7bf0b3618b42ee4f4b844a1f227a4c7b709b6214c26e4f478eaa1d446e44f4586de16e27a1c1910f7d3d063af87611b913cfe25484af0fb13a762928e9c9e7b10ec21f87d89e77385c2e04f398f6a111479bc65f081d3cd63e983fd03760e84799c3d710660f52798c1bb07fa071c1034f2f8eb21d4c6e44f2d82961ee2795c4790b713ca63dd874b1e4f164c2ba4e7f8f7e39fc2ee4eff8fa60b1c77f4f2588f214542e04f23831e1efa78fc7b50fde3c7a790c3d90fa53c7e01187b49e2f3c5c5d34f159e2a2fd278ecf1717513c6e78b8baa9e333c545fb4f17974637745d24f1597e2378c5f94f138fa60ea40dd83d49d6b155475a4f038f7e073c7814f118fa60b0c1ea8ce106053c3e17182c306053c360e787bf039e071c0eb87c10b36176a762cec517753c2e7628bbc9e133b145df4f0797960bcc5e64f058c22185c30c87bf0faa3c0e1ba818e9e030b3413f4eff873e0f4a77ec7d305860fec1cf83d89df71edc7768dc50956135a77cc4ad1dbe3aec6ee8dc29def378418e4ef581fe13bc0594ef38f6e12d437284d89de3185c32a4eef8c161f02776c46b08fa3712775c1970f7d3ba637487d305ba1f2a773cddb06da09fa772c7bb0aea15f46dc8eb49dc708a43e44ee1829a1ee276fc4b301921f0276ec7c309de194276dc3cf0fa53b661d083d29daf12f46e24ed58f7615d42be8db90e9e3722769c6110ca93b4614d82931b853b3e1ea87d29d9b0f443e94ecb8af21eea764c7bb0aae15e2763c52b02561efa762cbb71bbe2ee2761c7c301f60802760c3ed1a260fc275fc3350e621ee275ece890b713aee37286e71b893ae63dc810f022e387a75bc7ad0fa93ad62a78dc89d67166c2df4eb180aa01443eb4eaf8fa63314756c36d079d3aae6418ea3198a0bf2754cd071b8d3a9e22286989d4b00ec21487b49d470bfc17e8cd319ae370a750c7b90666010c0a44e9f860620c417f4d2d9a5a37126bdc7bf0bba175c2cf8d7b1b8939fe73f8e9d8a52372274dc4870bb53a660e081df1c5d3a5e101882304013a5621785429d270bf4748c2d505a21edc747c44b0f953a3628d850b1b913a2e1d187910fa93a2628e87ba9d0f0fcc3ea4e859bc6371a741c2990522370a740c3f10fa939fe3df85250b3a177273ec335072539ee3a687ba9cf311d42dc4e778f8603cc3284e7581ea03dc739c6510f8539c662f8c6e9cdf31746374dd59baa2e0a736cdd5170139ae6ea8b7e9cd337545be4dd39ba62932733cdd3149539966e98a489cc7374c5234e619ba6291272fcdd31485382670489da9c0b38144e34e5d9c0a271272dce051385396670289c09caf38144df4dd19ba2268272acdd1133d394e6e8899c9ca337444cd4e4f9ba22662703ce07131d3936703898c9c07380c4b84e4b9c0625ba6ffcdff127539266ff89389c33386448f4e479c3224726fccdf9121d39166fc890c98f731ec47f4e4398f623f26fdcdfb11dd384e70988dc9c83384c46d4dcd9b9a232a71fcdcd1191380670088a09c7b380444f4df79bee223a71dcdf7111938e663088789c6f1f3c3be4e358f9e16a2719c7cd076138c63e683809c5f19543e14e2d80521ed2715c59b1c520dd43df4e298b36169c713c1950f7d38963de8e238a1e16e2710c7bd039e071c3df87c10b3616f270fc1510f71332617e8cc9060138763e387b50f96086c3364e1b8a4e14b46e44c758f92083c13082249bab2de46ea8b7a9ba728fc6e98a409c0f380c4ba8e0718e9385604980950f7e370c2468ddb1b89380e6ff8e031c29381e7018e07128537fe70c8dff1241380e6ff8e031249386648c891b1c2f01fc3db847b01061ed270ac93f12aa255c68e89389bff37fc6fc89109bff37fc63d89009bff37ec6ff88f09bf7384c6fd88de9c27235c46c8e0d9c1a1edc22687ba9c1b01643da84490f7538267028e09139138164dd8dd9137938267048e071c0626dc4d28e111c0a25644a08943125e248c04d89189c0b37447048dfb1bfe31ec7018df9136e38444dc89a11c1e26344b98e0511be23c4706890112222492708c9a7134a204c4a44e0f934e26944bd881912f938366fd8dff18f637e44d389a512e625d44b0896312aa24fc70288df11e2240448889211232246c06584bf0f6d38164b18961134e) (ReplayFast.packedGroup 6 0xfd43ea51358d3e1f2a899c68d0f9144c66f0870ca25f080c3e1512d84121f0a895c5470f7144a61cc87d0a24f0e5c3e8512584021f0a891c2070f8544861eb87d2a23f15243dc511d8a861ee288dc57d0f75446626c87b6a22f13543db511588261ed2889c0db0f6d44462dd87bca21f16e43de510d8a8a1ee2885c0dd0f6d442606f87b6a20f093c3e551059bb609fa881c2530f95440606c87b6a1ff009c3da50fd80421ed26e7cdcf08a543ee34487c8a1f31a1c3e450e39b76438a87bc26504c21dbc39487c8a1eb1edc16d8fa29aaf355c3ab87d8a1e71a643e54e8b807202aa7c0cf811d161f02878c7491e8d43be39687271b913ee675284271f721ed2876c0890122370a875cddb0d8d43a666b8cdf1fc5439e3e8840121cb0dd484250e39b5a41da7bec7b90bca3a742a35099a1323df2870c7bd08e217c471250df8b363dda700ce01116941868308a52a1bb418452a50dba0c2295a86ccaa3154d435e5518aa8a1ab2a8c55250d395962b3a868cacb15a1433e5658acca0bf417c56f50cda0be2b82865d05f15b9417682e8b9ca0b7416c5e25059a0b22fb282bd05717f9415682a8c04a03b4074615502ba05630ca829d053188543268308a58a18f418452d50c595462aaa861caa3155943065518aaea17f2b2c56950bd95962b5285dcacb15ad42e682f8ae2a16f417c57250b5a0ba2e7a859d05d174142c682d8bc6a15f416c5e450ada0b22fba855d05717fd42a682a8c06a14f418452e50a5a0be2b9a851d0531889381670289d8a1434074616509fa05630d2704ce0913e53a563dc85f11d2942762ac85511b91426e66a8ccb016142661bb87d0a12f0d741af8dc6a12b199c3a4870c9e4f3c9c3dd50938086011434350919faa06c2847c7b7059202fc06e508d8d5e41d2845ce1708f202ac844c0370f69421e28a87b4a10b0e543e850838a4614346e4508180f602aa83fc3910fa141f62cc8542a0f71ef42df8d310b7141e62c7876ea0ef352c6e4507581f60bf2839c7d507421f0281fc7bd0b3e40fa838c3df0faa418c7fc506f9a6634d4777506d8f7614442218dcca0d7166c2e050699916370a833c4ab09623712832ce0d0886112c7ad87b4a0c7074431a87be9c9b1f4419983909c0f08ac11787d69c770e7c1f84df78fa20e441ca8ebf06ea1dbc3ba88730fa938467068fcc9ba31ed401087e3004937362ba87ba9c271eec2a7857a9c1f030c6e14dfd9bfa2542704ce091c0b38147078dff1c3237e463d8dfb1c26373470088b5115e37444d989a51c9202844974e0f9c1e380c6e889b31c222542707cdd1136a39544d98e0f131137f66fe8d1d1c92254a6fecdfd1c0222d46e68e131bf631ec6fc8e191a3a24d2700ce011bee38e443b88751c76221c3f288889ba337447038e4b12c62584726897b102e25f2830c7bb14a2165c527505fa0be1f0483087c315b6072456c505fa0be1f5456d863315b1418656d8fc115b1417e56d8fbd15b141765cc8ddb1735416e82d87b717860b5c5e0505b97863ba45e0505997d237845f5505797f63afc5fc5055980237946015053a0a61f043e98c411d1630fa829cc411f0230fa80ed01d0fa540ae6178c3120563df67be87d4a05740ac3e850519eba0f3a661c7b701b6035c40282fd060233246618ce31b85413e093811f0fad413658786611621412e5908b230d0219d43ec5049811a023c3eb50478a1e150a822c07701023f7a7ecc0371fb1410e7e78f2ca0831efc6698cd1031940fe23485bca07b176c3df503b8f8212e42d28eeea06b40d43dd50398a1e15d42c68591040a1f0a81bc7b71c1a111c7a8807b0f6940d62c68f66a0670b340408ee6a03f1f04308901ea06300dc7b88cd31f0540be6ef8dc4a05b16840ba87bea05730bc1bb8c30a053143c2e050278b821ef2812cc5118a9408e1ba8396a04302f40618e82a02f405c6dd8db91ee61dcc81087c30fa606ec3e085550f7540862c987baa03f166c777501d984e3d7461450179b7636e47b9877301fe405c3dd4fd38b363f4a80dc7d1054a0e4a80cc1b30f81405e2cb85930fa240563e1840b0401404e08c81150fad404608d81291b8d3dce1328f729fef10147fb500f88161f42806c9dd0a56277a805cebf0eed40263f680daa00f0b443e950058f961a74436869aa0070b141678dc2a0030a8c02180aa9fff103c3da4ff98faa3df47fc4ffd85421f4275fcebf0fa13fee6e68e129ff31ebc3ea4ff785420bf27facb0f0cd62c427f9cb211646087c11187d69fe3197c3da4fef999a3dba7f6c481090637127f5c7b10fa93fa634e87ca9fcf1eac3ea4fbb817a03727e0cfc11f753f963dc8511084e150a7f1c7cb049e1fbc12a4fe18b2e164c1044fdf85c60ba46e14f2b8a2a3caa787c3fb1e1d3f7607d8fdb9f723b447eccf83012202b27ebc0f305aa03727eac0bb017e370a7e9c7bf0c22178c2ee4fd18f8206bc64881b29f9f048c08b8dc69f9b15e42ba8dbb1d193f2e3a68fc987a61f4a7c1cf710156200c7c14fc78fa2178c7c887bf1f8b0dd41c94fc382ea17027e0c1df0c321f027dfc4ef05aa3d427dec1d703c61f0c7ddc6210f7d3ee6044807701693ede3e18403039e080a7dac03701561ef470b85ba9e7f19c433c8f3e9f671b4c36a8dc49f631b5c1c94faf8066021c0574fad85820b8c1834fab818a))) (q (q (ReplayFast.packedGroup 6 0x1f4474190a986fa4212850cfdf1d060c0a72ccb3d16ad415659e8b52a1af2c545924de9962a2caa78ecf1d1bd1432e8658de8a0b7416c86b505794ea435a86ad05b21a942c653a90d49e333c645325061a0c22992855d0ab14293c264fd8a14a17327ec50d4e4393a2278a72bc9d113d1393e7278e56a19f433c72190b91e3b3c74784905ba0b642c478ccf1920ae42ae85590551cb2428485450958e5242527ebc4ef1fad42866fe90a09c0338046fd51939c02464a6ffce011bfd46567009194a19f38048674e439c02390a85cce0121713c767008f1c9e133804784505b9c02416a858ce0121613c667008f18a0af380482b50ab9c0242aa82ace0120a939667008e58a153380485450a19c0242827fdce011ff540ae700902a9bfb38046fe51979c02465a724ce011c9146b637a86eca3571d8c33751a98ec615828d3c7630a6946963c985aaa34707ac1b451a183d60d628cfc367067146761c28382a3370edc1da5199876e0d5a701c3b3013137fe6ff8e02a32b37fc4b551979bfe465a724ce492329464e72491929ff73fec4b3502ba056259a6fdcdfb12cd465e7fd896ca32b40ac4b651939bf625b26fecdfb1bf9428e8518c4c9be730646f94df9982e37ca856d0ad181d397e72f8c0ea16742cc6fc50dda1ba37e28c8d0b317a9463e86e8bd49bab2d8c6ea50db96c6436a8c6cb6121b538e659b8b4a9c7f2cd45a550bb966e2d326f3cde7163d417e82f8b1ea183430485d50b7a18242da78dcf1b216d39065378a84a03b29bc5434dd3944a374a704ce09141939567048a0a9c97392c72a4e039c0640727fdcffb129937ee6fd894ca05737ec8154c7b989e315271ec8871c7939164448e3ca13f221c84f4e199112427a82cd059181942d685a8e189bf342d45eb4e47a16a2f4282ed05d179d386682e8bd29bf737ec49a4dff9bf637fa7fdcdfb1ff5428e61e90a2a0a730ec8294df3983e37ca6facc1d1be942b65f190ac9cbf2f8485650b3972242ca86ecb8f216537565bb8dd4a1b72dd46ea4e6d96e639b2864cb711cd939ae5b78e6aa18f2db47354e6996d639a2853cb691cd1433e8678b269c87390c58b50cf9c862c4a6f3caff1bcd417e57e8de69be32bec6f850cd95f237c26f7caf71bdd37ae57a8dee9bdb2bcc6f650b9a17237aa6f4caef1bd5390e7218de8a173390c57850bb959242ea85bcac7217542f656290bca14b2b0c85e50bf958242fa78bcabf217d434655e90d0a1a72aec8684f1d9e3a434a865cab721a5390e72190ca9e3b390c55c50c19542430278dca9f2181430e54e90c29d8b2a6c86150c595324312785ca972189435e54a90d6a1b32a4c86b4f099e12436286aca8f21b1390e72190d49e132a44721ce4314e5416e53b8e439c86298a858ce4314cd374e51e8dd29ccf28ec73350af9472399a732ca371cc93c5651a8e649cc728cc7314e619462398a78ccf191cc141865168e609c87390c8304f19945e390e7218a12a0af285c721ce4313f142ae4fe8e439c86278282ac9e51c87390c4e74e599c86274a72ec9b11cb9396e4d78e5aa15342a472c4e5793563962721ce431cad42a672189ac9cab262c72a501d93123952729c9871ca539464c28e52a14342847284e4f93023942721ce431c9d42864c18e439c8625926fece4312d137fe6ff8dfc9c9339246fe4e439c86252a815c94f1c87390c4994ffb9c8624da700ce011ff539be62c8e6e9c7b21d471e509f90ee38f26f9cdf3213d37d66fa902a9be737cc8504df59bea4072856d0ad2151416682c9054a15b42b48555059a0b2415a856d0ad1e31416682c8f14a15b2f9c856505997ca4162859d0b3215d42d685a90b0a0bb417482d50b3a1663c2285ad0b51e15417682e8ec4a16742cc5da50b5a16a2eca82ed05d176142ce8598f1aa16b42d478e505da0ba3c5a859cb97216542d65ca90b4a0bb2e4c82e4de995da37a285dd0bb214942f685e90b6a17f42fc85c50d1a1a24332869d0d320bd432e8658ab5219d435654690d49ba7374c8534e679cce431a732ce652191398e73190da9cc3398486e5061a0c228ac72f4e579352395a727c97f1c9d37ee6fd8e189c87390c7234dfb9bf637e2721ce431c8937ee6fd8c7a9c87390c4768e41116638fa71ece3d1c72222a8c5c42f0866462670b80aaa30f3d743e94e7198ae39c46298c51189e39bc62d884718b140e681c87baa12b147c84a4fbf89ea3efa7ebcfd70f6d3f367e687ba9f7310bc7dc5037889640da819c2992065422e238908a9f4b3e943de4f2b9e561ef27b6cfc11ed93c9679287bc9da73b4c3e14f019bb63c0273ece7d0fa13ace75987bca30b3afc19b51839c1a016a8c0c3910fa13cc679887c29e3f3c7c7164ec19d821f528bfcddf057d45f66f2834ca2f706d43e05179835e1f028bbcdd9021945d60d587c0a2e706343df517187da1f528b7c60f0f8145b62bd87baa2d715dc3dd51698af21eea8b3c6570f85459632987c2a2c7181c3e051618c121f028afc2270f9145761c887d0a2b71ea43ea51598f4e1f528abc4db0f6d45560a787b8a2a705243dc51518bae1efa8a7c60d0f8145362ef87bea29717743df51498bb21efa8a3c5bf0f7945162de87bca287135c3db4e31a13238c28a0cdd708c938560458e14a27f378c390513d8d161f2289dc3ef0fa944e60d687c0a26f) (ReplayFast.packedGroup 6 0x55c8bc5291a12e3a1a73fc5e50b3639fa947d28f0f7146465998b4716ba432486d8b8d232246f472f8b1917ba37b472390d3171643648638a7916b229a45a18e61165a28645918b210cfe47fa947c50f24b14a3675f907ea5173aac056521d9e9a4872944cb2310562c82943cb0f04362c42942c83106054a0e0e79122a5030704891527f8a12409a76fd19512c6258425a8edea4fb258c2598960a42f434c50c921721b149ee5348a78a4f3277c91b89dca42f485c53c52779d7e41fa93acbcb179a0be417b8dc2a4e724bc0498930a4e319748794edf9292464c76f892e9c7b2d444178b4e9dbf25248c991951262258476f8e3ca4df15542a787230e523722936cb0f0cd22c42935cdc91e8e1c8c3bc526996a22d3c11a822d0fad499e1978dc6a4cb219c88851d5a3aa1f02931c0c31e9d49861be8f6ea4bf1c943958dc8a4bb277c70d89dca4b72c8c1108b20a4b31ee42f28f7d1d3a495e428911ea4ab434c5c58ded218e2c645ad925396522cfa71ec4871c29427e84f840d1c79494628987baa49f196c879509d9d0a427267eccfd1a2e371a926cf51102e038a925ccd51ed549267bd87f9221548ee53c923aa48f0aa43e452458a1e1eea921c4271d4a1f2415480aaa4731aa491c50878f723a9401c9087223949065a88233169d48fe87680b0a47b24bc2438930a47743648695233896a48ca91cc2d30f9548de70d8de51f1d46ee6f48b4516be432486b8b4116b646ea91ac5190f6948ce7d584ad1bba371284ac41d0fb137866f09094a463343c881522f9c1a3732916c0951b853dfe70d8f98a0c7418c3ea502f891a40bc6e152238a62488a912d1951ca2396c4ea9224a4432d441188b4e9c0f1f2c703922110523dfa915c9df20222772914cbcb179a0b9c913c2eb1b8548964f38e5713be393c2e289311c01488e2978dc8a4431f2c8838f95041a381e047808d1c0e43b290fcc13212e304290ec1c70f81486e05887f30169486625a84ad1b89485e7308a68a42b37e48515213a3e637e2908cb0f04222c427ccce291f321f02907c7b71faa442a906c4710f6d482e2ae855b1b9148263db844308de445a903c7cb0dca112c26f8d8b200948163e4844308961ed43e59203807a31d2900c7d51f7a45c27b6cf771eda3ef43ea51ff9422427450750438fd2044482151fd990633546e151fb982630441b183610fad47e64578045116147de52f902d14c147d65a88b4f1c661a3c3ec51f398263cbc60851f193be04944ee51ef85da097c18351ed9ee61dba7c7cec71f1d47ae6828dc6a38f45b470991c6a3d3258c06089609c672d4434a8b4e9987330c3de4e899d121dda8cdd19b1c6541067e78f22a3bf36cc87d4d5ba26644d420f8d5b0fb1330e66191df208247a470682471e521f2a8f4ccc31ee6477c73d87d107760ee427787b705aa13d47df9113190a33a474191e90b261eea8f4c30322ba3afc3b7908523cf1ecc1ee87d4a3cb41cc7174f279e8e168c3e04cc3a3be39ec1dc904109de1edc16a84f51986383479351e38cba44c28f0cf470ef1477e3e88405208213bc3db82d510b6477c3da8f631f7e385c7a28edaa3bf1f44202904109de1edc16a885b08ea3d1476d51dd8f721cbc74a51db8e8237228eccbcb19962f327a0cc131e8230428ebc7b921de3a5279bcf370f6947566e485a30a9e453a79bc4251e6d45ce6a7916ca077111c7944ccb8de2332a827cc130eb63042744c8710ee133ee7fb87c8a013370c74182eb06054106820850f0f75410627787b705aa13d47c087b9208237843e8840506d60cc43dd85190a161ed48048ce91db633ec74487c1209e1f543d9903a9d13101416a80bb1d123a0c0428ee6a0773d1c30b8ff9224d413e6649021203e408c3df4cc986060f748944ef784323bda744c0bb1faa3a0c1818cd122513f5e35487caa01313bc3db82d509ea40247eb50418f7213bc3db82d509ea41048858f510fa21eec706859309de1edc28c87b500ae1f2c3a58ecb0a36142c2028ce91d120b5427984f509d63e046648f7323a21f541ce83a10f8247247648e8d1bc6371c827903b22e63a0c6488c8f22ed45ce3df8375080a33a418183e305d245cc6e1836d1bed40ee1d087c1080a33a427787b705aa216c27a8f8120e6407c2cd903b204212f405e90a11bb63b9c7f68dc504261e2c3e485e10e46474e8718774a09f413c7e78caf0f7e0c0c810901ea3a31ecc7a3877299931d2c765840505aa3fdc17e8cc90f920a9c14c86a91faa1f048e485531d1a1c8c3ba8dab1aae107c87d51cf8f6638ba827cc7723963f3c05c901f0f7d466e8cd81e6a027404c8278dc6a39b3f3c8b9cc91191245ca8e5c0552026371c093811f1d6147263a285551d95471e2aa8dc8a3631f047c090732361332e3778dc4a0831eec2c984ef0f6e1eec28c87b505aa13d43f6911319d246bc04280790a36142c3dc885b1f021f442028e8321420c0c3ea82eb0f663d1c7f391b720e6185c3df87c11f9e3a640d490410606332c6669172a37f21148df51c599c2370a8e1c2ef05ea1f5a8e0cb510d222d3a8decb33165e46348de51bf9fbe0c0a8decb4716862d745ac90c92377431c5c68b8b2322391c5ee8e5ea3730df47b550738c22187c83951b7873a0e9c8dac7d52367185c3e051b18b36453a8d7c079010a370a6fdccbd1976)) (q (ReplayFast.packedGroup 6 0x47b28e4d1c90f7540ee81d87baa45f165c9175249a4921eda84fd09f0f694dc68169018a6df0b0c7e48ce106054db60c080aca6d70dec6e353698eea21cc3b753678b4644428edc74723b54d2e59f8b4126962cea9b2c2c3059a43b29b1c7d106ea3e247b853618c2e453292ac3dd06054cc675280431e721f22872c7d1054a439296fc6a91d4d396e8ca8e511cb64b7c3df8a8b24e63c2c7008f171c9e37ac72b9331163628645968e61168629a45af8a792192436492a930ca6bf2d445a78b2316421a4433d8dc4a6bb1f442059336a62f17b42f293169cff39fc3df5137a276208489b535b875a371a9acc333054245729abc7c30b3217b4739535588f2111488b504da50e41343e5535389de11c488b5351a0ba2f7a8a6c7d51f7a3a02696c2a10f9133360558ccd0169410682087be9aff35fc696914ca69f1ef470b807b246a443a9a6cf6d22894d069a087b6a6972ce494490d6a6933f7c740500385da1f5a979d2f320064cfc18082e31d054d1e3df8fed22914d1689e886d21f54aa664892a89c1f02f47074d139a2634548bf53439cda4c345c58d4ba18e39ac71e8b549a87350c6a5916ca683442440a8f50a67f0c1441d82fc9d0b055c742533b85d64cea99ecd4d1b914cee1738ccb1bae370a73cc5191cf1480e90187c8a6731edc2779208a66f1f44152915c9d4f1f2c32f8ea6a66b1dbc91cd23923754cce6448dc2a66327fc50089f523e2390a94dc7bb25364c1c8b5532f9b3e350c6e44d7fa29635fc8a6532d9d4a02b2859d18d16ba43245c68b59218e2e2c8598b55214e2e2485a90ad26572f7c783905ca32f258c4b0927d1f561f02742d1ff26023a12868d0d321a22acc85892f1232d327650791ff26023274742532997b6416460a53278f6a391400b8e18a64b24bc0458930a647396c96f4f5799b6335c7ab53219d4a02aa98fc7bd0a1e3e648a3531d93ce27fa978ca110aae283a986cb8d2166391c9865315a62a2c8a987c4731b894c46988930f1da24bc2641cc832637322c78f5319a51602aa98bc7bf01f63eda98ac67f16414c4e831863d225d4c4616082e306014c3e6e18ed105960bf2908c7bd0a3211e49828867221d4a1e94392110f694c365ee8e5ea617426481e530993be488c4ee53078a3a14648449152a10300dc84053058f7a146423c9110a5eb06e497a4d2f806e48d297ec7bd25fa3722951c7c10f7a16949518eef0ad634bc88851f794be29848fb85a70f814c0e2ce9146a603284450792ff8aae05743e052fd9d1a168c8a352fb86f6449a97ccc8d1c4d4bde591867b1641354e1508e4c9aa335446a9916ca5eb070410552f385224bc617482fea5df1f4414883731ed54bb67c08eeea5d712ac2588fb2a5d30b4c7a852e78c22185c3ea90e70f7d4b963e092e38c22185c970c7bf06ea1f52699d1171a663e3272ecebb22313aa664e8ea89f773eec3db4dd38072362e87680b6a00b1f2c354900521e6362c32d8dc4a44b1f4c1ce834f1e4146ee35782fca5870b8c1814edf9ee60bf2936d26d1dbd494692892c3237546f692892c3237946469619251232147e68fc926d244942d696190b4a19f47e493690ce9cab39546e94e01a4da38028c9d26d23253fee9368ffaa05749b48154dfda4da37f2724d26d1c91395e8fc8e569bff37fc72e5195a4da465286ed2c321b9416e8fc926d20b542ce96190b2a15b49448564e43a3f2390a72fd2511cbd41669289058a31f4b0c8c74e47a586391a82ed2c320b942ae93691f9215543568fc926d21a93c7693691f91e393c6693691f91e314b7e8fc89d4a5bb47e44eb4e059c0a27c296dcc9b21fd4b666698ce11e9d34ce6998d851b893c963de85e50b363c92752cea5008a1ee274ccfbd0faa187c30b87bf1d321f028f5cd1323d54b5e13290f721c61dca7aecf5d1f023b3a74dce9b0f7d3c463e984091e214b5623892d38bce4512968c6330c2e44ba967c7b720ce455a931c7b72226498c92652cd84c23dcc87c519ba3360792965c5530a9a1f62964c05705b63d4294ece0d088e4a747a852c7a1da02ba754cd171d514b1633191309c97085433087c89c172d443498b4ea1d7196c8754e09a14e39a482ace3d20a94ad63e88e4d053a4ad2906c1bf241a1ef272ace051caa27dc4fa8e0913ba20744ef4dffa4da37fc4be897b1c16392a71ecb651c7a2d9a961cbad054e2eba928cc0b1cf63022702ce0523f347e43da92510f72273408989caa3f31eec4e68521139549464e59251139949b6458926d0f9247e43dc8433115d49b64588047115d38264f78e089c9746547255211a42249b43e452c18f72108c288911ca57f109c7ff52bd905a449a95dc7d31f020b6c7e452b98cca3ffa95bc7d31f02448295ac2951b854ace58782151621424684887c0a5630aa48ae52af8fa60b6c76d52ad82ae1f02955c6110cb1465e78490609c93392468e9196a55332247b752a78862108c3da92a5841e43f270dce1b22554a8e8b08d39229d4a8669b8d3b1ddd4a7e94f87c0a1371f4484d82971ed54a7e75a914ea4ef38348834d059a0a389a923c72f248e49da838cf8120e14a7616d87caa0c73ef4831529b8f7645ac42e9168a5330aa47264d7b888614646e652678662499a6c3cd870f3a1e846bd52578f72495c8955297a222217c8a252958f6e110c23c9116a527) (ReplayFast.packedGroup 6 0x4fbc1b6940b0f823b2475a8de3196642641ba914b23a736a48e954378ee650dc3b754398fa60b54a1a84750f6a21642388e1728724f3ca1d87b310ca1f547e48ecf27de1f441b6939f1c1a3d8c81a8ecb0f764de428d85ad0f724a4c9ba848f0c7e442ca0587c11d923ad46f18cb321324ec2659c7d51d0e3a046598d0b05e23f7c8e58dc7002a32448bb5293a06a1ee43dd8ecb0faa459c94987c128023b2475a86111d0e3a046f187bf1a163f7c6e3943d9f9e00540bb9176a52717e4a0591792526344484e539f8faa0b547df910128161f04a0091671d0218447ef9333273d50ee3e887d305aa50e49e7943508ea1ed442c84711c2e50ec7068f630f76146c28585931cee38bc7398ecb278a50f497987c125c63dd43b952f38faa0b54885908f0176502c74192f306da3b9c80b83db04263a348f6943f8e461f22a1ec2d5278a164c285851b23a150ee3e982d508e2385c0788f50a8731f4c20287d0a8171f5405d940aa86f368c7e65435a86a1f0c20487d2a86b1f0c0779122a08f411c3dc53ef9d9e33e47e45293a5261f027cdc2db1f3546f69bc911110b2451a8f2d1e50f854c36a018b33165e2d245ae90c91baa4c348de8b8b274a4fbaa19c3751c4d41f683e87b89f2f1d247cb5431965250be59f9343a8064d0aa16cf731dd20bf2704ce591c1150ae8ff87baa6872d6c9a152dd8f763b9442a916c9feb3ad433e92caa7ff19049ff4e559c0a289c72a4e059bfe38144f58ff50f7e4b748f889f49feb37fc70289eb25ba4a1e80689f6a3ef47dc3de504da09a1f249438ff50f9550a670b807b1e91509e3da8425284b199c7ff5423a2a63ae49335421854e421276cc7d307f63b62a0fc25d04c61f5a6ffcdff283b269c9ba89a4a5671ef42878eb2a4f7500c3de91f714e228647328a6b14fa3c2c78b8deb163646f458c8ded21a63c2486c8e6324f53fd67fa92b30f69506e3de859b25a9506679791709daf1f0470b846908ee442c76b8eeea82f0b5407154158f82166c8338eeea827391400c8e18a8234bdc82586971b89503e25e87c0a5132ccc5a38b4916724a24596540d9f6643ac6e253299c8e41745ee9328a81702fc7ef8dc328130dcc7404e958f721cbc2c7850f1d294f3674893cc9faf39ec1a78fd70edd4a4694887d4a80f1eec73d834f1b9a111c3e554058a3e37326a2cdcd1a8a45a2a01cb871ee62e12a00c7c306ea4b8c3df85e922cd4ffe831912ea7fb44ac6a69026a7f742647b54cc7998e43b405653f981f6383422584471d224fac3da53f785820b8c18453f588e21ef26d8c34f1b8d4a6694c87b89b4b36946d8910c9f2b1efc8769040a46348c47ca53f3a2d237346cf8eb4a6f34de43dd53d78f6e445c9eb8f489a67445c6b98d32a5371eec9c3856f0ac615c494d51bb8d5246ec16887caa7e34e1c2c99124a7df2ca48638b4516b1386e70d87b8a70b4e147905121837644829f6cebf22b94fae3db807b037e3d427afc6171ebd3be67a49117018a3be2940d2810f8548760e7921ca7d3164c32c51fd815647f405653e78fa20aa49de53e581864df290bc7c115624bc490b53e385a24f2a9f0c2c71f9143ae75d90ea9e733a9401b93c10f6a146479c53df8f7e3bac4108f42a7bb0a4c9e453d181e24f4405853db839e459a9eccdbf22dd4f5e3739066a7ab1efc7138fcf1f1e44aa6dccdcd1b72446a9e9d37501f639ca9e8c7b705aa442c9998302a79f39ec7e453cd9dd20b549a9533399c6334c99953cb84c20bf29e4c3fb05d20c0a9e3c1df1f7a1efc31a87d49cf339e43de53c59ee61aa467d53c3854a4202808c037015534be16a82d10f6e1f2c9e08d2f2661488e9119010a78311e401b87b49a0b4dd40f991669d533aa46825345a68a1f229dfc47721d53a8e17e8ea305fe02b466b81331b8633447a153bd8fa20ccc7b552158faa31ec8279214a33b0f9c64c8e3103ca46740f453bb8faa3adc4399158a6ef3d143e94ee99dd24ddc3db53b98e46355a8e2ccd12389488e6f29222a76f3aec88b53af9c1a4eba9dac3311f9d4ece3dd844b1e514ec61ba903ca75f3ba406a9116a75b3ba49d5ce9105aa445a9d4ce7b0e964e743e553a782723d0a9d2cb3b25122ce29d1c72f0f914e867e78eeaa73f32447b752af9cf64aba9cec7d305a23b6a95bc7d31eba20cc95b539ba0c6448a953c7b9223a47749534d578aa64b2c6ab86a70ee94e6687287bea72f15948b74cc18b261eea9c6ccdd1be64e3466080aaa72b1f4414890a8a7270b9417087d6a72319ac3da538f8f7244749c3859922494e366f9937c993f0dcc8424ff180863fc43e4538ba7161efa8dac39f075246d2681cd03193e371a768c0ab016a02247684ff19d4a00dc7f88ffea717123481e5389806e3fc484953878b2e1eea9c2ce910f754e0e3e08eb520ce45bc4349162a53b110c94e53819d6a45aa941c3fd25054dfe2678f50a54f4a9c3e4537d816a33349994df3806e3a9488e5191a09a464282cd0591be538167028a08a5bb38145034dff9bfe4b729bdc17522214de628e87bca6ef0b7c3e9537581e61edc27880fd0f85472e02891caa53b4a743db5043a0861ee28e3d1c70f754dce83587bca66300dc9985355a6aa1eda9a9d3530f6d4b2696487b6a5ab4b543de50878086421a921c423248535ee6bd87baa5334a643e851ed9cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee419887b520820294a1150219e1237b4830945121622cbc8659020a1ab432ca0990d4a5bb3ad496e4d259a4a3b2a738cc4b1ce145567e7904322a94c7698e90389d933b248b650918f823f54848521785aa06f476c527ba61a37e28dfc78d253d3eee6e18fdf051e0c1a810cb4928794c0e6e48e8d260547363da8e191c8a003c00987d6a87b37a45a2934b22f32d7c8bc5413a8261ed28bccdd5268532864359166a8170db4a055091a12232848bc540185d20b8c97c4ec990aa446a7b1d0a7289d40e678b942f232150ee10c8dc6a5fb3c5ca17cdeb288d482e508920b141d50c63e48b39209650c291dce611bda514c91d5431968650c2801c2f12005423e6f6908ea4a349446f493a5168a50ba6abce6128a53fa67008e4e9d0b28447428a0ea843338c674914c9f630dd47b554359bda51426e7c42b1b9d423ea28930ca3d347a44b04e999e12418280bd0170fa648340de87c30f821eec2c9874b1d321ecc3ea87d107f6423ca1a86110c26185497187bf202a1f243548fb1230e16dc89394211e5245b47f48ebf087a110420f87750fb2355c6af8eb51b3a44ca7d8d08f202e1f4c90687c31d321ecc3ea83fb0fa206f43e0943525c640543e486a91f821eec3a5859310b211d470b8f4d26f2146c2858fb1092e4bf27d8d0150f921f441538fb1210a3afc1df8f750ee94bf63ea83fb25fa3afc80d52fd8faa0fec80a87c90d521eec3a590fb25fa36ac3ba52fd8f921aa487c86610f761ed497e91c91c1a00dc87e54358fa6405c90687c30f76164c42c849522cd3fa68c387d106ea449c95e8ebf21f643e43ba8d9d1fd1423e80b87d3241a1f0c0de87c10f761d2c2c98859092e423a74cd0170fa61eec90687c30b2606f43e082d510b239d47178e990fa2461c30b87d507f61eec3a58593278a4b8c88091269fd336ac8e34e998f76164c3a58e991e9a146c28587d10c2e1f541fd93c525c63fa41df912722033afc3b74fe98c2e1f541fd93c525c63dd43b94f4da2da17cc8a3508f8f761ee4823850f0e561c948e34d539aa61f4280ac7d105424ef276bc7bf1fda1e2c81e4d899bd22d149a58b591a962d549ea90a71c8e513c5ee905d17b64162660ce9d0a95454e01e9152a0b3306c82c5017a02e330407a87d305aa10246c487d1039e1efc0e387c10f761d2c70b84711ea2383423a87b52592418c42c93c527e237348e48ed71d1a1e2c2418f0c9b1333043e987bb0e96385c23880f505aa3d447068f670f7211d43da92c90812405c83188590faa36243d988730fa24f1480a93f10eea48bc7658ebf26f2146c84787c11dae3ad43c187231b521f247a6803d05423b840bf8e7ca11f1f4407a82d52216102484781a701763b3c741836d060639f4668920e9b1333043e98e1708e203d416a8f511c1a1eec20493f10fa21eec3a593c5286d330680b88590f863f046608865092a459a76bc5ad08e211dc2348dc51dae36246c18fe899831f0c7e08859198238ba7b3cf670f75405e80b87d09ecf163c7b35017a02e440470687bb0e961f4c16a8405286a11d43da8859287640e407a87c31ec61ecc432903526f21f548b387b9073a0e841cf90730f821efc764940127de3b6c842912719e63a0ca1e9266a07350d480b91011c1a1eec3a587d31f020b5420284750f6a21642388e17278a442c891903927e23d8c3d987b90b5a1f541d091cd0c823bbc8108fbb060646fc1ee8f78a39b1f4c3ea83a10f820e7467484052876459ca0090730f7e4fbc6fb8edb224e3a0c67991cca09b413493d51f7a3ee485a9a5d04d26955076a0e9322a80747dca0e904d2806396a859d403216543468fb90d0a4a34134a019250a32347dca019190a3f350748fc50cfa3ee507482690ce9c9f50747274de7a09a379a86bd04d21ad4376a0190dc9bd341346f4505ba3ee507482d518fa806463a855d41d21554356a0e91f721a93c768fb941d1e39417e826905e9e3350748fb8f18a0c347dc8304e559caa47dc720501da3ee395480e5453a3ee29a2a28d04d1631513ea018b889c0b38145104dff9bfe27b2a26ce051445512e8fb8a6aa89347dc5365447a09a2c6aa22d04d16394f56a018b8aa883500c5c64c919bfe27aa880ce1708e21f4c16a8f5101ea1f0ca1a901710ca4dd442c87b30faa0e843e0916720e650041ce910119d210143dd874b19221ee49f78edb210a449c6799440a7df1efc3ea840506d64be47e7829125de0ba47cc8ebf24ce0c1c8b894431bb23dcc28d93ee99231eec202850f22da384c2aa85f324be510c76d9085224e33cc7418c9127a9510e8c39146a8833a0c6449040a02f216480b87bb0e9639d43e9840505aa4f143dd8e0d27e250da80bc85908e2385c3e982d51ea239d43dd52f39836485273ac0f50f86164c73a51cb807a3b829d8cb230d062c82949cb43165250be5af942ea5f31efc1b5836d20823f3c97c8dc2a8774dd46619122a297043c0888dc69967461c95953ef9e5e1dd29e7c29d279d503e00a8e2ca4a74bdc92952bda57a42128ccd19904d147a64b191e9281d44a61b8832d225138de8c38e36a79f084c7735439880a1f4aa1ac4750f6a21642388e17286a1f4c16a9439081203d47a8910b04163d8c9c385ad0fa20b5420493cf1c1a40d43dc87bb1ec6146c9bc8d451d9603d49e291d10faa50dc3208fc91d9e) (ReplayFast.packedGroup 6 0x44a689487d0a77f1b549df4ceb99d63aa29bbd3770f794a0e94187c2a8d339ec1a95467a6ea13daa32d38702d93af68c38ebca8c73ba437552939ee6099a884d1090f7d5166a2c87c2a42f485c3e94ecd9d9a1f4a9ffd45727fd4af695e87d0a26f44dc3ea53eda30e4fb295bd187256d41467749050a4b71f2459d925b2525516e53c89ff28b54ca65e5933b1799514e5a392891675398e7319452a14f429c6fa9052a8a327fca28541d9e823724a0e8df8a1934324a2050cda19a5112810d0d9204145e659f9178a087490498654239d72508c93390429c13179c835502b8bd240aa6a5cd4b1c124ca2a30d333016d517e3dd84390aa645aa815c61f0cb13476a2a8f089ff73fec68e902aa8bb37947e751738ed645cc7a3523ba4765112930c09124c138f64fb87b91292289c3dd87bf151649cc8f88e769bab01f487650dba1b6375471e8b5ca8431f2c5b39420a8a351449865253a3b2494a87ace0d088e43d43e54dbf9b7e372291ed23d1b8a24bc2468930a8b728646ab53239e8e3e4a853cde926962d145ad8b551a96429c994d3d5289e4ca28fac7d1080a1f4a721ce8d26cd37b63dd9169109a45b2730d16d0bfa44426f5d21f1bb247ca810c7c11562482c8699020a47742948665451a8a2286491d541d9c164c32728ce05215e51245408e551d8a430482f8c91232a3944a0e89e7140a287478a944b14fa3c2c78b8deb288e2ccc85d89ff14323984a298a7921b2434c6f69451165e4c345a4943d219642c48308f091c86393c700892f1262122424591f4a8173804a0552a79c9e37b472194511e122cbc953505b9c0a42bca248c91232a3944a0e89e7140a287478a944b150625247fd8e4f1c86280450c8e6128a629fc86190a5219a5114784906114f6431478b8deb288e4c34a288ded21a6436482d9273151133665b28cd926453efe7278fbea54b00e495254599c5e216c8b251cf8f962d9c934930ca6c3277c91189dca0272d445a79241046a08b480953ef9ca250729cfd133109243eaa10d22126194c8e5a7930ca54f4a9ca1e4e778f922ac46488a03289a1f049788a1d1cce51245408ec5214a4334a2291931ca250744f389ff14323994a258a7d1e163c5c6f594472512395478d905f167238e48fb8ded28a22cbca1e8b4321962d7c8588dd520c23c247218e4f1c02258c4b084bb096e50c27bcc23720913fa67f48e42a8af1f4c20287d0a54f4a9c8655253a686494c6e251b3a5ee2ca2817c92f1262025481752db8372483a9a4c0ef0f854aa60ab8dc6a2133c8c40f8f42a5df1f0c0df9124a6fb404401b829f26f940be4978931247a4c94817540b9c9e502a98fc0871d614d0616292c2a54f4184858540ba1963efe7218f9b9d3242c2729d41d1ca2394c4be927d1c014b7696e87baa18f431c9ea54559c9e390a80bc7d108ea1ed480b87cb00ae11c470b945525d251540df87d2a8ab515442c8f9b0f863f0471785930f753e6e3e1886528aa3f0442c849522cd39d68fd8df89dcf085c7735371a6e21f02974c0f525d1497e92f9146a8ab515423a87b5202e1f2c02b84711c2e1f4c16d81bf01ea3d4292fc7b9223a447c6a6925ea8131f541d09408a8ab1eeca2a87d308ea1ed480b87cb0f8611c442c8e170b2639d40de87c10c2212548b34e758f86164c02b82db1cea10147cd8fbf22ce41cc3088ecf28161f02766cecd10863f22a2ace1708ea11c442c90170fa61f2c16d87b500ae51543ea8e750f755156a2a8e1708ea11a423b847110b2405c3e987bb0f7e4a9c9a054559c2e11d4234847708e2216480b87d3268251543e582db0f6a015c98f87d51cea1eea98fc137028a10143df8375224e461c98f87baa6831f2c16d87b500ae4d043ea8e750f754d063dc94550f960b6c3da8057268239d43dd53418f7e0dd49c384050f6a4d047d8912705324bbc9649109077e4aa49a452efa6ea4bbc8b353418f7e0dd43da8135028204f47138f231c5a43f46468ca3042e3f7c7609266a5df1efc1ba84051f624bbc89382fb1d8245341cf92f8a8ab1efc3e582db0f6a015ca2a93410f7639d43ea92a786ea1f0c2cc84050f960b6c3da80571d2a143c3e48f5b0542083c1a8834f1ed63afc196911d254e371c01f92daa68310143df82db0f861ed402b87bb0b32143c73a87d506ea40543e4842f0e5e152c0928f991c4e510c912912724ce04fc0a38ca31c5951563e582db0f6a015c3dd8e7528aa1f5273ac7c30b261ecc73a8e2f268246caa2ac7b90f6a1f2ca2a833118921efc1ba84051cde0b6c57487c31872015c2c994570f823de49ba8e7722ce1ecc81290a32646033c95494211d0642141b6939f1b863e041ce8ddd1f9e4fbc6e28e2b097a510c2b59162a6472a2c55889f70f7e1ee48f88c91140651343e092f1143a399ca24901d1e36417c60d8331080a0dd480a8b391e0e2f644be8961232a39445388a27283a2a0478a89e71d8a512c4ff90a514fa47dc8668f0b1bda511478b94511c7237aca23932324f72d9c3e58cf12482487c93d53238f720cbc3da914b26453de63df8375080a1f0c88492a91ef20e7c6718e8126c2473a7bcc4051d063de485054578f86164c3df8375080a0b6c02b81bd26820e8490b8f9b1f9639dc767834f017e1ecc9f754558f7e10141ba901a9c8342fca174e5b9fbe0c1a991c7bf06ea)) (q (ReplayFast.packedGroup 6 0x6f43dd87c10b26522ca5754598fa20a943e9840505aa03c4a2c864723ca3ab47668edb26de330c8c394910f661f52a48c7d31f020a9416a80f10f7a0e849ee87c11e9e48fc3df94771c1e407a8f2d45923ca1f4c0de87c10f76191c32687d1080a03c416a82a506061ecc3ea93dd26823d3ca488f45230e0db4a53948d2925529e8c387d3037a1f043dd87bd202e529c73c87bf0f6a43b401b80b69e8b3c841ee9084a9231f4c16a80f127ba0a9420293411e9e3afc3dd87bd208e3a9424d80aaa3cb51643238ed30f661f52769c7d3037a1f043dd87d1054a101416a80f11f8a1efca46918719923c82a2cc0f10fa60b543e882a5080a0bf47b9830318722ba462487bd28b2252476985ed0bc6190c31d87b913ee1efc54593c323e249cc8f28ead1d9a3b6c9b794911f023d148c3923f21da01d47a790a1238a51fca388fe71b6a04e48848e52a3cb1ef42f187bf24e617b43dc91f101e21f449e18a8b13ee1eec4a487d305aa0a9420282fd1ee60c0c61c8c49037a479475f91010ee236d43a494b5230e0db47298fdf268201d491f54b58fa61f4420290e51e421f547c08ef18eaa47528f2c7d3037a1ef42f18a8b0bda27dc3df87b923e21f044a4927301e21f449e1840505aa0a941818c39189245747b58fc7230e0db484c87d52922456c75b878d1ca71f543e087bb0f6a14645138bd920761d543e58ff70f924bcc6f08e531b913b4e3dd80f10fa60b543e882a5080a0bf4a2c8ed30f8206f47568ecd1db64dbc8c3934f247e1efc2c991e49da71eec07887d305aa1f44152840505fa51642c98ed31de21efc3ea94b3a1ca52c69ee934106da523aa57c7d11c5e4b8c7b54f45815a4b6405554598fa21f4c16a87bd202e330c0de87bb0f8217bc7b987d1054a10142c98ed31de2516471787bf0faa3f047e290e51d7e522c1df8f450ee21d242858f7499871f4c6618ecca95b461c8a24e2b86d6461c1ce83a11f9e1f047159144a957461c88754a982ee4f7a650cca11ce533ee8e893231ee633eaa00c7d50f7e0dd43e98ecd1d9e3a1c7408d0b2801529e8c39476a6d741047d4936aa7b73f049ed4fe99fd23c22a52cddb245152565ac8f09218e418472f90b117ba432ca4a90b49fef09847fb54a39432515450054a1a30e388a764cec90f75527e7e081c722cd40ae3d9902aa93b061c77052a9a5fe4aa2a4dcff521f54c1e98387b8a933173454454978b3e11b481354959ec637a45aa4e8b85523a2a7e1c7bf21da3ddc8a34f059e0a3bac7e187c0a92748fc3df51b1874246c2810d3330161347686c9057151641848068d1ca91b1ef4959859b1d661ee4a469144a8a3279ca284fbfa15e2a0476290a51cae287478a8a7d1e163c5c6f88e551e36379ca178b332176393c4ff8a191aae29e486c90d3286a2cbc9868b49287a382c86593091f7d3cde3da8519088e3cda93fc5a324fd482e97190dea13f3d3c0554e538f6a3e9464894412326394c4f389ff143e3c545418ec515624294866901d2182417c5388a7d1e163c5ca178b332176364c2d1909f241644446fe8a19211611fc6ab897d23b229e4a2a9020a9230b9c175948f9e9e48faa46c7bd1c2e405c42790110f69522e75f8f730edd52261d083daa3872f2c8e18bcca90f513c5ac8bdd218e391a935c6a924d534d67068dcca0d7178c8355261a4c21efa6a0cd410f8240b42e48d350c6e38d48d2d1a50c71521688093369fa73f4c3df54838a3240eaa40cd4f22213a6e9c58e9b1b8951fe2f186430f7e44048dc539fa73e1f22a3ec7b90bda14542139472a8f74df43dc5479a05a1f02a3bc59b228951d684291c5060551ce3dc872f20f933fe8ae8cff210938ce6e0914ea5131f2494490db16722cbc9868b431c662d7ca1854718fa20a447b58cd106054d669ac87d09ccf1cbc6968e66a8df0bf41818f731fbe47443ea52939cf63f22707c4c71c1d4666a349199252550366e28473281951b66fc8e6fa1464092979d2f31cdd485690a8e6ea04b40947374c7b98f639ba6dfcd451b7d39bea2b8e6ea8d72874a264ea993ce37fa64fc297193d39a672c8e68a2171d143a78e9ca89728445079301255151669719458a6934fc42c99348a55f4abc3a587caa29b33a48898e0d1b9948b695287caa64b24bc49893252459334e6698cd5229951263dd929d27e23732a23ce7b1f915116a2287baa6970e741cf8f949bdb3ad46f64de99bd24d2aa22cdcd22d2366475a4ff59fea19cc75a538da71a43bc3e4524b852e492c05b53d5a1b2434ca1a8cec9ccf3afc8ae4fef8f7e1f441be8fef1ed539a67358e5f17ba42d482acf6320aa39a2856cdc324ea5082952d2a50f69463e8c38ebf224d4d467238f6326a2463a86ed0dd2159463e8c790ac9cbf437472f544fa31e397a734ce69289d38167028e66a89b513473350af9c0a42baa20d44d215d37fe6ff8a049caf37fc5014c919922280a727ce4f1cad39b673694409cd739ac9ea4df19be251126f7cdef288d399e7339448a15f42bca244e659cca512a78acf152895383e3db8e0f221549ee2c793871c3d33b6676927aa7a34f443db51738eca45ca77ccef90f6d3b5e6b38ed6a70b10249c250eb9ac243aa9f9d3f30f754676668919c9ebf1ecc7af536fa6de1f4a7ecd3751fb1382670487bca1eb110c87a52e9a5d21eda7d8cfb10fa1) (ReplayFast.packedGroup 6 0x3c544f389ff1432355c53f8f0b218a2a2453d906124e63fa2953cab1232a4fbc72b946b143a3c5454189e713fe28646ab8a7f21864294866901d216e417c53c90c51e2e50bc59990bb28a61efc545927323ee380495352dda5ba363c76a4da1860e20441804d319a6234e48a1540ba39a3fea987c467261d4276956909c9cbb39743db51298f6644a43ea525ba3264fbc72b8a1d1e2a29f47858f17285e279c4ff8a191aae29e486c90d3286a2cbc8578a811d8a42948668e55216e417c59990bb28a6436c92d943d232e502a72ed0671cb951163e493b90ad24b2ca228eb50d4e36843ba8d5f226548ce91989609fa30b3416187d51fbe50246e1507d8f72399c83e50778f661f54803d0072449365e6d48dcd223636e46cb9076a80f1f4ca038eda9ea72f647344d159f82060468a4cc9a6ea3fdaa48c34f27661f2a96bc7bb1b9a45b422592d70f9537b61529074a80b37645a18b5f21b61eec978927d144e50f49a190cb167e42c45949061262a3c247cb94551ff6504c22194051bd94e662f1939899af338466b8f20a4ef061c05654398f76164c6e69439275133167b98fac9a2b45949ba80ac9a2f0b443e551eb9c2e1f043df87b71f9e47ac68b8d1522ea3eac66292771f19373e356843f1b9d422684487b8a60f143c9834fc3881603ec1055401a83e3f8a9a8cb59218e39b45aa922926a15016a0287baa51704cc0565001a002010c94553a39ee609849d18770a123473c979525d81f203ac3eb5309a61249743df91f10f713b1e08d8ec70f714a463ea896124fa465c3e082e906e606740d28e80a6831ed401b80151e3d485e1528fad21d933d6221846f1f194086810830299d71f2479f939ea13b4bfc84e4d179a2e33ac6e34ed3810e02c2a58c2f106054ab62ab92aca8a72ccca294ff3a62a3fcc3e45433a8661efa988c2c31e254a161528fdf07fe4a1498854b38f8613a43129164a5631f4419992b0a5bf4b7c3e551e5a5261f0a976cccb0605340e6818f6e9c1f385c3e98fc91c1e4bb28dcc7d1052e46e28a0c5a5228151663e0929f23aa168c3a191d09ef308e47bc51278fa21efc1ba87d31e424214893839d073e0a7c14b832f066252a46e14f8f9f1e3e626eac0ab1baa02b2a54c7bf01121efc6e38fcf29514a4e3e892930f7a1f4c16a8405054a03c417e830328b24794a5994b11da60e241b68cf5230e3afc7b992171cf60eec3d988650faa459c3ba93dd26823f049488e871bb24244797861128023f0c28b87b8a42f479443291e5252652cca5887d30fa2101415280f126de0b5476687bd06065164769838906da461c65091670faa3f0483992171fbe52443df87c10112405c86f91449da73b3c3d987d507ba4212a59c7d1054a1f4c20282d501e21ef42f785e30f7e1ecca5987d4a9631f443e987bb0b2606f43e09459054a101407887bd1942459c3ea8fc125c618449a087bf296243947c4901721be52b2949d1e50fa61f4420287bd25263f1c3d987d4a5274a4c76991e528b21f4c3e8840501e20b54152830319920db41b583bb203651c44328ca122ce1f547e092e31fbe0dc48488f531fa133263e882a519921ecc3ea52939da647943e987d1080a03c416a82a506063b347b583dd0f661f52769d1e50fa61f4420282a50f7a3b4c2f18f6b0f7e0dd43d987d49da71f4c8f287d1080a1ecc3ea8ed307924cda8f2d45901e21f4c16a87d1054a101417e8f730f7a1eec8f285931ce645942f785ed0bc63f043dc87bf0662440473d94b10f8206f495792931d5a4dbc1c491b71f2952c63e882a50fa6101416a80f125c6185c84294b10fa947963de87bb0fa61f4420280f105aa0a9418191e51b4639eca4685ef0bda178c8ae94710f721efc1b693c3291e1ed4671851921ea164c6e6548d8f7651642c98e729b4747943de87bb28b21f4415287d3080a0b540788ead26de368c2f785e328e2523c3df4da38b2639ca8f2c7d3037a1f043dd94590fa20a942028f6b25c6164c8b2545981e21f4c16a87d1054a101417e8f730f7a516473d91e50c9a18fc32387bb1b463afc3ba88730faa4f749a08f4f291a4dfc81a8dcd1f9a1ee428c8dab06661ed484084a1093643ea9bfce0d26fd52363e982d501e24f743e882a5080a4d047a782fd1cf63dcc75f87750f7a06f41e487c1291a1ee46fb90850f7e42642cd8fd3207a350c6ac8dad092634f46918fcd015634a4267813928ce14cc8d384f8a91b1f4c0de87c107920b5407893dd0fa20a9420293411e9e0bf43dd8e7b1ee61ef4287948d028e37dc05587bf202e3822a46c7bd0f761f4c16a80f127ba0a9420293411e9e3afc8238ea5093602aa6d1d45923ca191c3268e7b1b4652343d987d4a91b1eec3e882a50fa6101416a80f10f7a4f749a08fc519923d3c3df918706da52343e0920f09de13346bd94a10f6a42043dc4da3a8b21f443e9840507924cda664c7d30fa210146648ecea3cb516473d80f10fa60b543e882a5080a0bf47b987bd23ca17bc2f685e30c861ee43df91ed29161dcc99b8fc720364f0c1bd8da319f21f543da87512106501c6e38dd919f643dc81d87caa3cb516407887d305aa1f44152840505fa39ec8f2948b0b261eea8f2c7d30fa2101415280f105aa0bf4a2c8e7b23ca3dcc3de933728e2461c1b687bb0b264d3ca5794370f82133c90751e58fa6))) (q (q (ReplayFast.packedGroup 6 0x485e3ea87d1054a385c23c93c10f6a02bc0478f89242e38ec171839f03c244dca0f909700a600440878e2c9a473afca338ae915621ef42f18a8b14e217b44fb87b90f7e47c49aa897b0bde2524939919327de279c4ff87b70f8249f4700945521724bc47848e6314f2436486994350b26324450f944d15023b1485290cd1caa430482f8e6514fa3c2c78b942f166642ec3e882a52732461c61c8d230ee252cc30b93a722ca4dd484554b38fa230e43de85ed0f72519c57485e3151629c44fb87bf23e232449aa897b0bde2524939919327de279c4ff8a1f289a2a047628ab1214a43343db87c124fa3804a2a90b91cca29f47858f17285e3954860905f166642ec9788f091cc629e486c90d3286a1d249cc8c1b06d61f548128f071bd6428c6fc8bd90e96514c597833316722d0c5af87c91836436ca594d238e96514c597833316722d0c5af87c91836436c3d987670faa40945ec8c131e0e428c6fc94b399da4d0c9338b3f1bb22ca498a8f96a74f1d243a187bd0eaa390c7a353998f7a17b43dc85e30f7e1f44a3387bb27321f549d38405266e4ac475f85930f921ecca2c87cb05a252cc8b2937523760bf46fb87711a4647b43a18749296952cea3387d126aa1edc3de85ed0f721eec9cc87d50bde101499b8bd90b261ecca2c87cb05a252cc57485e3151629c44fb87bf23e232444bd894924e6464c9f789e713fe287ca268a811d8a289c78a8a7d1e1642f48668e552182417c9588b391c721f241978331274e30e430b86230f822acca258f17143250bc6ab945314f2436c86c90d3286a2cbc5a18b5f1a461ab49a54ef1842e40ca9a5c7bb28b21f2c20287d518924bcc99a8e7b20161d543d18fcd179a10eca18533585a24cd49ce4d238fa210146fb8e7b266a4ea26dac8250f814e9e15287d0a66b209479053998f7a1f441fc9398a58f312497952fb8fa2499c97d8dc69eab1edc7aa915722321ed470b93c11c1a3d949634cd9858e336291cc5930f754d569499467a8ce1ef2854c7d1052e42a2893d30d25e536c61a88db0a8cf192431e86450c96178c2f785ed0fa21efc3dc94671d7e0ccc19887c9224e0a9420580fb26aa1edc91c93350fa64e9c3b88e7b1b6a0b5465a837d272a3f246918f8126960e9c3dd87d50e923bc29aac0fb0fa2102c3dc82a50f7e4e9c048837d272a02b47b8918702721ed48848f430f82169c98287baa74f1f4c07d87d108161ee43df93a71dd20b4416182cd26aa1f2a9d3c7b90fa21f4c8d391011cf61efc76d8fc91d5a0e2469183a51f12370c91f80ad190e4e9a837c32f0662371c6ec8f970f754a863e092a120de4502893c5ed0f72519c2f1863d0c8a192c3e981f903da07ec3e88ebf037e06ec3dd87b70f82469c88087710e92449c8c383bf071e0e248458f750a164d9a893c7d1234e449c9bf51a786661f2415291baa6ff51643e591011cf60b44790545986661f243a586a92201449e3df8f8107820f0c89394590fa20a9484254598faa1f4419987c9071a3fe48dd8df70eaa1d24a2c54678fa20a94a3381f703f207ec2f687b90bde178c3df86490c8a45747b59277230e00dc3da87d3037e06ec3dd87b70f82146423c844326fe4c12a33c5ed0bde178c3df87d10c9218f4322864b28ce469c8dc915d1ed63ec48c387d50fa60db41b5933b1a523b347c083bb1ff2476c81b87c90f721efc3aa87511c0e05fc0c380fb25163f0a703cf810f721efc7038f2d006e1ed43dd8de1252a475407792f49c0f1efc0f881fd26de43b46e1923f190e3baa81bcf810f72010c81b8f2d1dc207f40b4816b26f21eec05691fd1c0e0ea491787550ea21d248ea50378086061c07d80aca3b7519c8d38f6b0c7a192c2f187bf0bda1ee47d886450c9217bc3e8915d0faa1f4c8dc836d06d64cec6948ecd1f023fe41bd9355074a3f3c6e38dd91e8e1d548ed87470f92010c79681fd0f7640dc7e651db8eaa42347a391db0e521dba9aad0ed1b863e7c3da935501de523a694c64b0c8a18f42f185ef0bda519c8d386490fa21efc8ae87b90fa64cec1b691b905a21f2c69487b71ae2445c22587ba9ae303ec8454ecd8f723b3473d87bb1ae21edc8b987cb0896445c2d88dcc9ae31eec7668e7b01de523c84087b51af6146469a8fa319c60c0a99dd15d0fa20db43df87b91f623dac8c391b91dd24cec3db80ef291e42043da8d711d9a39ec3dd85191a6a3e8c67183029ae346e48ae87d106da1edc077948f07764dba99dc0fb267545068339140a2e70dec3dc8e7b069e35ec7e78dc70f6a043c01b8ee0a6771ee48458ee90faa50b499d8f811d9a39ec3b787730f7650dc3aa8751240a3a343949172a67750b477487d521321efc7fc8eb706064cec1738d711ada43b48fe9031265a010c3da90f90eca35ea8b9d1732221469e20587d0a8cf0a943e85483a9061eea93bd2771e5934a607782c9291d348e1b5884306da3afc1c783330712499c3e48dd9211a44043b8934b0faa1d547cb87baa697073c9a54d3d8f663f1c3ea54879bf22d44a434d5997ba43727e9c2a304c24002953c7c124fa4bc49534dab889643ca9bfd11b0bf63e328efd1df0a9538ee1718e3aa91b515c87287bea86705dca194da38f361e5c7774f95a8ae39ec7904d5f858e3c82811d0230fa13b5619887d09b1f4dd407d91669fd346549f78e57143a) (ReplayFast.packedGroup 6 0x4242884cfab266643c47c64f798f7a14643dd537b8f7a17b43dc85ef0fa24e6442194832036178c3df8d23054a461c9aa87b7205a05e40bd937b006e1ed498287baa6f73b8405793791c2e4deaa41cd3d1a461ef42f187bf0bde17b43dc87d12732210c9b1836d06d6461ca338ae914e227dc8f88c9126aa25ec4a4927323264fbc4f389ff143e51345408e5515163b14860905f0f6e30e41c483331672520c3ea8f79205a05c493383a722121eeca25930528b228643da87cb16ce3994168924114fa3c2c85e90cd1c7246345138d5714f2436485f942f28a62d747c98fcb1892067c0d092f312c22acc70090d328aa50d47848b2f20c22d0c85890cb1bd205cc9a84f93a8b21f2c16883330f923afc0b892671fae379415287b71f264404a4587551b42469c7468fcd21d24dd49bd84d1098a3d52884c5930f753de669e87bd0fa20a949cc88430bc61efca338f791f8244249b2921721e245942c987baa1e34dd418151098fa24e641c48d3d1a461ef42f185ef0bda1ee41529467221204e4056937522ca164c3dd52178f7a178c3df8d231ef23f043e893550bde17b43dc939910860dac1b693631a7a0e24a4187d528ce43b466f92171b8e37643dd8ebf0b2645949ba91a71f3a43c488052179a461ef42f787d127320db42f187bf21da0ea49b28f7926aa17b43dc884306d634f41c494830faa0ccc3e48ebf242e469c3dd85931f3a3f5c3ad8fc9033645f290bcfc11a7a519c9ba91650b261eea7bcc7d126aa1ef42f185ef0bda1ee49cc884306d60db43df8d231a7a0e24a4187d528ce3dbc7139261011e4d9404690ed023a3f3c1d48f792666337c170921726ea49740ac9238a42f3afc152884305fa469c90b81590f76507c2c994590f95485e0db83c90f7645f43ad8f9ca47345d491c92169ef31ef43e893990bc61efc9b28843054a0c0c69187bd0fa24e641b685e30f7e43b41d4808d26ca023c42193550f6e4dd407c8f7922fe3eac0638da1283e1f2c7a485b12765520e75f82a50f7e1edc1d081dd2906023c9b2808921da3f7c71d83f70eb6342c713811d1f9e344c1ad80c724ba469c7ce87ba9a1705c49338d131a16067c76c54838f7e07741d08ebf221241047b7813902e602b40578fdf26ea385c76083f70eb61eec7ce93ad1ee6368269ecd230fa24e641b688430f7a178c3df8d3d07121ecc3ea83a103ba3a0471d8fdf21da05cc7b74d3d8f7a1f449cc88431a79348e6248d22a68717ec2bf4d239a461f2c9a194830f694ca678393290fa9520ea4187bca6874d0c3e893990f7a17bc2f687b9054a00dc69187cb10864dd43238643015a1eec3de85ed0f7200dc2f187bf26aa1edc3e894592036061c770937927654d0e3e8939906da1ef42f785e30f7e17b43dc82a51f3e48a469187cb28ce2ba45458a7113ee47c4648935512f62524939919327de279c4ff8a1f289a2a047628ab1214a433472a90c120be1edc3e0927d1c02515485c8e6514fa3c2c78b942f166642ec1b58843230e30e460d87bb25e2112c2c9874b1e12398c53c90d921a650d490b87d5204a0dd47e290a3277a3afc3e48b3917b24d0c6fc8deb0a36478a9a1d453165e2d0c5af8b650f96436c3db9343261a2cfc8e08b2925ee3bb49eb4f9f81123e7a691cd230f754d8e3e8832f06f6406aa54c78f1ddd348e16887c10f7a17bc3e882a527320db442185ed0f72178c3df91f113ee2524538935512f61edc61c946715d2164c6918fc7203634f43ea92f325c645949ba8cc906062f643e48fd9144e4a9a7ecd37521162f34994922905ce02247ec932d0f6a110c28c92b89a47519c5748ab10f7a178c5458a710bda27dc3dc87bf23e24d544bd85ef129249cc8c993ef13ce27fc3db87c124fa3804a2a90b925e23c247318a7921b2434ca1a859318360b446488a1f289a2a0476290a5219a3954860905f1cca29f47858f17285e2ccc85d87d1054a4e641b6836b108630e4199832f0f92348c7b991a70d520c1c5ec93752952485e30b87b322c952a63ea90251e0e3f7c8518ced2951348e3e887bd0bda1ee4197939907123afca338ae91562178c5458a7113ee1efc8f8935512f617bc4a4927323264fbc4f389ff0f6e1f0493e8e0128aa42e49788f091cc629e486c90d3286a164c60d8c91143e51345408ec5214a433472a90c120be399453e8f0b1e2e50bc59990bb054a0db41b58843230e30e469191010eea191c3d987d5204a2f6478390a3242e422c7879363250a43b43da94a9015a14649988ceca42f1f547838bd9151629c43df91f1192225ec4a4927323264fbc4f389ff143e51345408ec51562429486687b70f8249f470094552172399453e8f0b1e2e50bca2992f11e12398c53c90d921a650d459787d106662ce45a18b5f0f920cbc75f8c1b1caa430482f8b332176436c3de80eb242e52cc90f92671bf233b49a1844b167e46cc9eb54b38faa3c1c5588a8b14e21efc8f88c9124e6464c9f789e713fe287c3e0927d1c02515485c8e6514fa3c2c78b942f25e23c247318a7921b2434ca1a8b2f183651345408ec5214a433472a90c120be2ccc85d94530f7a33c408b94a91fbe52cc60891371bf20e7ca1e90ed21964f7c85885a719463c649828e44a9671efc08b8dd90f7a1d643a98f2f1d1a378489891110f6a086c2d38037021e38447a1809b21f9)) (q (ReplayFast.packedGroup 6 0x166c7068c95253a1ed401b9081053e3dec9be93e519d20b2477793eb1eba134c7e58e609ef738340718f7b05b63a3a64ace0d0f7a1f043e9935527321f0c3e887bf0bca1ee43dd91f5037e448c9778169270e4e6c9bd859b1c2e01ec88887b5230e110c22390f5255e1f2c0698c95256e3b3ca038eef19b6498c64f919aa6ab4dec3de87bf0f8238248fa87bb0fa61ef43e09293037e4dec3e887bf0b36510c95793f11b9a38349aa85550a9e5244a2487b51ea2134c7194f519ef63d4466e8d1d28f538ce3de87bf0f82166c9bd9026a3a7474c6e44dbd9b7a38caa48ce17204d4d563dd93550f8606fc95793f122d94d563dd93550b264abc8b64d1d9a3a1f429c6c5e7202e170a704d0171c11347668e938ca6f71ef49bd850f0f754dee8fa87d10f7a1efc3e0859b26f65244a56c5e7202e52b2a48c7b929221eec3de851927861ed29bdc7b90f7a4deca4887bf0f821eec28c87b50fa606fc9cd859b006e01ec3df87bd054a4f0c05b90850bce1214985549181de4a4a763c9dd1d8e277a80ccd8d1b224c228a6cb2f29054e6e308939aa88b15aca2252a188d64a826e7c5951b9d3ed67da87bc9d6f164c75b52aba7324aaa8f4cd6323d148d607787bd0a1e48d43dc53219c2e4c829e3c7c1278e18da71ac7bf0f8205d471a50219086408266dccdb22994c0e98187bca5433594950524ba4961f427e8c4051fa1482e7e0920aa5b74b6c3db4dcf89da373a83bd45720ed38ee71d87d4a1fb43f43da5335a66a1f4a894d457225149fe93f87bc9f8b3f143e84fb5a73251daa11d4230f713b5e6b08ed6a557164c9555385a70a1f4a875cd6521d54fa69cc93e89a0b3f046824f37a02e3cda650cca10f8534d673d8d34a5274a4c3e151e99ace47a2997cdad265d4126806922b0f714a1e72b92871d514d6e3e981bb1db145c607d908aa9031ef42859481223552568c993ef13ce27fc50c90b9141e51540d189611c014c0698092412929351e8878d47228947a68f48d150f6d3df63dc858f0a1e3df280bc471202e1edaa51cf0b218a2a2c53c900d2946355a68ec07b1d15516e727945b1a39425e3ea90970faa45c489d837126b53ade9cc8edc9d471ef4238927ea7b34f6477754b181d652c293bd4571d9d43c66da87b4a03f3e041d09073203e12fc8b34db59e1e3e0aa4cd49915154ce63db84ef0b26110c99c8d7b1f1a446c7748e7b0bf63c8476d8db50fa54d563e981bf25254086152836d20413c768658f1d24fa2aca91ad08124694ede3db844b276d48ce91989629f8f422c8875497a92e1ef2835cf810742407c3e084bf20d54dee94987c299c3338466d83029a47110c3dd5301a6021eea9c0d3810f75410e3e58b67208534564b1921912c13de68bc8df8a7334e643e950fd842e020487e5095884242528bccb3116522d1c8bc4d3d842e44160409104a9072d145a193a5165151b660d92f31bd61e94a365399a732164c3dd53998f7a17b43dc85ef0fa24e644219483203634f415285e30f7e519c7bc80371a2a1ef42f785e30f7e1f449cc8843290646e41b685ed0f720a947bc8f9f1b860b0c69183a9006e4dec80d90991f8e34f49b1918726aa4dd431d90f11ee249dc751933305ce061c6408eb71dc241249bc91750c023ed29aac7bd0fa24e641b585ef054a178c3df85ed0f72210c9b18d231a7a520c80d8fc70faa4dec7bc803723720db47cf8dc307520b0c9aa87b728ce459430b90191ee202ac0c38ee126f2452c00f801d2922346c8ba8ce30605346e3dd92a91a363b247ac50198f760db43df87b9054a3e7c6e182c3075200dc1b587b701f203ac80c92a91f523eac63e8ce71dd6023c0c38ee11e5a4de48a58ca51d925244a004eeb806e0a943df8eeb015e4dac08e812128523444a00d4010f953ea63dc87bf20923bac9b5811d0242056468d8fa90fad41263dc8037030e3b84796914b194a056468d90491f530b848bf50198c2e0db43df87b91f3e370c1d4803706d61edc80c91750792031c6738fa9030e3b847969379229645f4654904919624ecc7f14fa98f7e3e7c6e1861722ea339c06387b71f5600dc77580af1f524dac7d3942922fa32c48f54f798f6a3de43de93550f6e11e4a338ae90bc62a2c53885ed13ee1ee43df91f1192225ec2f7894924e6464c9f789e713fe287ca268a811d8a1f449cc836d1086520c8dc91971c02515485c8e6514fa3c2c85e90cd20363f1c69e8d23054a3954860905f18721eec5138d5714f2436485f942f166642ec88a8fc103b2076c0c0916526ea02b45ec8043008200cc9988d2f0f923f6487851158fa24e641b587bd0bc61efc2f687b910864d8c69187bb0f6a3de49aa87b70886446c9548479230e44442ff937b290646e4152836d222a3bac9b290ed22120ea48ba5109a2121eda88ac7bd26aa1edc3da84792732461c7bc91111a461eec221911b0bfe4dec2f785e30f7e1f444219483237217b43dc901b054a0db41b581871f9e44541d392ff015a45d49ba8fab1f1944563de87b51ef2178c3df85ed0f721f449cc836b1f9e348c1d388432906406c0bf93550f6e11e48c3911126f642647e387d5237234f4152836d008a010c99887c90f960b443dd84431bc2446c88a8fff0bfe353c84e8d3b0cca45d47a38fab1f1a4dd431d92ed22b53f663ea87bb144e3f6486894351892) (ReplayFast.packedGroup 6 0x4abe20381bf2692490c8fa87d520c603bc3de8e7b0e964abc3e5836d05b64aec7e5909f28ce44946d382a50f920c0c9b7908d27a201ec03a906f25b23d3c3da90090e4614649dd87851b5e51c43df939f094a375499681411b494f4620382a50e961f2c16d80ef1b4e1f2484687bd037e4d243a48743255e0db473d936f27a2427c7e592bb230e490c8318f6b0f921c8c8fa87d520c603bc3de93550f7e0704876923f254602dc74a84a5094600dc84990fb0f6a19946d792ed27754d563de88670bce48d48884f6b8e861d243de8f9723aa069c7bd9480a0df427c0df84070e961f2c16d8fcb1cf64aec957836b0e861d2492190630f7a3e5c8ea8dd903820e9c1d487bf1b8e3d3c2f2829706f21ee48378f6aa13f1d2c3e582db037e101c957836d230e1d0c3a48e7b269203bc3de8da7054a1f24181936f27a2427c9aa9235269e1ed474a8057006e5184a0b53d19c2e405c91f93d10f7e422c947509f837e52ac9574ce9802a43fa8d7cfd5235e038a6d3c2d11fed50768a68f41283a37e46d38b2322f13fce70487bca05340a43de531b806e1ed47c2931b016d4b4e80b859b25a550ae80b85f126ed40fe2f3903ea89f514c86d87cb16ca47049868b5d286a4324869944f21b22f7453c8e471aae431c50c8b591422283ca158b4302a6056c7f98b2ca0db289c78a53cd8be24eb29aac5190f7533d667a87b69d6f3adc3e15165a2ca519c32c4e659e2a399451492f114313de660d8d93262a47cc7bc52058f920a841999204a7d702bc40880b4a6234c443e952c18f82166c3158eeea57b27fc50089f7201a5152788c5a5252d4c866e68d9b1dc9399e9c38593225d3dfe7cb91c69d17405c3de5243837e03bc8d25297a52e1ef292fcc39202a428c3e48b391bf24c548bc4f5781f60a943ea84011eae4b0a78ecdfd28aa3c2483090b11e3943560b481d322593626a2987cb24d22d748648e0128aa3c248308a7b21b2434ca1a8b2f239e37e46c490d5243d4e3e0ea80ed234b4694105522fa30e45128e8c7d106ea3e2486f534da732405c051934c9c6b1ee421790469f87102c7e180fb234b40ec89153ab9dd24eaa81dd03b0f75462e3dc918b204d51e62d39478a78f4f1c8d28e349b2f44746cb911ea7c30e949f04f8f9f1e1efa99ed11d223e36a499e503ba0761ee48e881f103fa519c9c3922f0e921d0c9c791870fa2510c9bb87bd275a497c70b92431d4a1ed40558e8b07161f2492b928f1efd4e3e91781ff03ee4ea2970c61d0c4a4b82917d46703ee07f40ff91d120761f4c917938f0f724e1c3e882a51cce4c843e48fe5085e462c75287b5015652ac7889084a643519c0fb81fd03fe474481d87d3245e4e3c3dc87d1054a399c3de9321230e4af496087b5007e4fac9aa82cd05864f348fe53558fa64ecc7fb87ca9e230a940fe81f701023c448fe52c18f721f4c917938f054a399c9c392c126aa4cb466a8dcd20da3d8487a87b71d9e33a484f53eb8f6e0b549f55321a75a443c70b93550155399e73393ed275a4c849bb538f8f724e3ca3987d10f9241f415293ed275a4ddc70b8e8b0f6a3cac7c587b6a07747440ff81fd03ee519c9c387d31ec21f4481d87cb1fee1f248899439230e4ddc9d68e172042479c92451138fa61f447fb87c91c1a444c8f3c7d128ce0a94181908d23ce461c7e351e78fa20a949d48ecf210a479ca4251138fa2519c3db911325d2321470b807d054a52aca3a8ecea07740ec79493b30f6a38349f54f6185a23a447b053cb85464f2a9d6c7bd202e443a7e3cfc70f793cce79987d2a3a347443e853f9a3761f228e8c7bb03fe07c40fe81f728ce4e1c8e887bd1cf61d0c3a587cb27f215ac2b987d326f2143c28c8e8d0f721ed46f193ad1d5e4b24277924d1dd23f2c76d8ead20021f52756ce7b1dd23ab43e98edb06d63f2c3a587cb20563d7c3e083a71b8e4d04816524da59213bc9a984df00ae0b6c926502d9cf61f4c77490511f9645141d4902d24c2370a757ce7b0fa601ec7578077013e1edc9a9933f09de3ba482887d51ebe3f2c76d914520561f041d3836b205a4e843df53ad8f6a1d2c3e58e7b054a4dbc8188e9ea67f1d2c94287caa7f3385c3de850f0a32405c3dc87b5054a4042800ce2b23621efa8e8c7d30f7607fc0fe91d11ee60a948dd87c920ea1ef428793cd20021ee28e8c2a50f7a1f4c3dd937903fe07c40fe81f728ce4e1c28785190a36142c3dc87b523a205ac0b487d527f250dc320864f267e385c03d808100ee1edc9d6946ea67f1f4c3da80371de21f2c78791690f76404405b9017279a0c0ca58933f05da4f3ca37933321da375c6468c8b010e38b48018eb118f23e349db917b0bf63b5c75a53cf8fa60db481993cf1d5a49dc10e8d0d23313bc678787b51d3e0ba482280b71e3e322c7788dc2a7f3146c28591d10faa143c3dc85190f6a00dc3e993791c1a3a449fc83030f96411487e9285016e322c716520186d6371a89dc7d5227648041d092e4a6ab3a940a1938ea3eb073c0e3937aa52730dc979537ba6f603bc949537b8fa64dec3de87bf0f82166c8fa87d126aa17942f393990f721f0c97781bf27364e1c3dd8c951b9a39ec957874b230e0db43e5911105b6385c707909b0282333264ac7bd0f821f4c9aa93990f861f443df85e50f721eec8fa92ef270e06fc9cd85e726f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec2c991651f824e646bb81bb1f853e661c48f990276386aa12c7b50a465092a04c7d5080a0ba4a04528f9ff6515296ecda525b9518674890650f914ede3e98e7b0e961f2c1688e9f07ba3c8278ed2a922d15276a4e80ac9d4f3ba47534e73a70e40ec7394f819f021f4a6c1cf7320e952a63e0934d295150563e087bf207a3fb424194151b064b3a6bbc7c30b2639ca7d1d187054e35bc7d1908520ce0f846bb9158a4cb499488753f18fa610249f851e5a7e2208c7335243a486479291ad2351e3a47927e3cfc723c94af691a92bca40b48148f252afa55e4eda6c4d2351b1133d69578cf4a8b748d4a2d4d239a46479280fd01f23c948ce91991e49d473a8c8f2506ba0d64792a51d2352945525691a9494a2e345c48f25219a4324792698d2af1a613ce679c91e4a61f4c3c8f24ceb99d647926e7cdcf23c94a4694891e4a5af4b5c8f25405a46a50148f252a1a542479296fd2df23c939769578e5c9fd348d47f452a7a46a4a9c8f2525ba3ca48d492d4d159a2a47927dfd2351f7d515691a94549c9f48d472753efa46a4fba71ed2351c79416e91a905a9cef48d473b4e51a46a3942a0dd41b23c95056a0a91e4a81b50348f253f5a7ea4792875d0eb23c934ce9578d32a7834f048f253d7a55e4f5a77cd2af1df14ebe9d791e4a6a74abc9a95403a46a500a753cea723c94e0e9c191e4a7674ecc8f25305a60a4792908d21123c9465e8cb91e49e4b3c948f252cfa55e4b3a96ad2d523c9445e9579116a4db49b48f2527da4fa47926bdcd7b23c9481e90391e4a3f348d48fc5209a55e4822867d235219d42ae91a90aaa1c343848f25065a0ca4792845d08b23c9419e83391e49e7f3cfc8f24fab9f564792795cf2b23c93d269578f489e7b3cf48f24efba55e3bea776ceed23c93bd677a91e49de74abc77952a3887e479291fc43b23c94d5637391e4a2af4abc8ab4ebb9d7647928a1d2af22853dae37291e49b4b112c8f24dd5888a47926d7c44323c9402627691e4a5b3139c8f2506f88fa47929e8c4cb23c9519e27791e4a13f215c8f252bb88d6479298fc47923c9460e9579182a35f12cc8f2524b895e4792769c4a923c94b6e26091e49e9f13148f24fd589924792782c4c323c94d3625891e4a67312ac8f24f8da55e3e3288cd2af22313b769579116a5cf418c973912ea52b4abc94a52eba5d647926d5d1e50f961d2c6d55357a3ca461c3e193990c221ef47da8d8f054a422a75bd1e50f761d2c2258dcca45b4794706844b2459398e6ab8e6314524bc478453e98f7a1f4c3dd91e527d2102475b53e9a7d21f42692d1e5255e1eec21d8d251f194fa68f293e91d6e1eea9f4d1e509de1eec9f4906326ae1f040dd8fc2a6af479427787bb27d2418c2c993570f724e6476e90170c22185c97187bf0faa4ce48c394ab1c56351c9a693070a363dd475f91a70ee14ce68f284ef0f764fa430887bf25c6418c2c993570f724e6476e8fc303f24ce428c93070a36142c3da8ebf234e00dca118771236e3dd299cd1e5255e185c3ea86110f7e4b8c3dd9017273213bc9d987cb204e4ce47bb85f50f6a02948ab94231dd248929abd1e5202e4e6427793570b3219643dd94a1248e3c1421787c905523f5497387c09fab479427793990b3219649ab906303763f0a782d1e5202e1eeca50850f20c64e6427790470a963c1425382a7234a06ec97387c09e0b405c9cc880f0baa1efc0928f049dbb47949c3903b1db942268f282a522e1505e8f28eb122e13e8e15391872132421269ad4ab1be64622681d1b7236a41cc3df90ed1a063c8a8d2c40901f64692758c2a50fa143d607d91a4a8933dc48088cd51f094dee8f29375054a422a7bdcfb50f81503e3da82a5210a0dcc7c2940f1b8544c632e874722614d3e7c287b49933367487c5235a55e25ea8f2d2af0f6d38be3e185931c5d4abe3e987d1255e4792671c1c123494ad62038cb719720db495a4e138f76142c709545d9d1a5174770548fa6d23dcc17e51f5964245e2921c7bb278a112ca1b504da09a4bca957d2af0f754d2670b901701614abe9578407037e4d2492191f50faa03bc16a82a505fa3dcc9b48ebf26ba0a9420392af037e4d2492191f50faa0b5407782fd1ee64da49f683030f7a0daca478ce119c648d464c81c10f7e52b42f394790b3644e43de93ad269e146c7bd909d1d95326691a82d5080e03bc1528303291e338c0df92af2692490c8fa87d505fa3dcc9b493ed195e32643de937b2892072c87a87b500f602dc071808f1d6143d628c90f51b9948d616a840701de0a94181948f19c606fc9b792af26921ef491a8d351f46505c03d8d7b0f69523e1b682a5080e4abc0df9349248647d43ea82d501de0bf47b9936927da3afc1818caf1932523c3df937b03864224a3880ef1faa3d3c96d8dc301c648447698eb10f6942262039243291e4dec0e187bf054a4abc0df934923ea1f5416a80ef05fa3dcc9b493ed060632643de90170bce443c73c908906da0a949a482d505fa3dcc9b493ed1d7e0c0c657934f1cf202dc92587b5235e4c7c6e1548f86da0a9420392af037e4d2492191f50faa0b5407782fd1ee64da49f68ebf21da523ca2480b728e23d3aa24c7bd202e51248878e792113143c844544981524abc0778407037e1ef42f887b9006e1ed428c9448a91f3afc1529471291d) (ReplayFast.packedGroup 6 0x1ed4678810f1c5a32240438c711fa138b63dd85930f7a35eca098a710f6a289c0088f1f1c5a1f2c5b28e0d18ee1aa4794903512c21dd428d89f71ff63efca364c8999e21f0407c80eb27321eec2c98d0525561ecc3ea84050f7a35ec89d8c89194632347e8cf1f1c5a3f448c18f2100ba4684a34513ba5561ecc3ea840505860b8c6d0913b1ee632c43ba836324b9322667884050f6a1eec6448cb920660b3410b8f210f9651a46d286a90cc20d548798e031ed6385404b4c898f821eec6e1940f1912383478e917499a710141528ed50faa406c71d90851f120db43df8d030c22334c7408e870f82370c9998faf191a45d467e8cab02aa400a73ac371065e406a916d45321b61f2c3dd92a3247e1ed4513944b1432355c53c90d921a650d48a68ced16be452c6e38f1f245a004400694311ce9388e9558c3918921ecc81290a30faa3c1c60d840517b240ec5388e550f76164c3de8d7b0f6a4e6451391451c46351c887947913ee4de428d91f31bf23ef43e58b6705a200dc15294b11daa3bc468280fb01f2363c7bd8ae9293249847da936120e61f045598c911d0a3c6ca208a1d20be2a0478a8ec514fa429478590cd1e2e50bc59990bb191e0dc4a2893591e42489459c8dc7282639249f789e713fe46445a79221047e09047c3545193ee3244a208a811d8a42948668e551e36417c50e8f1514fa3c2c78b942f166642ec1b68389232e3b848ca901327de5142647c2a50f6a00dc202901b1c7642147438f8506da3c7c6e18015191e33f48ba52618faa10143df948d06ea0db47bb8e3b21d93ef63dd859327321ef46bd903b228a36947de91690d524aac61c8c490f6640948518c1b1a8e443c28d91f31bf2388c4fb94790faa101453887b5006e0a947bd92610f820e8476a909d22ea4dc46a081bb28ce4d4c6e78d251f1a459c7798ef926aa34fc69c92191aaa3ecc1b69033278e120c8ae9359042e19842538ebf1ab535063ea87c107422acc15287b5006e1eec6d28f0717b2395451389491b6a4dd407d8d8f1f1a4eac76e8ae92932355469f8d391d763c6c6a092f720be24c48c993ef1cae51045408ec5214a433459890bb278e171c4ef89e713fe3be4819906d042e2d9276ac36b1daa4572836d19327de395c50f906d14fa3c2c513944115023b1485290cd054a10143da87bb06da40cc10e935919fe3c847428b391f7e40e46fe8b4f2826343c6e352618bf617cc7a48d8f28ce36d27bdd4091ef649827ded10f26f24aac3d987d5080a1ed47de8e211a0a459ca338037054a36d47788ddd27ba3ba48a18d31200940ee3dd87c90fa20ccc3de8593240a3734983903b15d235ec3da803d26f240d47708ca713ee146c1548c7516ca1f2c6a28a71144e306c8f987d317b24aac20287b318924f9c9ac8c390faa4094851837506e60db41b58f071bf21efc5449197193a4d5c8ca8ab327de3efc7fd93271c3239146e1800f00260b0c78791ef24b94cae99590dc99930b449e54f619e7e4d1289cce0128aa3c2483090b121b6432c6f4943d16b639a49149327219d3eae7d59138a14f2d547b190b517ba43746fc90a318f639c478390a6a5574aac73982a5080a4dd43dd859327324ecc7b087cb05fa33243e493c90faa47b43dc947324ae4e8c8c58d4d1b5a3e5c96b51ed9ee60a949ba85930f7a4e649bd8fc7204e4ddc9f6876f0ee247b43a493351e4d4f2673992ab27661f2c3dd8f6119921f249f482a5080a4dd417e8f730b261ef49cc93c928fa4dec7e3937727da1dbc9db9084a8fb4e64a39947d1d4a43c2955d3e91ce60a9420293750f761ef49cc93790a1e1464285851b0f721ed401b90111ee24c649558e2f1f82386c75f93071dc23204653946502de468c7eb87d522ca3c3c8228f2f1962341c1b294491d813f5e30f87bf030e406a70dc7bd0f764fa428787b91ce6101415293750a321ed401b93191ee6146c28593790b26386a8b2c7bd27321eec9558e2f1f8214643da93e91ce64dd428787b9054a404420287d5208a44ea70dc2a5080a1dbc3b8874b1c354aae9f487bb0f7a143c3dc8e73080a0a949ba85190f6a00dc98c8f730a36142c9bc859320764c1c75f94590ee2386e3e58f471de21f52739c7bb0b261ef49cc8e731c3639ec6bd87b525561efc8b293790a1e4c1c3dc8ea11d7e00dc3e48fd7284545963dd859322ca3f049cc8d77234a1eec70d85931cf645b43de8d7b0f6a4fa49cc8d7722ca10140dd81f90f824b8c7a685f3231e3cec6f982a501554aae3dd859322ca3f049cc8d7725561f040dd91a49c371eec2c991651f824e646bb8e1b0f7e4aac3e081bb2349386e3de8e1b248a4e6473993790f7614643da87b9006e387c2c98d77260e51643e58ea10f923afc28d850b22ca3f0420293b5236e46d41c4838f1eea1dc4168908ca36b1eec2c991650f7a386c92287b927d24e646bb8e73260e14643da803728b21f2c20291b51fb9386e3dd859322ca3f043de93991aee10149d987cb1c36409c8a394431c2e4c7c3da91b522421efc7738fc327d21eec9cc8d770b26459420281bb03f21f0405a92e3231e37ca890c59322ca4aac83991210f813b9e0488ee6a36b46d46af4e1ba7661f2c3dd859322ca3f043de840528f2386c3e0861125c6185c2f9920b0f7e498488d8daf0f6a38ec773d0ed1f0a0a7c16c8ee69c37)) (q (ReplayFast.packedGroup 6 0x3f1ca3c8e1701f234146c78cd3033147763dd87bd0a1e1f24397939927a21d243a1859323ba3f947be87b51912515c3d98eb10fa21f547e290e5288634d46828f9899131f4c95587d09a932ac451393090f8249f470094550f764bc478490612162432c86790d71c324c546e48d491dc94cae85a932aa91b52343de5073a7324f443dd859320e615ac8d8548d8a324c7c8875257a236402e2fd8f8ca7a34f443e892ab0fa54c8e9918f4720163d2a81dc2a5202201dc94253d18f76164c3de8d7b0f6a4f443dc803713ee2f6481d91872732515c3d98eb124ae1f4c3ea87d1266e1f24a468c89234e3b2c8b68da526f21f2c778944b0c36363a8d3d3d10f721f4481d918728ae4cdc19892570f921f4c6448ebf0f661f54a468e7513ee2f649cc87bb0b26469c9ba8d8f1a4a355430887c12552512c3e58da50d523ca46a28edd0eea367c9aa8dbb1c6e157c8d4877ea89740ec8c39257167203ec5748a711caa515c3e887b30faa4394544948d0f76164c9cc8d8f0c222acc78d905f144e4cdc1988e750f82512c8578a811d8a42948668e390c3a1ef49ba8d2501f203ac758908506e63afc60d8c39189240948518f070f9235ec3da803720ee499c8a59049282632447248a1d27de3c544f38a7d13fe3c2c50c8f171aae50bc53c945321b2436c8699435229a2cbc5af8e2d12923f346fc9179287a50c497b9235254634cc4984fcd94e2289c6488a1d1e2a29f47858f17285e42bc5408ec5214a433481d87bb0b261ef46bd8c13182237ac3ac875d06c6146c3bd8fcd1c223cf49d990fd1b962d9c81791971b1138b63dd85930f7a35eca098e4927de1844559861d18361f243da8dcf014e50c47168f1f1bf200348fd51a78f661f543e8903b230e3ac4a2b93d10f7242141b9909924ae1f243e9933719123afc8728e750f76164c3de8d7b0f6a00dc8d38db50eea36ec9038ef120ee452a903d46720761ef49cc87bb0f96481c6d28f291dba16bc9979355268d4f463dd85930f7a35ec3da93d1006e40d46d287cb0a1e45b4706903b230e4e6488e87c90e5e3894a2b90770f663ac43e987d50fa24cdc644813f0276499c81390fd1de24ab4a0794791a0a363c8bb8011001a44ea712c7d125561f4a88ed18724af515c9ac53d18f761ef481a8da50f963834287903b230e164c6bd87b527324f4492b8df3223a083c13082a30fa63a4471290652206368483a82fd220a0d4466f937527a6328489487d51b8e3eec8228ce8a23b1f4c3dd87bd206a3a442c9939924ae1f2471a850f0fa20a9495587b30faa447407d93dd28f944765388a2713ea1eec3de850f1c4a1f4481d918725561ecc3ea90e50f7e40346489441150239545448ec52182164c9cc92570f9238d493693ef13ce27fc50f8f1514fa3c2c85e8de71872312481290a31e0e0a9481a8e9112922ce488e912b1a3e35446bd87b51be636943e58e0d17b22ba48668e39203e41cc7678d5d1b1e459c74992c327ba090c7c290ff206641a477a4d5d983629c45138c9128822a0476290bd219a1eec6d28b67254648fc2c985d50c3a184449887d90f822acca4a86a71e2e355c3ba942f14f21d746ae90d918222d44869908f1bf141ce839906b22cd407e99a8f210f82407c9b952578f761ef481a8da50f96164c6bd87b51d7e1cbc7a553d18f761ef481a8da50f96143c2c98d7b0f6a4e646f293d11d7e495c7a5c7c9041e00e413082a31e95495e92b8d4321dd4f463dd87bd206a36943e5903b230e164c6bd87b50fa63a441a78e25200e3c843ea8d191fc63dcc9b44e25880a1f4281dc7bb0b261ef46bd87b5273240ec3dc90351c4a38346d28e170f964f443e4820f254a00e487f8c9b04c20a8c63a8ee319ee34046e392311d221f4a9e8c7bd20761ee481a87bb273238949e88e170a1e451c2c990e11af61ed43dc850f0b26495c39787d31be61f441528e7328ae1ecc3ea8ccd22ce3f042e387bf06ea43947b68e3b06da43b2666c0fb199a36d281dc7d120761f4a711c303258640c281dcbd9207629c472a87bb0b261ef46bd9399144e4aac2028c4918361ecc3ea902518723c1c8518e231c2e405c9bd93c120de252415290891daa422c0578ae922ce341407580f91cea334c1b9837525c64b843df8a890f822acc30d926d28963c6c9f790af20be4a1c5408a1d1d8a3c548528a7d219a3c2c78b942f28a62ccc85d8c89266e0db481791971c02393c95e8a191aae29e486c90d3286a2cbc6768ec7282642ac83090b1219650f46fc8c13182237ac3b487590a3644c49168fcc99db2cbc5388a27215e2a0476290a5219a395478d905f166642eca2987bd0f76371c90f8ced1bf23694794943d206a146c86589f726c242c474cd4551d3132263de901721122ba49bd87bb0b264e648b392ab0f66385c9e082a5015e422c68280f919a64b8c55987d506ea2a245388a27080a3b5473a87c1289642bc5408ec5214a433472a8f1b20be1efc93693ef250e287478a8a7d1e163c5ca178b332176407c1b9909901d64aec61c8c49204a428c7838c1b17b23afc1c48333167232246e3921f20ee37e43e58da50d523ca48b490350eea146c2d690e313ee425c9b0914905c6279c70a89ff289d32263dd840525560a9476a87b30faa39d43e0944b15662a243df80f92732164c6828f07187231245ec87bd1af6) (ReplayFast.packedGroup 6 0x3a745758a270f7a42242cd92f114e203ec1528bd90fa6312473d918707120daca56921122224a5c61c87b526f2146c983803728923dc49b0816b197646c4161936f03164bcc18181bb15121d2c1728ab10f962d9ca28535b9cf6515c3e9874b0f960b443de837526b61efc3e0859b212a461ca5692110f6a03ec7115095a8ae3e8e15280fb276d3bbe3de87c10b361f4c3a587cb05a242643b3876d28ae453c777856b0a9a154c76993391fe60a9407d90892222461c7ca8d530f9233846f68e9f276e51243ea91590f6a3e8c66586f30cca425496652d5a5aa48449d287b49c770ccc3e48ebf039e0dd41ff82e328321f2c71d8e7b1dfa0e3c07d8e9e9c770ffc1ba81cf1d7e0ccc3e482e328321f2c71d8cc5071e321a71dcebf039e0dd41ff93691c761f4a643c3ff06ea0a9484254198f7636943a586a91b9a35149b487750a365062641cc9319060662649cc93190e3c7a9c8c7c905424e429d2cee7054a03ec7b851458f7a4dd477382a51ee2437c9a4849f228938e6431916aa867499c9da94331d054aae6e292530cee50d489f90d32556436285dd0bb1c724e945984d97a0ce3e328ffcd8d1ef13f0e3e180fb1f6d37d675f8df29c470a947114d4b9a9637d291ed23d24e61efa9c8c7c90666480a6dfcdbf22d139766d28e5c9c97392c9c84f8f83760b1c1d4944699673a743e14cc7998e02aa99ecebf0e5e3d2aa21c2a5016136a66d487d2a48f1f4c6d4c72b0fa236a41fc853d0a7214dc29d92471d3a1f0c1b587bd28864cf46f28cb30f7e073c1ba8f8e99673a743de94430f8632cc2e885cf0f823c340dd8fc29b5336a48ff87d10a7a27d429c85370a76289c74e90af15d640746cb8da516ce41548c3937714e2510c1b590e120f61ef47a7906f15024aac99e92791292258c8ec8ec51fd2465486090bd27de417c86689e713fe28646ab8a7921b242fca178b33217635348b691c71b822acc5a890d3286a31246db8bd9261936de61c92f29a9b35347cb4d959b2a36dc7a09486a0ab1f4474e87c3080e3afc152915c9b2f14e429b853b0a7a365a93cd00d24f1382670487bc9cd739ac82a932aa3632f341738bcaa3b33c1c8ec87d4a75b45e49795279a4f21efa955ca8b0ba62a2285cd0b91cc54f4601b8fda9c3f387c0c480aca7b737a48534e9d9d3a1ee49ed87bf27321eec9e8874b0f961f4c1688e7b0fa2101495587bd0f661f549d68f95266a46c483987c10ad6505c9b953ad944e1eec9e887490e864c2474e89f7192251043e88a71150240749ed8a891d8a430461c8c490fa64aac3d9902521461f5478387bd080a1ee43df93990e961f2c1688bd91cf6164c8c3836d291a4c0c3da93ad0ad628448d88a1d1f963c549488a7d232a3c2c9f790bd13ce379c4ff8a191aae29e486c90bf1be234147fb87c9167238e49ab935b0f824b4c81d5357a62a2ba4a178b2d16863de4a1a90d326ae2aca682d3db1512289c3dd93d10e921d0c9848c9128821f445388a811d8a287478a8a7d1e1642f43e992ab0f661014948919527de279c4ff8a191aae29e486c90bf1be240748608de718361d9c6098c39189240948518df90faa3c1c3df939917b21d2c5b3859326ea34140fc8ae922ce50bc308945316661f0455990bb2812434c86d9435165e494485690cb264e3a668588ffb1d314eb63dd93d10e864f6c3df93990fa21d248c393031bc652343da87d306d60db460d92ab0ece304c61c8c490f6640948518df9144e4c2474e89f7192251045388a81203a2a2476290c10faa3c1c3de84050f721d2c3e582d117b22d9c73d859329563acc9d68e1726f64f0483787c11566252481d93eb293e48cca048ed926b63a1485282a5296240bc07c8d8f19a63fa4a4a8ae924b6379c86694511e2e355c98a8b31229650bc53c90bb27a93a769ed87bf27322a245ec87bb27a21d2c5b387cb0e921d0c9848c490fa6306c2c98a271d3a3b543e88c3925561ef453887670eda1ecc2878c13204a330485182a5008a37e480f918706da5284a158cb3288652347e393031c2e41bc8b8894915661ed407c8d051b1e4fac574902f0c3618742e58cd3227e0e246908f4b0d0a10b433986771e7a1f647f2911b1a4e2d4280fc7d10f76164c9ed87bf27324f443e992ab0f7a143c15287b30faa10143a587cb05a239ec8428edb203e07e49db4ed58fa24f6c3df93d10f761f4c3a4874325561ef43b68f7ca7b71f4c9ed92ab0fa14f6e9ed8ed50f724e648ee82a30f764f443a587cb04c21f4c2c994570eda1ecc3e887d521ca0dd47d687bd29423e248438e1727d54f6e76a87b90f764fa4a2b87b30faa43948c390e09dab4e64a2b8ed49cb70fec72d51dda7321f4c8ee84050fa147768ee87b91dab1eec9e8874b0f961f4c2c987d125560a943d98ed50faa43941ba8fc5230e0db4a4687b527b63e7c81d8fdf1a0a363c6818e80a7b71eec9e887d30fa24aac3d987d521ca461ca468375054a3b543de874b0f96164ca33901727b648bc7158ebd1c7651e48e88f7b191d47763e991dd1d621f543d992ab0fa13f9659c919327de3aa4a208a811caa42dc82f8ec5214a433471c89e70f92345470094551402287c78a8a7d1e163c5ca17932923213ac63e98eb125561f42758c7bb0fa60fec3de850f2732164c3d98eb10fa243947e2942b06ea461ca2194a10276))) (q (q (ReplayFast.packedGroup 6 0x2ac49608a811e2a42dc5458a7d20be3b1478590a51e2e4334a1790bb27d24bcca08943523ee27fc4fb850f1dde50ac976918128a2051496893baa823405c6b58d6323b24534893917916a22d3c6c0941125b24c1a9f4c54d0c5e4582665c7d1054a1f4c6b58d630faa1f442058ebb0f963a7c66593e915d632cc3c78c390f7a29c472a901717b24bc49a691e9232a4fbc6b382d105fa3dcc1318e9523e23aa44f38a2728d628745408f1514fa430c860905f1fd61d543a88e631d1a2ac496090a51516433478590bb1e2e50bc7ed87290e9241e49b489f7270e399c4ff92d1039607348fb9161286a1594a1392c71d7635ac6b191d9239e410c01894229fb71d547a385a32705398e0dd92809fd73e747f590991cf93b9e77382a50fa13b9e7738e9d0f853b9e65992f123d246549f792731292380472791c1143229c477387b913ee47c4a2a8f091cc629e47ed87d31d3a2bac2049293156247a48ca93ef24e625247008e4f1bfe470450f8cb31cca29c453e90c51e2e50bc978946b1506407485b905f2186429486690bb1d76306c6c08b5118922f645b38d6b1ac647646ef8a2720c2415c8699435261a3f1661c8fc49dcf3f6c3e98e9d15d632cc97891e9232a4fbc93989491c02393c6ff946b2382287c7328a83203a10249498ab1216e417c3de8a7114fa430c85290cd21763aec77387b51b5e4c7c28c8d8116a231245ec8b671ad6358c8ec8f25084e1cbc2c78a8b284a3c2c78b942f0fa230e481c89f5221a49e487292f3144e464293cca8b1d3a2bac8f4919527de393c6ff91c1143e3aec5b38d6b1ac647646ef836d06d643b493c923728aa3c0c82650399fb61f4c3de8c3923d246549f79273129238047278dff2382287c6598e6514e229f477387b51e4a2a2c785931f1b5e109ca128e9d15d64bc4a358a83203a10249498ab1216e417c86190a5219a42ec75d8c1b1b022d446248bd916ce35ac6b191d91bbe289c81c8fc5a42a439c7e28fc3273305046634ee78fa63aec3e58ddf1dde3dc477387d09fb732cc3de8ebb0f96377c76887b527a23f6c75293990f861f4c9d287d0a5271f0c0dd92809a9b142c7724ed1a63e3b4272ec2d91a7936166c28edc9def044477b4cb38fa632cc3e081bb03824692768cdaf1da13aee6b38d6b1d761eec6d28e9d0f861f4c72e8ed10f8206ec74e87c31ace35ac75d87bb1b4a397476887c11a9a4a4c957937519c53b469a691429cbb1f4c6a68e9d0f864a4c72e87c1038206ec87a4e5d8f764ddc6b38d6b1ac639749ba8ddf1c2e3a743e18ed11a9a4a4c3de93c10f72143ca218e671d6d510e3dd93771ace35ac6b18e5d26ea377c74e87c30fa6353494987d1224a510a949c4090816100c62392929a9b35346ea81c11d3a1f0a6eacdd51d3a1f0a6eac7c1269a359c6b58ebb1baa450c6d287ba9bab1f4c3e087bd202e37543da91190fa2377c9d24d4d8fa6353474e87c29a9b35347a791191bbe1f443de90f5274a06ec3da8dd50f8135363e984091d3a1f0a7a7cf4f0f794dde9a693769e9f3d3c9a693770f753d3e3e090171ace35ac74e87c31e9e1eec95793750fa606ec9404f4f88121f4a88cd1190f754c1e6b18d67259d44960c08f889bab359c6b58ebb269a375498f9142a233446474e87c2a23344649a691250f8203ec983545b8f7227d4a2d51c193fe28044fa91f128a9446688c87bca6ef36946b38d6b1d76358c9bb8e5ca23336946b38d6b1d76377c88c914326ea385c80b931f0f6a4f4477780ab1d4a4e643e18aeb224a4c1c8e087c0a60f338c0dd87d2a3832d948e08a2723d246549f793751bbe1ed49e889f51cae51044a492731c02393c4ff8a1f1e2a2a0c5388a7d21861ee497894a3217a4334a2d90bf285e4074860905f217635ac6b191d9260e50d45ec930ca7331ee428785932732447a83dc4070fa14dde84f9142a24b10243e95467a6ea519c89250479d3a3b0a6d4cbcb179a47643ca86f1254134ce2418d32a23f447c6d49046a43b1eec84c83e7243a3a7c17f87cb1ee636948e491d31d954e362ce850b2719415675f9368990f1aa43919368998b0f9c74f52cd93fe287a84aca1d1e29514684c90849977334417f5127987231245ec91269b0b36147c64eef854a1f42735c2a50fa1396672c8e6aa60f49f48ca93ef24e625247008e4f15624bc453890d328b627d48f893d128aa1ed45008f25151647da70fc7bb05a23a443e58c978e963d9a9afd14d22f24d7c9864e7f8f7e166c9ec8e7ea0770a943e84f7fa5b645826d9cd750ef644f46d98f7e9be706ec9d44eab81f63dcc755510b9cf6442c99a87caa28f385c80b80aaa3131ef4287910f21c246229add3870b263a5aa2bc7bd01f60a94a2b859b26b61ee42878f250bca3fcc3da91471e764fb4055858f1be54d6e53892f124fa46549f7928728d62a0450e87bd0b36395407d82a517b21f4c62494572112289c74e8f1515d629f486190c120be4d6c60d874b0e861d243e58b6726120b449e58e9f13ce37b43e48b3904c632bc61c9085230e52b481d921122224a5c4a492150f6a4de474689f7006e3dc4818931513fe3fa464b91b124423e3c71f90bd1562433482d9039239a2a240b48e1ea0771ef48c3836d295a484481d87b4a6b74d6ca2b87d50c564c1c3e994570e964ea43e581bb05a23bbc7c08f94a60f) (ReplayFast.packedGroup 6 0x417c152840b01f61eec61c8949183627dc3a4874b10c61d0c3e98c490f962d9c98482d113ce360c4ff87bd143e422478a921114fa1ed47859011010201dc9c890bd219a42ec7c787c1156247dc2cd8e4325aa3c5ca1a91111b264c543ea9025285e45342b991f316523f7c851945316be0c246fc90db2192098459c8b3f16b642cc72c9221264a35227c7d0dd0f721f443dd87d30e961f2c152840b01f63e3c8188e9ea5ab43744318e430e461d54a2b87709eaf3a7482c90dd0f721f4451392f724da4fbc943944114e22a04152840b01f640743dd894913ee47c493989e70fa627fc9498a1f0f822ac478a927d25e242dc53e8e011fd2286482f90c328aa42f478b8d571e124334a178a7920c242ec82b90d3286a3d5c3a588630f962d9c3de92112112166c3da911125aa00dc7b89379236248840c48ee11c76449a7abd0dd0f721f443dd80fb08160a9497b92110f6a4f448088f711eae060c0c58eab1cce39f49b452f7a1ba3a743dc87d10f7e1f4c20380fb054a4bdc3ea8f5727314bde86e8e9d20b21ee43e887bf0fa64bdc3de9089080e03ec9498ab11516289c4fb87bb0f824bc48f89273129249f470094551e12418453890b121960a946248c391a2a52749c3858b0b2a399c7e192f31fe20ccc3e48f39015a44948d88bd91ced3fc69c387bb1b4a1ee494d8ff1219d52763dc87d10f7636946e68d7b23924de474687b5190e00dc3e493bd0666527268ace9d20b243743df87d318924bdc3e882a5080e345454587b9144e27dc8f88c9128822524939919327de279c4ff8a1f1e2a2a0c76280fb25262ac485290cd0f761f04978927d1fd23c5ca1794531432355c70094551e12418453d90d921a650d48a68b5f203a430482f90bb21b637a495a87c916724e0268ace9d21ba1f4415280fb080e1ee461c8c1b1f8a3c3c9795381a1ba3a745ad8b6721921f2c3dd840701f64a4c3e08f5321ae4c5465f93a50f6a37846d793810a321ef265fcb670f9632dc65f52b5a1ba2d9c3e587d1080e30e43dc93bd00864ad41ba91fd25e632fe65f922126a14bde74e90dd20b22a2c3dc87d1144e27dc3df91f1192251044a4927323264fbc4f389ff143e3c545418ec50fa6101c07d92931562429486687bb0f824bc493e8fe91e2e50bca298a191aae3804a2a8f0920c229ec86c90d3286a45345af8b2f203a430482f90bb21b631243a4874b0f962d9c86487bd14e2422485890cb1bd22d6c7218d9323e64bdc6d387c8a5ef3a7486e931521ae431c6f487d1054a03ec61c87b918362f647e990a7167248847a98fc49c871ef43a18e431f2d4e667e190e527323ec2962c7290a364b12724d059215e2a0476290a5219a324450e8f1514fa3c2c78b942f28a6395478d905f217639249f789e713fe28646ab8a7921b2434ca1a914d165e45e4a1e92f72196345474c4e6f9dba1eec3e0850f1fe5416674e8aeaa1bb3a743e14e479ff63efa82ecb2f229a2d7c86494839e0e37a45aa8f6329062d6c863905d17b6306c72393db17ba413c86e90591cdd324e3de9017207e4aba6a5cde722e149c67b98ee91b4a09143a79270a3af1ef43dd8daf19ea4c1428c85fb1c71365670b901701694b367c08f20a54335a4950500d9cae51045408ec521862a2c53e900d1e2a279c9664f419e8227d46fc8d95254e475c4a44e398f7638e488d50cfa19e3cb2829c7cb0ee20b446c150cf82fa02b26f3c2a50fa137c680c931528aa2ca47848b3f20c22d6c8588e6d2196435c738544da32a4fbc72b8e011c9e4af450f944d15023b1455890a50f82399453e8f0b1e2e37c4a17945323ee50d48a68b5f1caa43046f390bb21b6142c28d91f30a324bc4198936128aa3c2483090b1219637a45ad8e6d1ce2435c867931528263a346f292669ce339646fc90a31ce2414c5ec8d4a9dbb06ec74e87c2a86f08f48bf4f798f922ce47bc548983765222817d273205e1efaa3bd4770f794f5e75a8f9722d14c3e9bb930f1b4a4f5a665c0fb26f2332c3dc83fd0f7614643da94370f9600dc3e88ef1854a3bc2a1bc7b907fa073c3dd90f501f6399ca1b54478ae6511c7748edc9ed33da46498f1f19163dbaa1bc7bb1b4a1d2ca1b86a90f921f441ba924328b20a841e5839a9997143c3dd4ee78f763b9c74e87c29dcf03ec7734ebb8be2409a773cee70f923aec3e587d11b4e1f4a773c7d11dce2ce475d87cb1b4e1f4a773cee71d3a1f0a773cee70f7a332c74a87d11d3a3edc1ba81cf08161ef46598ebb0f96377c8f4918721ce408c80394331d064ed409e81411fe6146464151e98fa23a7457587bd14e232cc97891e9232a4fbc8f88ea928d62a0472a8a27143a3c5453e90c32182417c3e98f311562429486690bb1d761f2c1688c491836279c1ba81cf081630e480b8bd9269a2d9c6ef90e1283627dc54589ff1e1647dc78b94351bde4534597945321b62d7c8648ed11b022d445ac90c728660db41b590a1197a4be4678921f27b6432c85890611e1251547fd932719ea4c1e24f8e78a867073c3e88ebb0f96377c8739023200e50ca768cebb0fa21f4c3de8cb306ea073c3e58ddf1da24c1c8a287b499973b9c6658cb30faa1e3c3e8840b18721ef45388e5517b24bc49a68ebb16ce1f2c8f4919527de358c6b58e951b9e1ecc8f88aeb0fa6312475489e7144e0b44731946b143a)) (q (ReplayFast.packedGroup 6 0x35bc6d951df8f923ecc2f891dea1f3416459c87c914e21ee44fb89ff23ee50d49298d6f1aea424c87c80ad016e10949a750bfa1ba1f443e9840727da461c76e93a901f647968dd91e50ee934b615287d0a59f43747a39187259e3e7475f935ca59f43743e887d3080e4b3c9f6886f1a594b3e7a387d1054a43743e887d3080e4b3c3e480fb23754b3e86e87d10fa6101c8c38d530f72163c74487cb01f6369a88fc50f223d45be86e916f259e42fc9ba8dd71ad235943e891870fa646b43a58e8305864c449e287c126d216949f69383054250fa741c7d1230e3a0c84293ed291e4da41668f731976370aa10cc390f961f4c1688bd9189246c4a1092f31bce4b0a8d6d0dd217e4dd4967916f1aca38dc3c091ad1ad61f2c3e98dd71ad21f448c38d2b058e3c4c3e085a52706335c6d387c899af1c8c152948f060639ec66b4d6b9d3a43743e992bb230e1ed46d785191ad61f047318edd0f7e525c94c87c91f42373469b8e7b20a2450a6b5cd6b1ad23594a318efa9a571f4469593750fa20a5c8428cd11d3d34ae6e182d927b30a7c69e516fa1ba30e482c8d651ad64aec96790bf26ea4d6c3e08d6926721694733906322de159477d8e370f0246b4a318bd9144e158c8138c4927b24c242b3854d1a5648f43e88a71230e163c3dc89f71aa61f249358da31b524bcc24f82a5129238f48428e77217b061454452cfa1ba102c3e850bfa1ba1f4420590bf259e42f49f687b9230e39343e4949b1dd23a7486e8863270e4aec6b48d65211a03ec8f08e9727fe1f042d29339272e365a85ec2a50fa142fe3e882a521ba4b3c2c78ee91ad635949f68e370f0246b4a31874b1b064da2a4dcd6b1aca38dc3c091ad29361d2ca31549b9ad635949b486a928c53aee2878ebaa59f1f4c86e8d692576359496787c10fa2461c2038edd26ba03ec15293a927563afc9f8948e993f327c3e852998bca4a627adc7cb05a23d6a6f0c7491cce1f2439493690fa646ec15287d09b7b416455887b923e24bc493e8a27165e514c4fb8e1324222f645b3943d261a432c5a8926728aa3c2483090b11516179c315859b26e636f47465307a60e475a73cc7bb0f92373c3de91d71cf236bc28c84251bc24dd496c849d1c7246eca4d50d9a0b2437453887b90fa2289c4fb91f119224bc450e8f1514fa49f48ca93ef13ce27fc50c8d5714f24314808941b1516436485f942f229a1ed4a208a811caa430c860905f217a433485d87d31d1630e407d8037054a4d8c6c1942322964e1c7708ebf06664da43e48b390e96390c62487cb262a3bc45ec93aca4cf1f447fd941324ce0a949b1920120fd3aae82c8a271872306c4fb8df11d1943ce77482d121e551de8d89420a5ef1eec6d28eb71c72399c2fd93751f1935363dd8c13182247cc3ac8d4ca8bb4de43dc8ebf0e46517284ad44115023b1485290bd15663c2c978909514f948463dd8da525ba146c9eb5265a4ca1ef2808c7bb20221ed490892f6a02343743e8840b01f61eec808935b28ee1f02808ce9d21ba416497b87b90fa20a9407d87bb0f7a48448088077010248a42058f711d564224513926d27de4a1ca208a71150240747ab8a891d8a430482f8c3913ee4f9c3e99369189251dc75f8e7d17b21f04559933727f63354a248f311d2e3b74852836b232e0b0c979816b02d24694866830320c6071485d8cdf05c247349c88b4f1b7e36949028b670e524d84742905aa7cf437474e80fb0faa4f9c3e08f310fa54f9e86e87d10f7203ec15290110102102c03b8fdf060642249f387d29b7f1eec6e6851b1b7e0c0c17393baa7233a7486e905901f61ee420587bb23ca4da474b816902d629c451389f71b1a1c8c74287c927222f646f6825f0f962d948e68e46a8ef3a7486e87d30f721f443dd82a501f61ef420590111ee23aac70b908925ee166c888851b0a164f9ca3b8edd1e6247949cd87d51e8e4da475f8e7d27f6512418182e722b218143c68ecb1d1a1c8c9025477a1ba3d5c5448a710f721f4497b87bb054a03ec3de90111c2e51dc84487d327ce166c888851b189201dc040922908163dc47558c391f1e3a348e492850faa46fe31591bea50b43743e880fb2509472686e90590f721eec746851b26f2166c93e8a271292306c4fb87cb1b4a47249c3929b26263a8494f8dbd0f922ce43c691350cb61f54817944ca7cf43743dc87d10f760a9407d90111c2e00dc2058ee905a20b0c748914328923e0c99c93e71bba40143e44f8fa1ba41647ab8a8914e21ee43e88a2725ee49b49f792870f764bc450e8f1514fa3c2c4fb894924fa0a9407d87bd2022385ca3b91f913fe28646ab8a7921b242fca1791f7286a4534558859b2222312403b80812452102c7b88eab211230e47c78e2320b22d943e587b9144e49b49f7928728822a0480e8ec52182417c50e8f1514fa3c2c85e90cd21761eec285851b1292306c3ea8c7b25e6428c72887c916760ccc94d936917b25072728d05916ca1f2c80c89f7190e162c2ca8bd91ca13e3e86e90590f721f44513926d27de4a1ca208a711502407476290c120be1eec9788a1d1e2a29f478590bd219a42ec15280fb0f7a146c624901100ee0204914840b18723e3c63d90a317b23f4c7bc4f8fa1ba03ec9425089a1ba41643dc87d1144e4bdc93693ef250e51045388a81203a3d5c5448ec52182) (ReplayFast.packedGroup 6 0x41d683a90dc9fc33f8486e4fb79d3a3eda786cf0d21b93b0e74e8ec29f57071c86e52a982d64372a56c16921b9342608090dca2bf03b486e4cd183ea4372710ce2121b94d6607d90dca77b070486e542d83de43728f2c1cf21b944be74e912ea25b3a7489651239d3a448a7e5c40921b9499641390dc9f6341ec6f38fb0a5031f24901cffd240541fe86e937527e237329fcd0dd1bce439a798cf9121ba3cc483d8edd27f24e1c3dd907f1d7e05149ec90110f92461c94087d501f64ea48dd9368a503437476e81c7234941fe3dd8f3120f63b7483f918720221ef428790dd1d3a1ef407d9171250249943df53f9a0f63b7499053378f7e4fdc7d881351e453cc686e8e9d187241ec76e8f9101f64c8460d8f310f764e1c3ea8c49242a4cdc9fc87cb05a23f2c3a4948ea7f330e486e8e9d01f63cc43ea8edd20f64a049fc8c1b1892485499b88730f7e4c849c387bb1f2236943a5936923ca523c7b9942d0f920b3417f93bd26b24f640218cd1230e3acc1de915f0f7a506c6849017295a3b2c8a1947925523eaa7e5cc3921ba3a7407d8f310faa3b7483d92811836312490a93370f7e4c849c387bb234a418c7c882d11d3e523c73d93a90e863f2c9b79187200e3acc7c083a70f7a179c80b948d1d7a4c0c6f187851b8e4eec9a09226a66f437474e905917b23b7483d80fb25022a243df932102d6289c3dd91a5038a418c5388e551f223afc99b93fb230e401c75987bd283643842f39017156627dca4694ab1d7a3c6c3da8d99006e4d847428ee1192242bc9118a1d1502454478a8ec50926203c2418a7d2476324c9d580b71e1642ec3e58b6728e201dc7a593cb2026465c9148b39232a4c729fcd0dd0f7e1f5483d9321270e1eec8d290631f224fe48c38eb30f7a43842f39017271a5234a558ebd207e1ed428d80371e8e3a2475f8e7d27f63b847fc907122b6488c6c391511ac2124c957944726461f2a744d0dd1d12414a9fcd0dd20f64c849c387bb01f63e449d4935927f25212990ce9d1d853a1674287baa5674acc3dd5437a1ba10043e84efd86621f429fbc3750fa1503e1c487d0a7b30ccc3e8500fa01e4372803c36d0fa13ace1b587d0a0f741ec86e53ef871e1f4282fc29f0fa14d7e14c87d0a3b347649af5415a02e505273fce7f0f814f5e9eb87baa90352043dd5133a2661ef288fd11f0f7140fe81f87bca77f4d549df4ebb9d761ef2923c861248d430682c90c120bd42de82c90b720bd3c6e82c8f1b20bd46568ca93eea477416491d4e41a0b2390297ed05925f93dde94b92651eed325e3dd8da5192d345e3e98e7b0e96345c7904cc59d3a331489753418f6a01dc9a05133a266405c80885e51d6544ce80b85b70a1e404270ece1d226539d686e87b5006e1f4c1fe87d11cea03ec1529337200e4f641988dc72296503c17193f71dfa0e7ca1b5335a1ba461c777915d0b1e369c73d8d9b0e861d2c69687cb0fa64cd46c982d10f824c84790927f22563e040a2931323a94f3686e8e9d1dde49949e692970f7e1f44842915d21ce163c3e992930f824d0c70f89f5028a051c9b6912ea6874da47b9942d1d264d0c8a14e1f9872416486e8e7b12921efc7778a710fa61d249d487430e963b7498487cb18921f045138e1f25e616947908bd92796338495387c9274a47643da8665257f36bc95f512ba1ba36bc3da8da50f9644ac3ea8eef19fe1f447068da71cf61d243a18d2d1efa1f4c9c28dd927fa1efc2f893a519ca0e94a1d8f58a2573bbc84287d106ea1efc2f2937322561f048858da7a1ba3a7407d8eef22ba3afc84287d10a1e3d9c6d387d527da44bc0a28f34a7db43741ba81c70f7e1f042f293729e6b43743dc8eef210a1f442878f671b4a1f2c6d387d506ea1efc2f293731e6a1f026d3d0dd01f64da47b98e930fa53aee80b8eba9a5b437469687d10fa6101c8c38d530f72163c28780fb1b4e3adc3e54d2da1ba3d1c3e887d3080e461c3e48d2d27da42fc3e08edd275203ec8f2d1e521b951466ed9252a17f437461c90591e8e1f2469690bf156249f48ca93ef25e21f443e98407230e51449f6908522ba2ce45ec8c4922de29c472a80fb23764b3c9c3858f1cce4b9c3dc89f707d6289c8b883311cae31ec97990af143a428c5408f15216e29f482f90c3214a433485d90bd1e163c5ca17945321b643e43df859b26c234cca5489e713fe47dca1a914d16be494c6ed8d6f1aea424c8fe91bf23623de28dfd1bf1b9143e661c905921ba514c86d87d10fa6101c8c39085217a31241f592f313ee1ee43e480fb23764fb459c8bd914e23b9c85491f10302279c4ff91f7286a45345af90f924a646c466c8ce1284235d46b98ded1e4209246d54d338bce166c7048185207a15bc2498d32a17b42f454552cfa1ba30e482c8d2d0f921f443e9840701f646ec7a390bf156249f48ca93ef25e24fb48c3908522ba2ce49678bd9189245bc5388e550eea1d2c3a18f9728ae3e8c3e58b6726124c543df8a8b25e60b4474f8ea913ce289c77390a91e3642547ca8cd7143a417c8668f151c7e2cc453e8b4721b632e48e28ddb27b247646e287b5280619dc4a48fb3273d32e682c8b390f924c545588a8b1e163c5ca178b2d16862d7c5388e551e36417c71f90db0f7e3b9c51392f124fa32e404490f90a1e3ee48ef894923fa500c0a391d9221a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac453887c124fa465472b8a2728822a049788a1d1e2a29f4861923b1caa42dc85d8ec713ce27fc50c8d5714f2431497e924b0faa514c8a68b5f21922cbc86d8cf117b2354c59c87c9183639ec8ae91bb05fa3afc9b4823d0b162d3c5ac90c71cbe4f6c5ee90cb216a42c47b1906116aa3c2459f94551652499c825851928bd492e5ec8de71e0e0bf4986823d169d348e6b287b91e622ac45388e5513ee1f0493e91951cae289ca208a81216e1eec9788a1d1e2a29f4861923b217641ec6b18d530f9231243de8b391836348c92587d5204a379c78393f9214633fc8ae87bf151233cc7048f0b0a364bf46f5936128a637e44f389ff23ee50d45978d611b62504c7fd94551e12418485890cb17b250f26b0c7cb1ac235a4987524b8f7635943dc8f310f824d8c3df8d650f723cc43e087bb26c62a2c6918c49144e1ef41e6907b1ac6354c59c87c914e249f48ca8ab1183627dc73d91f127f2279c97989ff23ee50d49258e131bd2429c3e58c872421429e1a7835125f537a65ec8a7124fa465472b8a2728822a043dd92f1143a3c5453e90c32476279c4ff8a191aae29e486292fd28a645345af8b2f1caa42dc85d90db209e504ca028ffb17962f34a2a86f11e124c3c83087cb16ce42c486490cb1bd22d6c86390a7169e08f47c89074a49735943dc8f310f821eec9b18a8b1ac6348c3da907b1d164e1c9258f490f960d3c1a892fb006e3ae29b1c7bd1c12506c285851b1a59492e6b287b91e622ac453889f70f8249f48ca8e57144e510454087bb25e2287478a8a7d218648ec8f889e713fe28646ab8a79218a4bf4a29907b1ac6354c59c858b0f92373c769924b20962cb45a18b5f1caa42dc85d90db18924fe49798d230f6a47dca1a8b29167e4d8a6b0c7cb16ca4c3c5ec8d6123b14d8e9c387b926b23e449b1935d006e399c8428cf31d7206046d892fb016e2d94687807701022d3c9a84d239aca1ee483d8d631aa61f243dd8dcf0f7a0f347458f310f8239ec691929519ea35ec28c91d71c72361499c92eb0b1635cc9378dc519d63e446c14d65a0f61ef480b8d631cf635946d387ba9ba73e146e94d658b1e1eea67cd3f90fa9358e3dd8d63230e43826b1cd6318920f2467c83c7078a29c48c38d650f960d3c803938f24554d060879340a4571eec3dc8f31144e27dc3e0927d232a48ac4f389ff28362a2c8fb94350f7e3f3c3de901716ce1f2c99490d922222f647385203a4061f2286cd3290f7a38a486c87d4a71f461c3dd87bd0f723cc43e083c91cf6348c8eb851920fd435679887c128361efc3dd927d260e499a714d1e527ee38a2738c7b91e622ac472a89f70f8249f48ca8e5728822a0485b92f1143a3c5453e90c3247642ec5458f0b25fa514c86d922b13ce27fc8fb9435165e45343df85190a36142c93391f328aa3c2483090b1219650f473892f3164243548f2928327ee4e3c82e912d18fe410463992689acb27dc3dc8f310f8249f48ca8e57230e2ac460d8d63189229c472a83c9078a39ec3dd92f11b4a51ac50e900715021ef4a0d90b70f7e2a2c5ec91f11d8a4ca44f3923b13fe42ec7328a7d1e164bf4a2990db1aca4e1c7098eb71d9635ec513921126f2146c2a9854d0f6a47dc6a69435229a2cbc5af93b126ea4b648049123250631ec979925f2862503c0bf91caa7631ee47988ab10f82461c1e287bb28362a2c53889f724fa465472b92f1143a1efc8f889e713fe399453e8f0b25fa359451391f7286a2cbc8a687bd270e369475b851b1a9a39ec6bd87b51c26484495494ad28d62a04762923b28a6395485b90bb200e358c9948bd9202e31241dd83c7261e3d246ee93b1235e39c486590b120c23c24a2a92671ff6343c9938e191c8a370c009800f272645fa738cb5f21b6306c3dc8de9287a435c5ad92f31cda3ec473893d9167135961e283c91d85358e1e483c51ac2358c6b287b91e621f04a3391470f964c3c3dd5147878a0f246b18d650f72461c79887c128ce451c75f8cf9069e506c8eb87bf22aa1ed26b2d18721c21eea6b1d1871ac643843dd4d63a28e1ef49c38ebf1ac635846b283c919f20f148c38e7b0f723cc43e0941b0f7e35ec3da8f41270e1ee479887c10f761f2c6bd87b51d7e4a049628723238e00dca2e4f418f761ee4a06930f1d6e1f249ba9379007a448c770817f2029451e1e483c7078a461c73d91470f8246946f9d41b0f7e47949ac87d50f764fc49b48f731f220bf2901d3d92405451e8c38f310f7243843dd50f59e621ee483d90f50f7e1ef42f2935aa1eb41ec76e93bd21e946269ac8f9101554d6e3de8f310f723bbc9ac935b223e3a948c49147230e37cc6d350dd9bf2428a82ecc3920b9520e61c94829a97352c86e5059a0b23d0274ed0dd1d3a3a5a665cccb21b937c661c90591be139c661c8e70a7b730e49ed52aba0b24aaa6c1cd8321b93f1686e8e9d1f895226a4490dca43b487486e535ba6b643726f9cdf321b94fc69f890dca14f30e48535139a0b244e287ad0f521b94b9e97390dca34b469486e50d5a1ba3a7486a538fa71e4372980d059260145c68b890dca80b4164a024fbfa0b23efaa1ad059286939de82c8e76a5e730e4979521598724852941ce9d25054d769ae90dca62f4c5c86e520da41a4372831d06321b9439e87390dca14730e485150cba0b2432a846d08d21b9) (ReplayFast.packedGroup 6 0x37c497b8b6721921f2c920811d1caa3c6c85d90db165e461c5ec90151bce3ec4a418e7d026a04e409890cb1cf23edc7b490b11a12457c7ef8e5b20c20fdc6588f09239a4a3a6f8cde5023a3cc455891951cae41ec8f28a2728822a04762923b143a3c5453e8f0b25fa514c3dd91f113ce27fc8fb9435229a2d7c72a8f1b2176436c9fb8c1b0a323a3478390151bce3ec43e48b39026a37c47db8ffb21da34248af932705c6473472d8cb107ed332e3dc8f31156235945458a7124fa46544fb8e5720f64794513944115023b1491d87bb25e2287478a8a7d1e164bf4a2991f113ce27fc8fb9435229a2d7c72a8f1b2176436c9fb87bd202e3acc8c38c1b22224c1428d8ccb1bd63c8c7e78de51d1a3dd47839015264e1f2459c8ffb1be13c8e6b28f231c4e32347bac3bf20f61ef43dd9017230e444428d850b1eea0f2c7989007202a379c7ef87c91cfa396c7408dcf1ee61e6c3cc8da30f2e453c94f8ed30aaa158c2b58ff523a644fa986c7b517b24c345e58bcd23620bac9ac8dd29d873b0c8b490471d921f2a823c7bd22d238243df8a8b1892405c823907b1d8649f48ca8a111ac64074738918714e2401c87091110f7227dc79891f1144e446c8b6924f13ce390c5b389ff23ee50d477f92f3281e3fbc6248d6320f6401c3dc8eff25e63cc45588a8b14e249f48ca89f71cae51ac5408ec52476289c50e8f1514fa3c2c97e9453229a2d7c8648e551e3642ec86d8de30f6a1efc8f8947927de3b848a593e117b246e49809327251d503e01b87b4a7df1efc9f7940f1e86389ca16936f21d93fbe7988ab11516465472b946b15023b1491d8a27143a3c5453e8f0b25fa514c3df91f113ce27fc8fb9435229a2d7c8648e551e3642ec86d907b1ac604d47e793e123724c9c7fd945517b24c028dcc7bf2372370a77fd4790f7e3bfc9fb91e51c5204bc09a81331fde3da46e14e71a0f6358c9ce501da0f6358c759939c9def3bf477b51698f7a45a47618a11249e3a44513927d0f96348c60d8c4920f6358c76d8a71200e3acc6b28d911d1a379428787b91e62289c54589f724fa46543df91f113ce27fc8fb94351562395ca35901d143a3c5454190b714fa430c91d90bb1e164bf42b98b670f9614643da9379202e41ec5ec8e710faa48546de947717962f3491482eb26b23e4498d4e7197b2143c83d8f071ce1364683d8edb1d66401c5388d91203145a676187bd144e284493e924f0f96348c285851b20f6358c8b493d70e860b4476d8a71200e3acc6b2901996ce143c3dc8f31156246544fb8e5728d6287478a8a832032279c4ff8a191aae29fc861923b14f2431497e9453151647dca1a914d16be432480e90b72176436c98a8b290f7e378c3e585190f6a142c28d91f318364de4624907b1f923f8c59c8b3f16b6431c7b18fcf1b8e504c7fd94551e12418485890cb21ae42d48f28eab24ea4fdc0bb8e26a16b3d4c90a4f63983649041ce8b55242a3d8c85a8bd91ab13f8e3e587b9007a4f647708fcf1a3209847f14d238a1e1ee428c92030f69493e6d2874b22d1411e83d9046a23736bc28c911aa2a71ee49ec91529acb461ca0d4f2d8f7240549ec817f1e593b0e9c3907b1d85358e3dd907b1ac639ec6b28833249e1f546918f9126ba360c82a54a5a94a494a7f6c7c10a9a18bc8a74d23a0f6348c9c38ec2a49f35946b1907b1bce42146918f3307be46926b2cd650f7241ec6b18d531a4639ec3e5924f1fda3afc9ae4fed8faa1f243549369270e3b0a927cd650f7241ec6b18d530f923cc43e087cb1cf61aa46d2924f26ee4fe43df8fed0f7a1efc6b287b91e621f04691907b1ac6179c9b187d51bce421484c8f0d2349348e6b287b914e241ec79887c124fa465455889f71ac60f343de87bb144e31249788d2326ea2f6467c90dd19de429c6f38f0727f233fc84282fd06061efc6d88caf05e20f9c70487cb16ca44bc28c851b1f7e4aa4a56940aa14f35943dc8f31156229c451389f70f8249f48ca8e570f764bc450e8f1514fa33e478592fd19de358c83d83cd1892348c9ba90dd17b24b6472a9441150242dc861923b2176354c3e48dcf0f7a2ce473d87d518f64d8c85187bf23e2429c4f387cb16ca27fc6d286a91e6e47dca1a914d249e37dc944930d23fe162c7058e8d25b937de6a987c90d524dd473d91b126524d7c6fb93891ccd493e3e59355249d4e266fd93751aa61f248ae90851d7e06042508f85271202da677cd631aca41ec3dc83cd0f763124691937521ba33e45ec92d91e622ac453889f70f8249f48ca8a271aa61f246e787bd1cf633bc6788ec713ce27fc8fb943524961f2c5b286a91e6e043ca028bcb179a3c1c17787d526c63e443df82fd022e37dc8cc803524f55016513927d232a395c3dd92f1143a3c5453e8ec713ce27fc50c8d5714f2431497e8b2f28822a04861923b28a6395485b90bb16721f24a02858b2511437660d92f31bce421418183e907ca409460890dc99f31eec6b287b91e621f046b18a8b15124d8c67c524b9a464dd483d83cd249609247c882fca49735943dc8f31156229c44fb87c124fa465472b8a2728822a043dd92f1143a3c5453e90c324763b1c4f389ff1432355c53c90c525fa348c96c93751caa42dc85d907b1ac6354c3e48dcf18921ef41e68b6724961f549b187bf15163e4482787bb1e62)) (q (ReplayFast.packedGroup 6 0x17ec2a791111a5a1dec624925325e54d369fa8f31156229c493f8a270f7649f48ca8e0d241a27dc896907b1aa6306c745934d22863ba49668f051fe61efc54591f127f2279c3ea89ff23ee50d4a188c4924293e6ea2a8f9b219550c659c8a71144e1eec97890af150249f48ca8e57143a3c5453e90c324764b643e48dcf0a9a154c8258b31168e3fcc5458f0b25fa2cb45a18b5f1caa42dc85d90db0a9e49bc5ec87bd28622f2c5e686f32596107c7c884a1221e423464c8d2c9e0b4fd43dd8e0d225a41ec6a987c9259a49bc745934d22863ba49ba8d630ac615ac79092550faa3e44a475255a0f6379c92a9084a59b383489693f51d1649fc9a6914317b2483451387bb0f7a3cc483d8d631c724b34a0d87bf15164fe45588a7125e242bc540927d232a27dc72b8a1d1e2a29f4861923b1e164bf4a2991f113ce27fc8fb9435229a2d7c72a90b72176436c3ea8ee71dd2354c59c87c918923c849798f8122c616949298ddb26aa4f2a966cee90b5e4b348b1534d97b24dd4896907b27ea354c3e487bb1c1a373c3de8e8b269a4ce49758f05288a38e4285851b21f643ac69687d51bce42149db8ecb270e162c6628f3f200943ae93f87bb0f7a4fd47988ab114e2395451392f1215e2a0485b927d232a383490689f71cae287478a8a7d218648ec85d912d20f6354c59c87c91d16506c3df8a8b23e24fe478589e70faa4bf44ff945323ee312486d943525e645345af92531bb643ac3e582d1279543ee93f87bb0f7a383490693f5225a3a2c4fb94451c72146483d8d530f924bac99c934d17b23cc45588a711caa289c97890af150242dc93e91951cae287478a8a7d218648ec85d8b3916462cc45a390db21f6506c3df8a8b23e24fe478589e70faa4bf44ff8b2d23ee2d0ca1a8b5f16522cfc5ad8e6d1cd2435c86590b120c23c24a2a8ffb264e312497994a522f139a660d8e691892485287dc7bb0a36142c9ba87c920f634b42d987d51bce457484291bb1d7e42649db90fb1d9612447868e66a88b3c14896907b1aa61f2497592d926ea1eec6e785fb24de511477d90fb1f2246ea77dc54d0bf64d343de8ff51e7e146c77d877b2221511696c87c91b9e126420f90270ac6511293fd12d20f64fd46a987c91d16383493f8ee905a2445c3e592d92012519c9c391430f764ce497593a920fe4014761854d288a3cfc937841f268949fe896907b1ac63b6a9fac7bb27ea38343dc920d1d8649fc2fd8ebaa4ff483483d912d1ac6450c7748edaa41b44b490687bd0f7617c473790e124fe1efc9fc87d51a5a366c7b34e0998361ef470493630a16409490990a2a25b461c8968eb3250635943df8ccb18924bcc3dc8f3115622a2c53889f724fa46548f889e713fe395c50f8e6514fa3c2c97e87bb25e251ac5408ec52476289c8fb94351caa3c6c85d900720f64c1c88787b51c1a00dc7ad8b391f2248a69ac87cb229a2f64a108e9f21da48a2896c7bb0f7a4a0c6b287bf19963acc8968c4925e60f2c5388a8b13ee49f48ca87b923e2279c4ff8f31144e47dca1a8ab11caa3c6c72b92f128d62a04762923b2176287c7328a7d1e164bf4803907b279714643da87b9006e1f2c8a68f9126b22f64a108e9f279643b459c9229816e01dc7c29229199e47d2759d2831aca1efc665912d18924bcc63d90a307961ee47988ab1151629c44fb927d232a47c44f389ff1cae287c7328a7d1e164bf43dd8a2723ee50d4597914d25e251ac5408ec52476514c72a8f1b21761f543de8eb3200e41ec8c38da50e962f647fe93bf265250f486590b120c23c24a2a90d51bca443c28d8e8d190e3de49ec929aa21f1ef480b910f222238e424f900a9ffb1ef46d292f318f6428c3ea90170f721f247fe90152132480c28c930523ae3e9471c85fb0be617f49ba92112775480e3de87c91ffa2f643dc90170f6a480c01e8b65261a2d445a7915326f246f475b92f7270e3cb28a9c7b924062d943e4803d1ffa4f6459d874b1b4a1ef460d91531dc24e1c66892a9295a04847e78eb729023b7c11d851b26d2470ca0e512da50635943df87bb19961f543de9017230e3b0c2aa912d270e37cc982911126f23a342b58d91190e1f243da87b920f64f6401e8ee1202a05fc8d24d918f76461c76187bd202e37cc8888555144e49f49788d651ac61f2c1688d911a4537ce3dd92830f723b0c6b287bf19961f543de901720f616942fd85f30bfa37cc9ba8fe11ffa405484c93bb24224f8c3e552119b4a450c774935525d93f8689693870f763b0c2a78d650f7e332c3ea87bd0f923f84908874b190d3f863dd91871d861f246b287bd1be6155493e8a2725e2358c3e582d11b221ef480b849f221d36466c88e8c9be71eec8c38ec30bf61ef480b907b23ae3e348ab8f490f6a38342b68ee91eb61f249378df323493d6e6b18f5aa25b41ec9905283a30e43843dd4ccba30e332c87087ba999747949fb87bd202e3594803918724fa41ec6b187b90f76289c9788ccb250644b47618fe126ea155480a8de71f624eac3e48e7d266e04d47148e27222232347468fdf28323642665c7b91e622ac46b28a8b14e249f48ca89f71cae41ec8f28a2728822a04762923b0f764bc450e8f1514fa3c2c97e945323e2279c4ff91f7286a45345af8c4919961ef480b900707960efc71493f721be3acc7e78117243e) (ReplayFast.packedGroup 6 0x28a49788e049ac717949b952bf8f6a144495f5255a6b24952896d12d0f7533269ac8cc8a25b44b43e08f310f723b748d293bd0f7e17ac83d935aa25b41ec8968d631fe64dd496c87bd0f76354c7378eef0be248348708ebb0f7e45747498ea31d2241942d28ee727f23afc7b987c91f661f542178c991a59354e96c8edd156229c472a8a270f764bc48578a81216e1ef47f9937520f644b493e91950f7227dc6a98e570f922ce450e8f1514fa430c91d90bb20121d243a587431892345c3e58b6726123e041e1925513ce43743ea89ff26c62a2c78591f725fa50d4a29914d21b62d7c8648eb51b264c546968b29167e2d6c8638f531ec6435c86a8f9a9d6b1eec43187430e923e5c75a8e8d1dca168c96d9162a01344b48048ebf26b94026896907b0f72354c3e487bb1fe6402484f8e0d1d96162c8318ee905a20b0c1668e9122861f2c96f9339288a4bac354900522d643cc6ee8f3f26f2392c6e19345008a3742831d07b25b21eec7f993751d96399c831912d1dba358c9e594510f761f549b18a8b14e2289c4fb927d232a1ee43df91f113ce27fc8fb94351aa62ac46248f2125e63e047bf856528613dfe7bf916aa8a31ee496c87bb225a3fcc9ba8ecb27961f5483d8e6720c6162c6a987c90f7a3b748048d630a36158c285945126ee34b47908f81254245847d9940d09363d829e5d07b1ac649547905451a5b21eec83d8ff326ea399c8319387144e3b748968d630f9651446f38cc5210951463de87b9156229c472a92f1215e2a0485b927d232a27dc72b8a1d1e2a29f4861923b2176354c59c87c917b21f549b187bf15163b9c8f88f0b13ce4bf44ff945323ee436ca1a914d16be312479092f31f024a84a288a7113ee46543dc91f113ce27fc8fb94351562395c50e8f1514fa3c2c97e8e55215e2a0485b90c3247642ec9e54ecba25a41ec3dc8d530f923fcc9ba8ecb28ce1f549b48f912375519e7f9937520f644b46b192551e413b2e3dc87bb1fe6427c7748e912286511476552d99fe6402496c909f20f644b46b19467270e1ef49d48e350f72354c3e487bb1d86155493794611b9a146c7468ff52772107c76d8ee905a2450c7ea87ca9db741ec76d5461a0f63a4476d4e35a7521ef483d8ff328ce4e1c8968d631dde17c48ae8ebf028a1eec2878e3528c237329d4d07b225a4ea27ead2eb26894ea69d487ba9fe71eec3de8ff30faa3f549b187be9fab405c7f987d520f644b47ea90e10a1e39ac8ae8ebf26b24cd27eacd63202e3f547a487cb0f7244b467a87b51dee3e347f987d520f6354c3e4939524123ba4706923f0aca15b493793691ee63d948838f2119ca34646e1934125f548fe51390171faa3e3491f8cf51e923fcc3ea9363151644b483d87b91aa62ce43e491f11e6227dc9ca92091dd2358c5b38ab114e24bc493e91951cae51ac5408ec5247628744f389ff1cca29f478592fd28a647dca1a914d16be43243da87cb1caa3c6c85d90db1b9e306c3ea8c491e424bcc7c093e922c218c48258b29167e2d6c65f90b521ae432c85890611e1251547fd93271b863e4469e4fd59fe631249798bd90f723cc45588a7125e249f48ca89f71cae51ac5408ff30faa4d8c5458ec5247628748f889e713fe399453e8f0b25fa514c51391f7286a45345af92091faa395478d90bb21b644b483d8d5316721f2477390171dd2494c88852099fe61f5483d912d24121ed43de901727564d8c3df91171bf64a3288bd1171b4a1f2c9af821722094a369468ff30f7a405c9d5911722ae3bf476e8d6320ca2ce43e48ed3254648fc6d292091fda166c3df8a8b24514a363de90171fe61f5483d912d21c2143c7359359251a4cd2914cff30f7a405c9d591171dfa3b745588a711caa4bc451390af150242dc762923b2176358c8328da524121ed483d927d232a1ee44fb91f11cae279c50e89ff1e2a47dc53e94351e164bf462492f316723e4401b92289fdb2ac45388e5525e2289c8578a81216e1ed43ea907b225a49f48ca8d631d761ee44fb8e5726c628743df8a8b1e2a47c47628a7d13ce48ec78589ff21764bf48fb9453286a436c8a68b5f18923c849798f811fda412c5948b3f197e3e449ac80371f0a362a77ed07b225a358c76d4ff3a25a4fe43df8ff320f644b46f38cff22ba4fe454487bf1c1a1ef480b850f0a321ee477e9489222e455c6d287cb225a405c9d591af1ce952268968d6320f6405c9d59489156229c4978850f13ee146c3dc93611aa62ce43e4851928363c1c6b98c491e42289c704839d1b8e504c5ec8e489c1b41ec8968e0d27ea3cc46a98e8b0f921ef43dd8dcf269a445c9d78f8d25d649fc9fc8de70f7e45748428ff30b36506c2f38ebf2132146428d8d73282a38dc83390630bee18a43bf9359211a399c79f91ab249e387293fcbd927ea3cc45588a7124fe289c3dd92f1215e2a0493e91951c1a48344fb8e57143a3c5453e90c324761f549b18a8b1e164bf4a2987bf23e2279c4ff91f7286a45345af8e55216e42ec86d912d1d164d347c68d85275e306c3de907b1aa62ce43e4911124a6312490a5253956229c497890af150249f48ca89f71cae287478a8a7d218648ec78592fd28a647c44f389ff23ee50d48a68b5f1caa42dc85d90db1f1a4ce46c291171aa62ce43e492531bb64d549e551118faa4ce43dd87bd1c72))) (q (q (ReplayFast.packedGroup 6 0x49943dc872f0faa4d6465b8ea9200e4ac499a87baa00f49943dc8cb71d521cbc3e9900720be1ed498f93cca0bf417c64b87ca996f4d6493287b91dde32dc6b191871e561f4c3da912d1ee232d47c451879ac643049ac92650f721cbc77787d5230e42149598cb50f6a4c7c6f093350f7532d665b8cb501023e0c0588ea5030244bc3dd9387223d4ace89687d29ac7430493287b91dde32d43df8d630f6a0204959918726ba421467f8e310fa60e1c780919f042608748c252b3a4ca4acc3dc53cda18249943dc87d526b24f343dd5373a0224dca860d0c10f6a43848c38f91270e439470b9017256245c49ae8df5231143968709187201e43943df8fff0fa64c843dc901120521eea7c8d00f1f224d648974f919f2247943df8fff0f764c5ca0d87b8a62f4c5c8144f91a1c2461c80790c10f6a385c80b906f26b23e448729189225e3a74973908b2692421401c83e70f72426466287c906060bfc9c587cb24e21eeaa0dd3210fa5438687092650f71438687087bf283644cc3dd538b8f7e40447ff938b20ce39fa870ceef21821ed43dd90e126b23dc43e993f726b2403c7878f88a1834c7c86087b91e4a37843df91e5286e4fdc92b9375225e4e1c3dd911b1b5e3bbc8739187252e3ddc2fd808922861f4c8038fdea4af43043dc8f250f7e378498f8eef21ce461c7959297262e4e1c92b87baa1834c843e94d639ac61ef2806ca712019446e88d87bca79b4f343de5335a66a1ef264bcc970f79447e88f87bc9eef3ddc3de4d959b2a1ef272ace55218141663de8a7120b1516e538945a9cff39fc3de513994e244e29a4d3490f79528e53894a29ecf3d9c3de5317a62e1ef292cd2590f79422e84587bc9e773cec3de4eed9dda1ef27ffc59b0f79378628a87bca0df41bc3de5017a02e1ef298fd31f0f7945c62db87bca56316d43de4d2d94e229f28f8ca7115014eee28787bca02317943de4ea990be1ef2932c7d326434c849328ea9230e40449dd90e50fa94eee7c887bd264249947549187225a421480887bb1dba1f049dd91f11c72153c6968d9d25624d648b88de103024cb47b88ffea3e3395453893211dba2ac43e0927d232a40448f889e7225a25249398e01257a3b144fb9455217229e451387bb25e23c24830905721a650d47f492fd1d52461c93290a9215e2a0485b8e57143a3c5453e90c3247642ec6d78da50f6a1f2c5b3905f1f22439c7cf8dc32362488489350119f2239543de8a711d52461c9909265225a42143dd8edd25623b144fb90111b1a36943e58daf0f6a417c01b93bb0f821efc2cd8ab1144e4bc493e91951cae287478a8a7d15123c2c97e90af150242dc861923b217625249ac917123fa409c8fc89ff23ee50d4a104d8d9f224d643de87bb0f824eec71c854f1a5a1d246c693f31cce461c8428cff14e21ef43dd87c1277638e42a78d2d1892306c1f5921521321f248dd87491b1a4fcc2ca87bf0b3618aca54877b247a3674937854d1512289c896894921e64ce45ec83032582467465689dd1cee2f346d4879f1f394eee3de851b0a1634b299cc7bd2672153c3018d2d277636743bd90f325d940469908ea9230e1f5480883c324a940463de932120221efc3ea8d4b1dba1f042cd9027208a4994754918726b24ac43e48f91237642143dd8d171b9a4e1c73383e7193e1ed46628ea70605450e8a18ee90605327e99092651d52461c8968f910faa4d6464f80371b694116990926526b21eec6d78da50f6a41143e550118f7a4c849328ea9230e44b49ac8f910faa327c3dd85190f6a00dc6da4ec58f7a44b49908edd0f821eec2878ec50f7e166c79285e50f6a3cec01b91889d8b1ef499092651d524ac43e4872f0f76143c76287d51f224d648b893349d8b3aa48c3932124ca439292bcdaf24ad3aa672a8a7126423b74558912d0f761f048998a8b25e249f48ca87bf23e23aa450e89e7129249cc70092bd1cca29f478592fd144e47dca1a90af150242dc762923b217640449328f9126b23c447e3901b210a051ca108cc69f8f395453887bd183644b47c8932124ca3c443e58edd0f8240448b892970b461eec28793591f8e14fc2a08ab1144e4bc48578a8122662a2c762923b24fa46543df91f11d5228744f3894924e6380495e8e6514fa3c2c97e945323ee50d48a68b5f216e42ec86d8a191aae29e477392bb21324fdc3ea93431f2e2f64a108cc918921d549e88fc50f922ce43da92ab0cca4afa788c7bd225a325c80852bb8f7a4aec78853218f764c848918e7b0fa644b479887c1201e4e747e59359230e40448998eef02861efc9b78cc6a0bf401c82f8e5ca247403c3dd912326b24fc2891d359224544ce3de859b202244cc94b52b1a30e4ac2891d32122461f546bd912d0fa535ee3de8d7b0f6a3f4c3e987bd0f7635ec3da8f3105a21f047098d2d202240ec99e948e9fa73f4c89687d29fa73f4c01b87c90e524da47b98f912631448e3de91231af61ed499091e50f7e379c822c7bd0bce00dc7c89189208a3a7a6f3c7bd22464c846f391711d3e38841f191871e654c863de87cb0f7636949909387192e1d2c6a28dcd0a3647048089359230e16cc696900f1f221f5489190850f7a48747d587c0a38344b43e953218fa63f2e7e593209cab29c472a52bda57a47043df4d638a2a4c7c6b1500da4fa4654861900d1502) (ReplayFast.packedGroup 3 0x1ed47778f71284243b2860d0c124ca1ee44fa927d232a395c4a48fff24e6380472792bd143e3994696900d1e762ac491d87bb25e2289ca51945b1c82514c8699435229a2d7c64b8b6721921f2c2c78c1b165e51048f88e552176436c9dd8cb718f61f547b38e391b7231243a4854f2612496485192f315162f6466494211dde416459c90ed26924ca489c8f71265a4ae279dcfff277a1f4c76e91a49fff49943dc87bf1ffe40443dd93bb1e764dcc87a87d2a6e7430493287b90f7e4eec9b9906f22661f5431590111ffe52a46bf8eed248e14a42928787237e3a6c81e8d9d1b2a486c6bc8d7d1d4a44f265bd00f2182)) (q (ReplayFast.packedGroup 2 0x1ee480787d31dba46949de87bf20224d6c3dd53598f821f4c9ac87c9201e49943dc8cc9192e1f2a9acd35924fa44b43e9527d8fa649943dc8c970f7627d493e91951cae25247ff92731c02393c95e8a1f1cca34b48068f3b156248ec9788a272946516c72090d3286a51048f88e55217632dc83d90c11b5e) (ReplayFast.packedGroup 0 0x26b24c843e95359a6b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1102000100000000100000000000000000010002000000000110100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1102000100000000100000000000000000010002000000000110100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1102000100000000100000000000000000010002000000000110100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 52, 56, 97, 112, 188, 224, 241, 248, 252] 0x1102000100000000100000000000000000010002000000000110100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
