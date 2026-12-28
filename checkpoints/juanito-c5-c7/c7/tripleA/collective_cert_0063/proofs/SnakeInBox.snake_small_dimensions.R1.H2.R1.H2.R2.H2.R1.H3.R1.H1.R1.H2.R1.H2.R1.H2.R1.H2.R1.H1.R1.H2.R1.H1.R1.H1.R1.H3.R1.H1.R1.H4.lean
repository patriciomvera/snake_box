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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1722d44c895)) (.fork (leaf 0x13a25442815) (leaf 0x1578fe))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xffdf825e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd75a7248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbed7623a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1368bc)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12a824)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x150e9a28c)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xb3d60234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1338b6)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xdfdb836e)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x121892)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12263d272)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf5de4258)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x15222442809) (leaf 0x16c6d129c)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 45 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 1 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23a46c8c9)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106605262)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdbdb024a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x13365f27c)) (leaf 0x2023e4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc4d82302)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1388c0)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf15db256)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x14a25444885) (leaf 0x15e6b5294)) (leaf 0xd212414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb9d6c2d6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x110e1a268)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x145e84286)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd2d9e244)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x128e4a276)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xfa5ed25c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x153876)) (leaf 0x1021fc3085f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 66 [68, 74, 82] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 27 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023c4608b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd95ab354)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13065927a)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc1d7c23c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1378be)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xeedd63aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1488e0)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11b806)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xc214424811) (leaf 0x10de14266)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe25bd24e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x142854)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x122894)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x125643274)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xf7de83ce)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x173ee02a0)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 5 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 47 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xb0d5a2b2)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12681c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x120890)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11f637270)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xf3de0258)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1656c3298)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbc571238)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x113e2026a)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x129822)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1458da)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd4da2342)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13c848)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x1558fa)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2644b893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1015fb260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd85a9350)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13d8ca)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc0d7a2f2)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc216424819) (leaf 0x117e2826c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xecdd23a2)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x153ea028e)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xb55632c4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x10ce12266)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xe0dba372)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x13be704de)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xce595242)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13a8c4)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf6de625a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19226444809) (leaf 0x16fed829e)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 46 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2023fc7c8f7)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0xda14426845) (leaf 0x108609264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13466127c)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc758730c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e635270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd3b8)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x161ebc296)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbad6e238)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1358ba)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe75c7250)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x148e8a288)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd3da0246)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x129e4c276)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xfb5ef3dc)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x13225449885) (leaf 0x154878)) (leaf 0x1021f43c875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 3 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 10 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x2023e4608b9)) (.fork (leaf 0x1b22844c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x104e02262)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x12589a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13165b27a)) (leaf 0x2023e47b8b9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc3d8023c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11b62f26e)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf05d9256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x15aeae55a)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb8569236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x134838)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe45c124e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x142e7e284)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd1d9c244)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13b846)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf8dea3d2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1776e72a2)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(finish h)⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10a60d418)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xdedb636a)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x137e6827e)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xcad8e240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x139842)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf4de2258)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x19226444887) (leaf 0x168eca29a)) (leaf 0xc216410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbdd742e6)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x114e2226a)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe9dcc252)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14685c)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd5da4346)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12c6514a0)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfddf425e)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0x1568fc)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 13 3 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822e450899)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x158880))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x130830)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd7da834e)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbfd7823a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x116e2626c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xec5d1254)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1478de)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb45612c0)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10c611266)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe05b9370)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13b66f280)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcd593242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12363f272)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12d82a)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x14f86e)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 11 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 46 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023e4788e9)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x107607262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdc5b124a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x10c16d) (leaf 0x133e6027c)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc6585308)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11de34270)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14b866)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x11c808)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x111e1c268)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x144858)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x123816)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc217428821) (leaf 0x12964b276)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xfadee3da)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x17def42a6)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1b22644b895) (leaf 0x2bd))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x131832)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd9dac356)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x130e5a27a)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc2d7e23c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11a62d26e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1576a7290)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb7567236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe35bf24e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x141e7c284)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd0d9a244)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x126645274)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf85e93d0)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x151872)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 11 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xb1d5c2b6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x109e0c416)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xde5b524c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x136e6627e)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc9d8c240)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11fe38270)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf45e1258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x14d86a)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xbcd722e2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11462126a)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe8dca252)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14ce9228a)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd55a3344)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12be50278)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12f82e)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1857032aa)) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 44 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 35 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd8daa352)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12fe5827a)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11e80c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x118e2a26c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xeddd4254)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1546a128e)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb65652c8)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10d613266)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x12789e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13ee764ea)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xcf597242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x124e42274)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf75e73cc)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x150870)) (leaf 0xfa1ec1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 46 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 40 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x119882)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x108e0a412)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdd5b324a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc8589310)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11ee36270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12c8a8)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x14c868)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbbd70238)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11361f26a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe7dc8250)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x149e8c288)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd45a1340)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12a64d276)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xfbdf03de)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x181efc2a8)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 43 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1a2334648c5)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x105603404)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xdb5af24a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e84c)) (leaf 0x1f23dc748b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc458123c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11c63126e)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14621441803) (leaf 0x14a864)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb8d6a2d2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10fe18268)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1288a0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1438d6)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd259d244)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x128649276)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12e82c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x17a6ed2a4)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 2 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11a804)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ae0e41a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b736c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x140850)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xcbd90240)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12163b272)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xf55e3258)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x13222442809) (leaf 0x14e86c)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11d88a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11562326a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xeadce252)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x14fe9828c)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd65a5348)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xda19431825) (leaf 0x12ce524a2)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfedf625e)) (leaf 0x1151cb)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x188f0a612)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 28 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1722dc4c897)) (.fork (leaf 0x1aa2d44e895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1005f925e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xd7da8248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12de54278)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbf57723a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11662526c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12a8a4)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14785e)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb4561234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10be10266)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe05b924c)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xccd92242)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122e3e272)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf5de43c6)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x16ced229c)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 29 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 19 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1e23b4688cd)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x106e06262)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdbdb035e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x10316d) (leaf 0x13365f4bc)) (leaf 0x2023e46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc5d84306)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11d633270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf15db3b4)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x15eeb6294)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xba56d2d8)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11161b268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe5dc4386)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x146685286)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd2d9e33a)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x128e4a492)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xfadee25c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x1538f6)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 34 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1422644b895) (leaf 0x2bb))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x103e00260)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1306594b0)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc257d23c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119e2c26e)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12b826)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x156ea6290)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x11b886)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x10de14426)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1428d4)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd0599244)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x125e44274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf85e925a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x173ee05be)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb155b2b4)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x109e0c264)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x12689c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc958b240)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11f63746c)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf3de03be)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x165ec4298)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbc5712e0)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x113e2043e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1298a2)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14c69128a)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd55a3246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13c8c8)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xfcdf225c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa)) (leaf 0x15a29446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1722dc548a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f65727a)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc157b2f4)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11862926c)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xed5d3254)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x153ea053e)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb5d642c6)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10ce12422)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x12781e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13e6754e8)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xced96242)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x124641274)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf75e725a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1706d929e)) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 46 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x119802)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x108e0a264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc7d8830e)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e635468)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c828)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1626bd296)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbb56f238)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x112e1e26a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe75c738c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x14968b288)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xd45a1246)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x129e4c496)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xfbdf025c)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8)) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 3 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3ec5f8bb)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105603262)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xdadae24a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13165b4b4)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc3d802fe)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11be3026e)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf05d93b0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x15b6af55c)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb85692d0)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10f617268)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x128820)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x143856)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd1d9c336)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13b8c6)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf95eb3d4)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1528f4)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 2 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb355f2bc)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ae0e264)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdf5b724c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13866927e)) (leaf 0x3f43f87e0fb1e43a86d07a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcb58f240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x120e3a272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf4de23c2)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1696cb29a)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11d80a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x114e22442)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xea5cd252)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1468dc)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd65a5246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12ce52278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfe5f525e)) (leaf 0x3943a86d0ce1963084504a)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 38 7 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 28 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 22 3 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23645c899)) (.fork (leaf 0x10e195) (leaf 0x158900))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1308b0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13d84a)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc057923a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11762726c)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xecdd2254)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15369f28e)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb4d622c2)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10c611420)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xe0dba24c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13be70280)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xcdd94242)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13a844)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12d8aa)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14f8ee)) (leaf 0xfa1d41e835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x2023fc788ef)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1328b4)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdc5b1360)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x133e604be)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc6d8630a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11de34466)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc3b6)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14b8e6)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x11c888)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13583a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe6dc6250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x104a07) (leaf 0x1448d8)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x123896)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12964b494)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xfb5ef25c)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x17e6f52a6)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1422644b889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1318b2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12581a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x130e5a4b2)) (leaf 0x2023e47b8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc357f2fc)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11ae2e26e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x157ea8290)) (leaf 0x3a05406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xb7d68236)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x104151) (leaf 0x10e615428)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe3dc024e)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14267d284)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd159b244)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x126e46274)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf8dea25a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x176ee62a2)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xb255d2b8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10a60d264)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdedb624c)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13766727e)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xca58d240)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11fe3846e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf45e13c0)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x19222443885) (leaf 0x14d8ea)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xbd5732e4)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x114621440)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe95cb252)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x14d69328a)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd5da4246)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12c651278)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x15687c)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 13 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 19 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 44 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23b4588ad)) (.fork (leaf 0x16e25c49817) (leaf 0x2b7))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12fe584ae)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11e88c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13783e)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xee5d5254)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1546a1540)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb6d662ca)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10d613424)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe1dbc24e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13f6774ec)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x122814)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x124e42482)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x1736df2a0)) (leaf 0x1021fc2083f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 40 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb0559232)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10960b264)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdd5b3364)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x120810)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ee3646a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf35df258)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14c8e8)) (leaf 0x3a06c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbbd702de)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11361f43c)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe7dc838e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14585a)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd4da2246)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12a64d498)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xfc5f125c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x15587a)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 44 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1e23a4688c9)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04262)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdb5af35c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13e8cc)) (leaf 0x1f23dc6c8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc4581300)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x138840)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf0dda3b2)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14a8e4)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb956b2d4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x110619268)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xe55c3250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x145683286)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd259d338)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x128649490)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12e8ac)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x17aeee2a4)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 34 3 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x11a884)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x133836)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xdfdb824c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1408d0)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x121812)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121e3c272)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf55e33c4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x14e8ec)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbe57523a)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x115623444)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xeb5cf252)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x15069928c)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x124898)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12d653278)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xff5f725e)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x15787e)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 19 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 45 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d926bec05d0ebe0f543b24d799af635e44bf4d7b92e235244b94d799af235dc6b9896d12b636046bd890f11ee23e447288d90152233a6bdcd711af235ac6b78d3f1ae6308c4b68d8112de255c6bf8943125235ec44a88a71afa22dc46388da9b0325744ad87bb11fd35fe4ae895b12621f044994d7d9ad635bc69f8c2312ba256c494892b122e246448588f51af6225445388b7118e235c46788d101a6110c3b04d7b9232245c4ae895b111a223c06a84450ec135e66b88d7912b135c64a58d41129935e66bc8d731aee251c4a48931126635c446c88f9183a24a46bac9170f7e246260ecc1d121d35c64998931119e1ed44684d779ae635dc46f4d739ae6308c4644d739ae634fc45c4d739ade35cc4544d799ad635e26b7cd6b1ade225a6b5cd6b1a7a220a6b5cd6b1ada359c436886f10ca219c42b8843107a1e5441f4d799af235bc6b98d77184634fc4978c1d121e24b448c8917112e22a445c88c911be23e446c88db119e234446388b7114e2254446888f01b211243b04c1d9aee35ac69e8d6f1ae634fc6118caf183a35a446e886d11ee220c488889711e622a446c88b9119135de6bb8c23119535de6bb8d3f117535de6b98d77115535ce6b78d73113535be6b78d3d110935be6b58d6f10e535ae6b68d6b10b135b64288d3b10a535a66b488fe9af335e46118d3f1aee35cc69e8d6f1226245447f8caf11ee307446e88cb117622ac44d888510e235a6432879f10cd307647f88cf0f662342657c8ff11ca1edc4734d799af235cc6bb8c231a7e34f46b588fb11fa23944738caf110a226c45588bb1196237446f88cf119222e445488971106307442c886d0156219260ec851183a214a657cd6f1ad621c4439886710b232bc4294d799af2308c69f8d771ae634f46b78d6b1ace238447188cf119622ec455889911362234442887110e6219442d801b107a210a6b9cd3d1ae6221a69ec87b1a7a21f26bccc231af22332611c8bf1a8e23026bccd3f1af222f269fc8af1a7e22c26bccd771af222b26bbcd771ae6227444f888d110e21ec611887c9af335e46bb88a09af335e46b4888a9af335e46b688789af335e46b888629af335e46ba884e9af3305c60a883a9aef35a46b988889ad335b46b488769adb35c46b688609ae335d46b8884c9aeb305460988389ae735a46b788749ad335b46b4885e9adb35c46b6884a9ae3304c60888369adf35a46b5885c9ad335b46b488489adb304460788349ad735a46b388469ad3303c60688329acf303460588309ac7358c5ec4d6597ae358e3ba8bd49aaf355c5624d619aae2b0a6afcd57158135766ab8abe9ab7355c55e4d599576355e3b68ab89aab00243f3800a9aa700243f2800a9aa300243f1800a9a9f00143ef80069a9b00143ee80069a9700143ed80069a9300243e1800a9a8f00143d880069a8b00043d580029a8700043d480029a8300043d380029a7f00043d280029a7b00043d180029a7700043cd80029a731ddc3b787889a6f1dd43b687869a6b1dbc3bb87849a671db43ba87829a631af40054d2f8d76002a696c6b9001534ae35b800a9a531ad40054d278d66002a692c6b10015348e357800a9a431a2c0054d1f8d12002a68ec6870015346e342800a9a331a0c0054d178d02002a68ac67f0015344e33d800a9a2319e40054d0f8cee002a686c6750015342e339800a9a1319c40054d078cde002a682c00b0cda0022681c00b0cd60022680c00b0cd2002267fc00b0cce002267ec00b0cca002267dc00b0cc6002267cc653000d33de328800699eb193c0034cf38c9a001a678c64b000d33be31a800699db18cc0034ceb8c5e001a674c62d000d339e003862b0009339600386290009338e00386270009338600386250009337e309800299bb14640014cdb8a2e000a66cc5150005335e247800a99ab12340054cd38916002a668c4890015333e243800a999b12140054ccb8906002a664c4810015331e23f800a998b11f40054cc388ce000a660c465000532fe1f18006997b0f840034cbb87be001a65cc3dd000532de1ed8002996b0f340014cb3876a000a658c3b3000532be1d88002995b0c740044cab86360022654c3190011329e18b8008994b0c540044ca386260022650c3090011327e1838008993b0c140044c9b8606002264cc3010011325e17f8008992b0bf40044c9385f60022648c2f90011323e00482f70015323600482f50015322e151800499130a840024c87853e0012642c29d0009320e14d800499030a640024c7f852e001263ec295000931ee149800498f309e40024c7784ee001263ac275000931ce139800498e309c40024c6f84de0012636c26d000931ae135800498d309a40024c6784ce0012632c2650009318e131800498c30014130800698bf001412f800698bb001412e800698b7001412d800698b3001412c800698af090c0004c5584820002629c23f000131460ab8000989f04340044c4d82160022625c109001131260838008988f04140044c4581da0002621c0eb000131060748000987f01d40024c3d80e6001261dc071000930e60378004986f01b40024c3580d60012619c069000930c60338004985f01940024c2d80c60002615c061000130a6000805f0005309e0278000984b01340004c2380960002610c0490001307e0188000983b00bc0004c1b805a) (q (ReplayFast.packedGroup 6 0x3d1675d808f0ebd3c663b0807f018a038278fcf1f1e313ad63b18f2f1d6a13727a1c773046e1e6411e4f418b3e168c3b48f3f82c21d9a79ec09501023cee16582cf1a653ce63b385611006156279bc4ed0ec93cd619b834d1c4939fe1c58e7e9e6703fc798cf171c863bd677a809f016d3cbe3b183c50d5a1372796c0f705760382795c0c3019234ca794c61b0d221bea793c12d024234da792c50b0a0e34ac6fe4f238d963c861bc877a9deb3b7405a87ad1de93c7e0ed85a10ed13c7623982bb1d753c6e0e981dd0ed63c662d287669e2f025c03c80bc9e2b1de43a987030e5d3c4e31c86411a693c463b580f9037607d2787c0cf1cba34ca786c5a70b461d9c09081711ccd3c2e093812b0efd3c262cf85c49e0f1d7c1d787ef074d3bae77587130ecd3c1637c880f0de13c0e75786f10de61a3c780c6c11a713bfe11987729dfb328469b4efb8dee207c3794ef9826e34da77bc4610ec13a6674c87669deb02246994ef39de60d943be4ef38e6e1dec1b087689de31de43528e050e593bbe11a87729dd33ba43c98d949ddb1cb43bc4eeb9c0a0cfc3bc4ee98ebe30c461d80229dcf03943b04ee58ef2191c75e4ee38e4a1de2770ceaf1d3a37ba76dc2cf05d63b6c76fc61f0ee53b7605b879101753b6e12782ea9db306643b34ed7893e1d8a76ac49f0a0d3b4e0d487689da314843b24ecf9afa016c766ce950ee53b2e1dd84dc9d9314842e54ec78efa1d5438285a30ea13b163b9824b1d8708041194ec18ee608d43ec82389d7f1d8422f87f108b93af63bc86a30e493aee06d87609d731274297854c9d6f1d9c29485a90ac13ad601e80b49d6708443b84eb18ec2117c3fd84609d5f1b4c3678d389d5b065c3b34eab8db61b7469c4ea9885a10cc3c04ea78ec239a469a842f08bd384625d8e109d4b14842df4ea38ebe0f442e883a49d4306cc1c68e9f838607e274ec6d70da234e274dc1d3038639ac74cc5290ed13a5e0a587629d2b1d9436485210a0d39d63bd82ab1ce93a4e32382910ee13a460ca87669c8f1a9472387629d1f1d8c260851b09c93a363af87991d1700943af4e839d062d7a740ce8117513a267418b609d0f3a0c5b14e859d022eaa741cb5b1a9a2d72740cba51aa62e9a713c4f31c4d39fe16582a705dd39f60e587670396070c0e987690a52157a71ace3516e539ee71a8b749cf338d45bb4e7797060b5c5c24e7586aa0de2739c4311cba38ac6a68d329ce3167c2e34e6f87161df2736c5250ddd39ae2ca87689cd30fbc2018d349ccf06743b34e658cb61dec16287729cc71d9428385111a4a389a730c2190ee1397e0a687629cbb10dc06887689cb71dac23985be9cb31d543ae877b0efa395e1ab83789cab085c3b84e53888234d2728c7650a0e144469286cd1a71393e10a87709c9b16742e34e4b8d921bbc30d8e4985121dc2723c6a50d4e0532722cdd90e4a345c34c8d389c870a1413f8d329c831dac3aa8e3f8b46171a71ec50b0ec938ee3b284f50a1538e626381350ecd38de0b081829c6b2dbc6a78b709c67072c0ff4e318ed603fc0fa4e2f86221aac3b14e2d8e561de2691c6f10dde346c6918d389c57195c32c8d349c531d3c3be4e2789da34e2712c72910521c92711c05700a21dfa633cc2f1c2e319c1744e199aa21b1470c4cf58efa1d2c67a87509c43327469b4e1f87a2182a70ec63f0c6e34d270dc03d07821d7a70cc5db0cf9385e17582e918ea31ec6994e1580860522709c2ef0fb20baa708c4c51a71383e34b86a11a7138362bd856b0ed607043b34e0b8382076c6cb4e0983ee1f2c0fa4e07875a1d7a702c70f0e0e1d9c1a2877c9c070ba4700c2bb056e1d846ffc3d70ee537f625784971a7137ee01c8df9810e02d26fbc4a3092634e26fac2b905d937ce1ac87370ef937c625887649bdf0e1c3be4ded9aa634da6f5c28304fa34ca6f4c6d30d1e1bda6f3c3850ef9379618883509bc71b2c3b24de18ed603dc2df4ddf81f203ec6eec5bf0ed5376e3ac80f90ed537663bc872b104a1ca26ebcc09183135166a28b3a9bab351459c4dd39a8a2cda6e8cd451669350e6a18a029b9f350c5004dcd9a8627fa6e5cd4313f937266a189fa9b8f350c4fc4d799af226426bdcd7b12f937166bd897a9b8735ec4bc4dc19af625da6dfcd7b12e935c66b889569b7b35c44aa4dbb9ae2254a6dccd7112a136de6b8894e9aef35dc4a24db59aee250a6b9cd73124d36ce6b989249adf35bc4784db19ade23ba6c4cd8911a936be6c488d29847308c4624dad9846230a69fcd3f116936ae69f88b29ad735ac4524d839b06224a6d4cd83112134f669e88809b4f34f443f4d6d9ada215a6d2cd6d10a9359e6b388449b47359c4214da1981620ba6cfc7770e7536763b785fa9b371ddc29b4d998ebe00843c580229b2f171c3b54d9580561d7a6c9c19b0ecd36460a887629b1f1dac0dd81f898d30ba463482ec9b1b12fc2648d38983b1dc4100824b042135165988d451665350e4fa8d4313ed35de6b9892b1aee30726c5c0a101461d9c69984111b0b352c69a4d739ade35cc6c24d779ae635dc47c4d6f9b1235bc46b4d739ade35cc46d4d89919e23446c3c0850ec21004045875e9b0b23d4485890d195e23ba6b7cd6f1846231a6b7cd6f1a7e22da6b7cd6b1ade229a6b5cd831ad622526c1c88d111e35f66be876107b2) (ReplayFast.packedGroup 6 0x43061c1877ca17f06943b450bd87121df285dc6110ee542e62fb8770a16f354433e50b5874e1d7a859c1fd0ed542c60fd876aa15f13943b14e259c4a1de2856c7290ef142ae0fa876aa15307e43b550a789be1d8a852c4e70ec5428e26e8762a14313843b1509f8a221d9284ec45d0ec1426e22c8760a1330ebc3af509787561d7a84ac0df0ec1424e2718762a12303843b0508f81c61d82846c2370ee5422e11d8772a11303743b0508780521d7a842c0210ebd420e2f98770a10317c43b850739a5641ca83fc24f04961bbc34d8770a0fb059c29a8766a0f71de437e86991dd941e604c807b0175337666e86d50f0141de30587729be7021c01d80b49de73bcc6f98768a0eb025c04f8d329a97352c31850739a3e3fda775c7630ad238442724e059c0a3baa838cd53061535b66b6886a9fb73f6c504506f9fb6282a836cfdb141941ae52c8a5ca0d3296452f506794b2296a832ca811509418e5408a86a0c32a045414fd99fb22a5282fcfd9152d41767ec8a929faf3f5c5aa4fd59faa2df27e9cfd317413f467e88bb09f9f3f3c5dc4fa39f462f727d2cfa517c93eb67d68bf2a0b73f6c50750599fb6284282bca5914c1415652c8a62a0a72964532505195022a22827ca81151541365408a8ca0973f6454c50499fb22a6a823cfd716ad41167eb8b58a0873f545bf50419faa2e0281fcfd3174540f67e88bb2a0773f3c5dd50399fb6284a81bcfd9153940d67d68bf49af735ec4c750339f462f7a818cfa517cd35e66bc89a8a05f13dc2778d38a05b044408b8d36a05731e463680baa053172c2e2852703fd381619e8e050ef1409e19383291a6d40962ea86c70cf9408e1cd83990f01408602180450be1406e3b180ad2035407e3b4809f031e407679581a8a037062c0a85019866e0cc439250178ec20abc06480e0a02b0cc419b8724a027188c7fa50119b0e0ff405a80390ebd403e25b849d1a7140363b184df198a1372736c6a51cd9402e3b186a50a4a1372804c7051dd9401e2bd81f49fe31d946c0850b198e3fc2802c2530eca1bbc7a8868f1e493d163b08d7d07a63d12801ceaf1f194006382877c9fff14ac3b34ffd811a34ca7fdc1c1038a1df43b387050e9d3fe626e84e70d2e3fde6668d389feb03fc1744ff39ca21dca7f8cd2b1a713fbe3be83570ed13fb63b284a1079e36027f5c0f3010602d27f4cd7d1b013f9e10087729fcb10bc21a8d349fc712ac70c4fe18ae60fcc25485290a993f7e25484951d5d3f761d4875e9b6b35f41e783d71d8a1d7a6bbc1cd0b5a1d9a6d1c21b043e1dfa6b3c75f00421e340134d818a0e1d926b8c76509da143a69ec7611e3203846c1c0cd1a6536163b0809f012e3dfc07080cd087a36146994d7f9c2215826b4cd69120d35e66bc8d7b9af635fc6b78d89184634fc6b58d831a7a35b443588651ae225a44ad8db1015a23926bfcd7f1ae635c44b48d81120d35fe6b8896b1b7a25a46bf893e9ad335a46578db1121135a66b48d6d10d634f46c18d6b1a7e308c6c48caf11d535b66b68d671b4220b44158da3107a1e3c41f4d719ae235dc6d98919122e36d449887bf12653f6e3b28a070a4628127eccfd90ed23f6c3b58a91038a2a3a7eccfd90efa2a442d58a8e9fb72a4478f8a8e9fb32a4478d8a8e9faf2d446a58b529fab3f543b08b7b057a2de27eacb7b1cca2de27e9cb9d1aa22e7a7e8cbaf1c5e2eb27e7cbb51aaa2eda7d6cfad0ed21dec5f88df317dd3eb65f88ef317dd3e8e7d1877a9f4b2f845f18fa51dd73bac3be4fa59f4a3eb43bc4cb387d234d265accb519661e027e6c5871e5d3f2e7bb876898c71d8406f80db0f5e0ba41768c6918c63f266428d329f8f009c3cb80249f8b38143828de69f8704c4094877e9f832b1c2e98ac89f7f2b6456d85e90bc61e027dec03902913eee24f84dc9f731d846308c5f18b606d47b04fb780723bd27dac76718ea31cc0c94fb38abe1d9a7d8c7650a3a3b527d3c7690b3a3e9a7d7cd4f1a693eb65f0833d17c53eae6008c029f5303140668dea9f3b3e746958d251dbe1bcc7d4876b0ef606cc3b484f30ec93ea629087649f4f14a47354fa597c238145f14fa3866e2f6a7cecd2b1a4a3b7c37981031f3a1d927d0c1ab0ed13e7e61e8d329ef7020c7bd4f9d9a5634bc27985230a421da43b58f9b0ef23ddc0fe4f9b8ed60e5c0fa4f998246047c3bf4f9786621de27cac125026634da76fc24f1dbd3e4e7b6828b1dc53e3e1668f9101263e3a7c8c183066a05946994f8f80fe3d5469982cd1e8d3db61c98f6c9f1b1a9437b4f759eea1df27c5c3810ef93e264c984c713293e1e26187809f0b38bc37b4f838f2e037a7c0c7730c1e20743064f7f85520ad46994f7d85123dee02180b49ef30e943af4f77838607040e2877d0ece3dd63828f6e9ee71a943b14e2f8d4e38bc3bc4f719a7a360a7b7c7510ef93db614382e89ed72b1c2ee8ac89ed317443af4f678ec21da47958f6106be06927b2c16103053d863b08f2b1ec13d8e3b082811e963d86699807f01c13d7e7ad82a705663cec6998f5d84f60baa7adc2ed05d20a0479d4f519ea21bca7acc76902d6030c0d64f578ed23cac699816b03493d5603f80931e753d4e3b08ebb01be024c7954f5184a63bec3b84f4f8812103469a4f4d80b6023c75d4f4b84f60a047954f498c1e1dca7a3c74d0ef9))) (q (ReplayFast.packedGroup 6 0x44b658485f9160d445e5758ae7222e44b289acf3b05dd44ce34791318e023bb2897c68f0e021cc2896caff15f62c54588906f20da2d145a191191b5a2e5481f4fef8b3a168c7f7512b8d1e1bdc894cd1b21b9449e1a9835d1ad71df47e7c59f0ed13e8e01f875e9b8301f40488d329fa33cec6f582ee9d0b2bd45874e8195ea2c2a6accacd15b935765668ae2a0bb41746ae4e839d0635627ead05d1ab141a65159068a0cf28ac8334fdb9fb6286a73cc9b11395417e4d889d09b57261c4cc4dbf930e267a6dbcdb71b7d416682c8dab20be3a0e7418e7b9cf639e47ea8e811d0a3f4481ed03d1b823e8c7e750258d364092796c4731e593e8e6b48fa29adb35b46b54db19ada36c26b7cd6d1add446e6b6911aa0b335b482c4dab9ada36aa82fcd6d20bd3a0e6b68e829cf735b473d4e799ada39e27eacd6d1fa93a066b68e809d0b35b47424fd19ada3f4281ecd6d207937066b68dc09f9f35b47e74fa39ada3e8a7b8cd6d1ee140ce6b690329ad335b46b451258cc217f2891c6e30dc1448637184d0a23f077c192511d86ce0c8a6b9c73d0a7135be6b78d72a23735bc4904db19b62446a7b8cf71123940ce819891c9ad735ac48e511b9ad6248a6b4cd6b1ad140d681a8bfc9a7f40d45fd4d639796358a6d7cbcb1b5d40fe81f8bc2a08b411469f4d899b1234fa88cd0451719351658d8d449b8f2c6c6e351179632371a88acaef1605444e5768b02a09b2bbc5824d579aae2b5a81cd03915ad414e829904ca097414c8254e899d12412a6d0ca25147540ee5128a3c9a87276c6a14d799af2270a6decd79138136ce6d98dbc9ae735cc81d4f719ee2240a6b5cd6b120540ce6b590329b4f2ffc6014da5907a36926d4c83f1b4940c641e9030984720fc8184fd39fa62f02823d047184534fe8238b8e9b5b411c5c44fd79fae2e1a611cfd7171535ae6b588ea9adf35ac6b74f719ad63dc281acbed20693eb65f58fac9ac72f4c6b14daf97a2358a6b2cbcf1ac940fe5cb903ea08b2d248224d89968e41126a2cb2f1a89371e5968d449bab2cac6ea506f965237526e9cb271ba541b65928dd29ba32c8c6e8505b9642374282cd05915bd36ae6d58acea0b336ac5654d57956e355a81ccab51aad35865598d60a0c32ac46b04d5f955e357a7eccaad1abd35765558d5c9ab72aa46ae505fa0be356a6accaa51ab536ae6d58d58a0bf36ac553504d94fe4132825ca7d2099413e53d904ea09329e4827505194ee414281bca7520a1418e5399062a0cb29c48314e839d06419282eca6d20c936ae6d5905c9d0736ac537505394ae414a744ca5520a5415652990549d0f294482a5057949e415a71aca4d20ad41a65259068a0d729248344e7b9cf641aa833ca4520d536ae6d590669cf7291c6d5cdab145139e65168dab9b5628627eacdab1439350e4f98d429b9f27c46e7504393de373a6e6c9ed1b9941064f58dcc9b9727a46e54dc993ce372a740ce811b913f6e4f18dc89b5736ac7ed4e8193ca36ae6d589c89d0b27346d5cdab135d3f464d98dab9b56265a81ec99b1b5736ac4c24dc19b5626226e2c9671b89370e4b28dc29f9f3f3c6e04dbf92c237026d5cdab1b7d3f3e6d589629b7b25046de503b927e36f26ddc93d1b7536e649d8dba9f473e8c6dc4db7926e36e26d5cdab1b6d3e8e49c8dab9b56246a6b4cdab123d35be6b78d689b6336c46b44dab9b562402819c9051b5736ac4744f719b5623b26b6cd6d1ee1375e6028dd69f4b301c6eb4da590563692818c82d1b49358e6b190309acb35947d24d639ac640ca6b2cd651f4540fe81f903a9fa73f4c7e7503fa07e40f27e9cfd31fa140fe81f8e849fa73f4c740503f973640fa7e9cb991fa541168229040a08f411c8214fd79fae3f52822d0451cf1411e8238e7a9faf3f5c71a5045a08a2db2823d04716d53f5e7eb8b68a08b41147435047a08e3a227ebcfd71d0541165a79044a08f2d348234fd796963f5a6accaa31ab141368269036a09f413c8245051a0a2412a831d06320bd41968328fd8a0bb41745359060a0cf290c8334d439a8640e26e7cdcf20b137366e6905a9b97372c8364dc99b9241ba7edcfdb13c2371a6dfc95f1b7d36de49a8db69ad735ac6c44dab9b5636ba6b5cd6b184536ae6d58dac9ad735ac69f4dab9b56228c6d488691b4d36966d28da11081444619b877a9f1f0b447c74f6384f63d8a7fccff90ec5407e0c5901ea04b12cc8124f1d88f63c72796cf2d0ec13c9679287649c8b39143bc4f4587ae3d12808c3f320213fee0e18ffa9e133c243b54f359c5e3cd2726ce4d0ed537966f28778996b361c2024fc79f8e1d7a66cccd9196936562e3876a9d433a843b54e8d9d1a3652887cd4700ed44360d68768a217069c3b451099a92043a883c1930ecd44162cc8768a20717143b551018a1e1d9287fc50d0ec943f62848764a1f7142c3b250f98b921daa87bc5c30ed543d62e0876a9a83350423450f38b1e1da2878c5910ed143be2c98768a1db084c3b850eb8e961df2874c7490ef9439e22f8760a1cb008c3af50e3829e1d8a870c1490ec5437e2ad8766a1bb1c9c3bc50db8e5e1de286cc5970ed1435e2ac8766a1ab158c3b350d38ac21d9a868c55d0ecd433e22d8760a19b353c32a50cb8c1a1dca864cd490921431e6a383e49b1702646c550c59aa61a32861c5f50ee1) (q (ReplayFast.packedGroup 6 0x446481f8b951b5a2d0c8368b1116262c245838af704422b846998adb041e2b628ddcb83170a0b341688d32a37326746df89951b6e153c4738d6ca36f132c69c51b585123dea8d9c7790c6e3c528d8c16702c239aa6d1c09d0136368c83a51af978e409c5e251ad817646a48d5cee50ee146a605d879d0179469e7f287691a6a05842188ed2a34b10e42188d34a3471d8c85787ed214d46866e48a1ea33f092c178519da1661f3c855519b9b5e34fa8cccac704062b2265dc76b1e360e448544cbd997a32ea8cbc0870ebd3e1e2608f86997732ec7d951958982130c75451939a5613ec37c86170f0146463b08f2b2121463e3b38f4f1a6a14cc86a518d8b3e3d043b481db1b25462e27e84f91a71342e6858ee2a31300fc60e51879e361df28c2c9c7205e27128c1c76706be05840c18333066a3c9c7338d93185f30bc63c8d329f6b07c46ee4f478ec23f947584f8f90ca01144334f61978e3a745e24fd1932a04bc4c94ec7814e02946994fc39dbe1bba7c1ce391df144fe8808d71227d3d8e48c80cb122d3b0e7618772988f311c77c50958662425423987610576201423d87790eb23d8c1b487650a423e0c08c833706660cd48af877122aa3f0c3be8ec70d9e1b4c8c0875f011e3aec6be805b0ee61b2487d8ff1198e3424722828f1fa13b1e3be876105763bcc76387671ec23e3c7a34f618ece320c893859f1e823c9c3b48f611c163ed27e1c76105763cec7aa9091187a060a7c1c7650a420da47b187790eb211cc3b082bb100a11ec3b186a50942128c249875f1f06023c75d8d7d00b61dcc3648fc30ed245cc6fb833720323bb42138d21214d33266648cc721b1460624c84b31d5d400e25184932005381e6648cc521a537c66f886f69997332c7034f638ef21d6423987610576201423d87650a4239843b9833706d2457c3b891550496320c1748c63051e3e4c7b18d7d1a2e1a648b44e619e8a3a5264ccc991cc145fe76f824b22fb1bbc3518770a2f73c9c7484fdd8ebe3f743fa9098a2f31c147d951779c22429a8bacf4f0e1a3eca8b9c7650d8613cc87d5171998e13cc8b5516f9e8a36028b5c69522d545b60b18182a2d71a7c69c51699cc61da28b3c7050ecd32ce1fc8cb2a12b0db484a51659fde365a8b1c6fd0d3e173c85b5147a28e1de28b0c6150f0142561989094a2b31afc69c4e19970644f45c24eab978e3aac5e25095a12a14843b2515d9a7214bc27690d8a12b11cc3b0909522ba20143bc875908e61d8415d83690dfe457c3b887651c321da484a847b22b21dcc12582e918c60a3c7c98d7d1a2e1a647314d179dc6345c716515b9a723abc8ad4e199c3214843b24e1988e61d8415d877906d21bfc1ab877d1cb20d7c84a880508f61d948af87711c3245763af8ecf22b938661fb8e190a99457e3bc86451d7938667b182e91dbe092c3b986c91c320f4c2898cd322a545760478f1ca2b71c047b7515987a63a5289ec65f2279455e63c8e66a2530c3c1868d3698e32f1c36c8bc49c331bf434c8e189be3208c3784f6d9eda1dc284ad095093e1d9284ad095065a42546a887631be211cc3b082bb100a11ec3bc875906d21d9425684970a421d7c7c18c8b18e235f402d87730d923f0c71e876909e637f48948771007e0c3c10390051f8e3acc6348c3b050234ca894d1290ef13f0e15d83570efa3abc7e18f2d9e963cb2638c52118e1455617787d505d9441e1038eb29fa31bbc76f82e898e33e0c64587790eb211cc3b082bb100a11ec78e8c63186202446e08edf18e21dc435186451a4643728a7c38b072a453c3be51518ee2337630d87729e5b3d441744f8388e61d8415d847b1f063cb28a7c59f1e5142563b184730ec20aec23d909521223aec8a787651afa14842398761095a1d7c02d87730d9212bc24b8393191637c415d847908f611bc7798cdd1dbe454c3be835306ae1da48a28e3b1bfa354c69b91511fa2441c6f58c3d18764422883c76706760e4c64582ef07020b3c883832f1a653f461ab8393191611cc3b082bb08f63bcc7d380c5065e3f427d4d0730de945468a88f2718a61d9c1778fa91f4d454e3ab8eaf0de533763648e3d07260aec7b682e918d21dc414782830c363cac3b4914509e237f434886f51a3a33741dc9082a2a330848a48f2701823e9c3b34f298eaa365a8a7c47b08e61d8415d90951d7635f484888050ef20da43ac8765095a14843af805b0ee61b2471e914f05d240147ce87711bfa44a6351864522523ca28a7c6c90ef20a3c8a7912b1bf9453e3648e3d228a34ac3b48f4b1f871dc4351861b0df53e667cc8fc31a6d45367388768a297348c7765107987a30d4883514980ae3e6469b81310252388a8a3c7010d2a43728a2c6c309e638f28a1c69522831c2c856513f89e634e289dc2051a6544f632e8d34a12b1d9429084730ec21d94256875f057611ec3cb909519163704048807d095e125c3b188051de644f41c98deb1fa20bbc3be82d10eae3abc89d8f46a27b11cc3b08765095a1d7c15d847b0f2e42546458dc1012201f425784970ec620143bc8c710ee219143ac86ff1d7944ee8938fef0b3e1d9c3b48f271c16068c7da82ef18da31bc8835139984a00343bf4c718ec20aec01f827b0eb244d43be8eaf1e063b7c17482f106d631c476286c90c363e1487651358fd644d289bcc831a65) (ReplayFast.packedGroup 6 0x1dec0dd908d0d921dcc1988779066e49b4931915f0ee249d477186a50ec61b943638d171bb2381471786c11c8a0b0c7918335101e363c6bb81cb03823dd466492611c6e45743b18183030a010c72f4e37827205d483a8eaca4eb192492e52538c9249743b85263a4da42340dd80830eca203c36486c10d8e1dec3b982c306620cdc19a8f230ef2498c9228ebd236a1dc2931c3310ef21d8c352926924c634e2936cde3211a495c0dd87650d921dec3b982c31e460cc419983350ef249b43b19253215216142d785710af6020c8b6927506a639d47938d3720ea0d04748527581061d8c3bd83310ef21b1c360915b24ea046471b8cc8a4a7020c3b2877b037642343648773066e35dc19887790396494c92b926d0ec6070436386c122b6332493a8d030ed2389c0e4833505863c8c40792610ef2201c86d8e050afe15dc16181bb20ea43cc13f8e431f22059409c8eaca1e705640dd80bf028600d40c181671fea43cc12391e12415490e0218289017d49d6363877b0d921dcc19887790d82456c68192530ec60cd419b82c31e46203c041927524c2436c702881720ea02ec05e8e43027a05947565261a4c2322c92152759d261c7c17780bb1c520b3483a526d8eca1dec84686c90ee60cc43bc82c30d8e1b0440785831b1e35dc0e5915b1a06124c9364ec791ca3b1c4734ec39d861dca939cac704122b2280ed01d0ed1477e3b28e6323be427a938c55723de364a761c05b1d85308675d8c21212149be0a98768995732ac7a1526d81061d940dd85830aea363c3b38d7703821da47138e63249a43ba935c59d0b95475e6be8ebb1d86475a934d1110ec6403470d80b51d26499e1a78ee2a4cb02d405e8c6f187234ca931c3310ef20cdc80c8eed1d2634848d1526186be398c3b4525f9cf23f6a92dc3c70776459e3af8201210949566c690aea11b0e543bd4eef9dde1f4484652578ef60cc40dd925724aa1de48b3877b1bc6496c85581ff1aee406437682bb1e4242542e5525ba4b61de432486450ee249743b986c90ec9497612582b905d1496e198877aa2cf161485552538dca1c747b7515ba2b61df292ac3950ef5495e3bd83310eca06ec92b81ff0ef6495492986c90ee60b0c7918337066a459c75e91b50ee1459e3bc80831d2602ec7bd82ef0ee20e0464186a30efa41d48b38eeca4b341f42948182a4af0e543bd52439afa039a74bc7691c4e4362719ce930169492677688211c5949563bd925506621de292ac77b06621d940dd925503fe49242b8876703821da4719877d0af6160c3bd85af0b72494c0418de31d2e1b2436086c70ee60b0c7908337066a3bcc6fc920b1afa016c921875f0306492c0b38f6f21b21c04713516d822245b2921c1191cc6354c380902d21b60d6c9215255872a1dea929d2530ef20cc43bd51ff8ec642bc8518e111c3647fc3b352538ec6492404185830ef61d9428f86a50d820cc419b90191dda3a4c05a91a31c3634846fb900aa4a30b0c3b94d779e3635da685cd071a15493e882924d9afa482a925c6d32302398a924c1bb21560e543bd524784061dc274bce2f0d461dc48d48043031e3a5a922ce9305de02ec6419074a4873a4c8fd52418eca43f440490faa47f0f3c2568d80a47b044c0c152138ec6484c857523b82a6442a91cd0271bdd44665758aff162a41bc6e38b452232445c81f8ad1172a356c6d69065168641ac8368a2f1622287c57d8dc915ca273c56d8ad90bce461291bd22f1a6548d663380b6a4672b6c3e98ad8a4632b1c1058ac8a45f01ec0c18c39017548b68338fd4a32f386c1df9197016948ae0e590a8a4530704854521da236246448b84392439489e48c8437122d468683289cf20d64684517522597062e1416d82d91a65488e6908d38a443239405088e6a43b23fc6d8921d11c9487e58487d7160d3f8e34e8fe2a43b23fc6d8911b11ce245c72e8d8a9c9f2b1c2eb8ac8a1db43b43e88e4ea4372c245838225043a1dfa8aed15d0ed14866349869d1a71485e4ca8d8d1325485656d820d15b13bae3b185691dd63844909c7f92149362e2078d8aa06340c41ce8da4a42312943b2520f8ec6424c40590a298931da40c190bf18920554906cded205d482e75d87bf01cd3fa67f48ebaa413103c69a52078ec64294851869d1c2148160c380bca4070ab415f8d32a403070c3be51f38c3647ca8ffd075017947f65848223160d47ee83a80baa193353c6994cd1999a334486451f9a0ea399a8fbc8e5081e239a8fac76720ea3b641a18d32a3d710e48f551f385721dca8f8c7050aea3bb28f7cd8d1aaa3e0a8e7d1cf0ef147b6256875ea3d73c3c2188d4d1a6947a608c811523ae3602812cd512049479e34791e58e163bb28f1cee3102e436a7dec1151f79478602a80590efd477e817876902c23e82652cca5211547766be8d80a3b7028c69951d98ec2361c043909b23af0f3c3af51d58d2e43728e9ce270a6243628e8c7790ec615d477690af0e1637da8e7ce2d101a436a8e6ce1123971c2c86951c98e02436a8e3c6ad0ee135de6bb877ca36f13348db51b9a23636e46e1898b2371332e3af85d119963a8a8e2cb0904422c1a864d0f1219212f475451c387da0ffc69a51c198e63b626fcc77d1cd643bc669915aa3471d8c8d190a70ebe386c6fc51bf932a3e544c951bd95ce2bec58b906f168a)))) (q (q (ReplayFast.packedGroup 6 0x4b5e96b87789d4b3a943b54f759eea1d8293fc57b24fd465e1e29196a3b3020c8ec523fa47e1d927e1cde31f8544be3a9912ea28b45143b25285a2224a1264ecc9d0ef1438e8718762a3bb148c8ee5031a0621d7a987c2a71e42320c177530d8ed2070c1ab8fa0a617187c37a51598d8a45626accaf715f235645795309851a0a3c71253078ed614943ac8d949d47386c0218ea30ee14c163b585250af237727e0d2311f821dca981d16b21013de623983f3213534366878d0d1ef14c063b1804325ff04b41868e5ea5df4bbc3b052fd9c5e0d2c8f152fb8ef21ab42c18ee2a5f33ab470290daa5ef15bc2e552f58efa3c6c6f34fbd9f7a1d8a979ca1520fa285a637c0b518de02f295dc76702c24aea8bdd17b0ecd42868508762a5bb4b743b052f19c0a0d1c7164d5995e248cc6ac52ef836a46428e5d1b7239530963b38f4f21a136663af8d99210a439401b8c250efd4bb66be8d80a5d72d0c82252e98ec20ae47a652e7818a360a972cdd5208a2d0c971d06d1ba6487c58652e1822a047485752df8a4237f473081b51ae21da296ed08f0f7a3aea96dc2f10fc20ba296cc15325854b5e381863b1c594b567a790dea5a70b449695179a2f21d9a969c2cd227a351c6994f538ec206d47a952d188323eca7a6cf4d0ec145360dd81b522994b3e3af811500b600fc100808f210946268c48762a38331d48e04ea58eb23a928c4d1890ee1387e3b985d11c3d47ce37791f3222d4b3661a8d32a5970a241744cb1a10232c485c4c9da1b6205486e515b8efa1d4c8ad4df99bf21d4c3be4c9f993e32746f752c99afa016c6c084b30ebd3b9e3b08ebb1dce0b0479552c7986e421a71bc76101e638da949cd7d079e4a4a962c919122e489c7878768a587461494d8deca4bf41948318a6920ce4a8c92f52c19232397448b4fd397263f4c5e452bf8ebe36a400a8c22a507239404c88e69b87370c94151d3a3a61da295ec08724b14aee83a8ed8a5271d840dd80f925254ae661f90e4a56f082c3af52b58a0613fc85752a3938e13d44e24e9f83623a7a822cb45208a36b495152aba5562b6a959c3f51a694ac60b58182a54f4aa49538e4325294abe6908df6a55b48d405a50a1a14e202485051d3a3a634e2955c5e715b14aa615282cb05d94a9e6998e4305620ba28cccfe50ed148c691891990ebd4a960408d32a5472e5481f52a1932a46dc4c9529f807247b294ec69523914a6e4e389c5253313d40aa8768a3c7478c3bc52978ece14a486a5295859e0baa949c2b918c54a4679d82eaa51f38047a24f57a05e3d5a946c2b91d754a2e2ce859f0ece0cec3be52898a92060a943ce2b213932a66258ca8a50b38bc1a68ee29b8b1dac2c18ddc9d971d8c2c38eca99f31dcc30d8f8120ee33e46a1c5cd1a6946e604380bea22f188c174523785960bba90ecedf05d1393e727921ca423484491b9116a23348dc9089118a37b48dc90891bc9f1f3e3c72791b8a08f48dc82350599f1e393c82c4e7b9f1e393c73d503d9f1e393c81e4dbd9b7a350a6b6ce4f1ad936c67278db09ee3393c7b850339c9e40ca6b4ce4f1ad136fe7c78dbe9adf35bc6e2511b9c9e446a6c4d2371b11411691b90449b573e3c6d5503fa42240fa7e9d2111fa536b691b8dac9faf48dc7eb4e839c9e3e3c74152839f1e262a940cf8f131935ee6bd89a69f171d643a982ef1f1642a293fc763094e402a70dce1b008a1d8a93ecf1b0efa168c2cf87671c161da293dd07d033e3a5a93cce270ed149de127907f20e61bca905c7650a464402879ce6d1a1e452a8aece1b0072429a71bc1bb010642427acc7790c7615dc3868dd89d8713c427587809eeb016c1618ebaa26b35f41e99251a4a23aea621ce050e0a37ba710c77d0e0a43aa654cca91c4140a61fe84a70a99494e3b490ef102643c26d9cf4f1a6a1c3473e4d759876421a6bcc5cd1a953a0690f8e80a0fb05b483e87689b7b35ec6de89ad135635e44c987c5132935be7278d6f126624c46ba8db2a43f2c7490f8b1ea46f2d941478b66a4232efc6f18bbc9af735ec7c7cf8f0ebe48443b18983023626027c7c765130612d44c05211930248444c14e4f90ce393c3b88f8f0ec60f2c4324e4f90ce011c4324d79934a35e26d9d11b1b6546668cc8e4f0ee149b624d84970305498e83a9242a11b1d8c1dd84a12145488e3828dd8a1c7438c3d08d90a01b1d8c3bc8587201a429c9118eeca4af06ec92b908d1bc6498c3b38765101e1b2436086c70ef61dcc161926d1e460cc419b8779246e1a3c3518d390ee2494c2bb92751bb21c143be83570ed213b429890291aee4362814d0a9212a3fbc81452538eca1dec0dd908d0d921dcc198877924ae498c3b3880f0d821b1c1618f23246e1a8c3b886a5236a1d8a91bc337066206ec8e88159246e0cc43bc83370aee457c9299018a46f0cc43bc8335066e0b0c041923720323bb4749870505d20bbc05d80b50efa091c6218c1b226a478461a80e6a46f1de42b5881721b63a4c17780bb016a320c63a8143246d47463b18e1123a1498e6f1908d0376498c3b286c90ee649b63bd8ef305863c82931c08324c649b46f1908d24ae06ec3b2880f0d921b04363877b0ee60b0c1988337066a3c8c3bc915f0ee249d47228d171eea079c12591d71d861d7c24c926118d234cc731909f205e3d627bad2570eca) (q (ReplayFast.packedGroup 6 0x41e683c91daa317462c88251aba30e3c249b283310ef215ec3e38179066a060419b91ab264a4d548738fa10a523d9c144927e9ecf1de42bd93251b2e07cc239876105763c748488d7d18960a3c7c9827b1e96345c34c8d3d220a389c3b24c4ba64a0ba492b9004a357461c784936506621de42bd87c702f2060419b91ab08e61d846258f1d1afa3d9c8738ca91b2d439e2ce927d1f4132a615d8779072a0ba492b90049ecf3c248c38337066246ac23981810f8e1d8415d90910ef215ec0bc817f066a0a3c7c9827b1e964a143528f671a7a43843b185290b3a4414735803f1a5e1d7c72283f71d71312e2908764a3571de42bd817f030246ac93f518786621de42bd918702f21f1c9b28c4b195235dc2e585210ec932a67d0859d0b9614843b24c4b82fe0ccc6258ca921ce4c9429290e2a1cf0cc43bc857b0b96461c78487c71aee168c3be838d26ca16740bc8ed30ed2312c19887790302439c144927ea1cf1df41998ca921ce45549918f78a1cf0cc43bc857b02fe0cd419b82cf1e763cac067876107e63ac487387731cca092c174828f1f263dcc7234c4ba30e3c249b283310ef215ec3e3817902fe0cd40c083371896327c2e58d770b461674769877d0ed20e346218def218238b463992cd1e760a3c79591a9019e1d841f98eb121ce1dcc7329362993f4c9429290e298970cc43bc857b0666060419a81790f8e4d9478491871896172c29087649ef3399415d8f789897312c6bb85a30b3a3b4c3be8769071a37bc64f90c118e634dc64292cd1e5634cc3b28ca723521d8406783f31dee38046da518786621de42bd8ea50ec94d6e3b1928526b54b366428c7525993c261988779262215ec07f8ea50ec947b62a6803923d94d9619887790af64d94988877901fe3a943b24fb5a6224c947da53518af64d447849186a6cb0dbc1b4836d06621de42bd87c7066a060419b93650ee23b948af91ad261e41d470e8766a6cb0cc43bc857b26ca4d543e3818126ce49fc84a936924fa172a9b4c5210ec93dce3bc8ee300863dca9b3c3310ef215ec0bf833723554d6e02190e0a3571de4749879d1dc64a1435290e0a6cb0dbc1b4836d06621de42bd87c7066a060419b9365235646b483a87671c3a1dc4144927f816a37cc0218e1b24fe1d7a70ecef30ef215ec7728ebd0d460bbc7768c750e0a34cc3be8d47186a0d5c70e90910ed210d47d351ab99064c3c8aa91aaa5e302ec76c8e9325e14d963e383310ef215ec1b4909526c24d943b4859f0efa449c7f7876706de05e4199833722be1dc49ad87631e4e364c1be9154a6cb1f1c19887790af60da484a93611fde05e419a833306ba0d7c9b2935b0ec54d963b38f2720ea399a9adc76506621de42bd833706de1f1c8af877106d205e40c0932926b63984147877326c7092c17453618b96440c99281fea05740ac95d502187160b3c1775317a0ea4c5c810535f8ef21c143aa8e2ca6bb076c78d87670b5a1df29adc779066e1a947714ed780723b5c8e34f6d9dbe186c7b65359807202d29abc0f31bc14cc685790ad1a424cc2994d315093e060a7dcce9f066a060414782ef1e763ee41ab93290f8e3c82994c7650eb24ca278cc28f05de37ec79d86430c763f9478c4f0983d24c442bd87551e124d443b485ad03b61d9a94fc2bb056e1d843b99353253e3a8a7f9ccfb19fe1d9470082b71fe546de8db8f94a6ab079c992927d1b2d4d4e1fe80390ebd4ca62bd828f265211cc7645329a65202d27bdc6370c7a18ec7bd8770a6a34c440f49102a4133f3c87b4cef814233bc9048766a69f0ef41e4875f007e1dc294ac0f5269a3dfc13f9294a69b0bb417482851e7545865f48d3e996f397c0c580bca1871dc42e890c3217232dc1db9160a6973a4c05d53498a3a160c6cb53478da63abc8ac86990ddd4c4e02180b89ddf3f0c174519b8efa369c638919a995b1dcc6538cad1ddd43a63be8e29104e43a2732ce6526261d82668c76b01fe38c46fd932519a144de6399136a36f35548db53298a424ca29a2c1b70ed14d0e19d8fb2a6833994886ce010576426a645cfa11916443299fcaf324662bc299ec6ef1a2a1bca99dcf271ccd4ce661e8ed8a5db4bb475d5337a62216d46bb90a8a66b14843b253338bba1d7a998d09f199a3942952c09525494cbe3b2928f1b014cb63b190a3264a1494855532b9de60d7c6b58e6aa653378c01c923f0ebd3136993808d00f641d472180b69ad70d541af8d6a9937326c6268d36a64f02d405e80971c8540866999075014645e27b4c0391ed24082737c7551cdd4c962918764a64738043b250f18ed2389c7f29105103643c2990d0b3031e364289ac3cf22694c7e3758cf4a4570e34915531da05e4c327e5cd2f1f9545be8b78764a6370d5c74b525ba4b61dc28ccc70d23314c6635186eea62f02648bc4cd1a47e1d7a8e3c039007649848e38762a4c300e470d90a2a2333f0488c4c7f98fe4982879c58321e533166628cd0a32734948c94f938faa3e4a6bdcd7b137d4a066bd89bc9adf35bc9404d8b91ca239c9108d8b0ecd4c5625a811d0ebd4c4e163877aa62303dc3b0847702021daa925d24b0ec939867308764a4e33814938518386ba460a8a4c0512291400e4049002a26b44d43b0518d8b464632895d12b0ef144fe89f87649d4700e47514f799ef21d8274fce9f0ed5) (ReplayFast.packedGroup 6 0x1dc48b187171d264d2c7d98e7f20f1458e30d87790ec61a9499287690a5215f46ec91430e1a45bc3b186a50ed214a42be93110a9a42bc2218e69097639ac6a791590e72458c8ff516f892a12a48ac8d3923971bd493fcd2b1a4e43628f7c76502f21f1c198877920f64c443b5818106660cdc1eb86c923de42cc93f877d24563a841c687670ed242ac99b8529264a36048a284af239637f2859d07b06621de43e381810afe150c2a2856b1d461d9c05e818f215242cc1b9932522dd49fe198931120f61dac3e38fe3264a0e548554fe38ef21d4c36483d726221dac6f483951f971dac8548d8121f63c942578dfd1c4e3f2a8f7c6c926221dac3bc87630afa1a9428f9329214642bc2638767245647bc3be8fe322c638943af8771084e4d5283dc3310ef21d6483d4d798ec2433c6bc8fe4a4db38ac6bc535b8ece399c3e48eaca287450c3bc536584fe40828d5c0f5235602ea61acc351da54d461aa82a71e414d561448df29e8f19647f251879b02349484f507b86621de42bd833720f63b8c352833706621de42bd907b1dc6461c3518770a30f1d8c8c38767066605e419b83310ef215ec83d8e2d1c0a3d1c9aa8d931e4e355409e932526a2345c9b287c702fe06047228cff26b61d946fe91df1afa44d41eb875f1fce42129adc337066206043e387790af641ec3b18f4702f2461c7168e0526aa364c3b383331e4e35547228cff264a345c9b2935b1afa477c9368764a6b71d849a887c703020aec75d4f4786621de42bd907b02fe3d1c9ad87709e8f0cc43bc857b20f60cdc3518ee2a6a30cdc19887790af641ec7168e05250a461c0bc817f26a23ed476c8f47015a43827a3c33706621de42bd907b0d4a3b8a83dd07b06621de474991870ece4d942bd87c702f20cd40c08333066e3d1c2928ef10d4a4c14776927f017602d43b890751c360a9c805927d1b2e0e548098e6d1e461d92805c6a50a4a1d9c2bd8d930282402c85384a924e13d1e83d83310ef23a4c8c3876726ca15ec3e38179066a060419983370ec63d1c982927f017637ec3b89075012e1d7c92488211cfe38143be870118421da47058d931f423c9c0aa8d550eca403c89a909e984315ec8a78e171f864c3a982d31101fe37727a3c5210ec941ee19887791d26461c3b393650af61f1c0bc817f066a060419b915f085641ec7a3877120ea02bc1538e7f0efa4c146108f090a421d92982c7790af6149435293050b963bb41ca8ca91fe93c261f984730af637741ca81ff1e121d9412593410ee63c8c947900498431d8c3b3876123560aec6109091259a3104178824904a23c2c6c990e318f24c94977914f0ed132a63a38edf0de13d1e1988337230e1d9c3e381811e8d41ee1988337230e1d9c3e3818120f63d1e3bc857b22be1dc47a387690b424d4414787650a42172c6cb84730ec23c746be8ca89e8f382c2908764a0f70cc43bc857b066e457c3b891870ece4d943e3817902fe0ccc7338ed91c0a3bc4776907b0ec638bc3478f271aaa34e47a390e1269e00fc3af83f7201e3ae42a68fa119ae42647ee87651afa4a7c6564f47a30e1d9c19987631e4e355419887790d1e15ec19b915f0ee24d943e38179066a06049928fb51e8e0dcc1ca914f1cb61da47d08ebb02aa1d946be8dfd213d3d1e2bd8fb50d1e190c147863b1e12092c3b98f4705763e9c96f87649e8f1d8423983f31e8e3ac43b491eb1da53c267da82e91ef2380c3b2534b88564d2a924d2490ef1461e8c387711e124d9419887790af61f1c0bc833503020cdc8af86a31dca3af405d8eed016a18fc31b8e050e161c143be838b235649d48ae875f07fa3c6c881936103861da42948fe50a9a39ac8828d2f201d3c6e3be859d1e364bd49668ed2a2bb37ec3b185250b96154c8ae527583020cd43e38f09066e0cc43bc857b230e1dc4772915f01761a8c77687050efa0e2c8d58e05016a4d940bc92751cca0aec15b8fb925ea4b347b34fb98ee6186c3bc857b0d463bb4382877d22be386c3858ebd0c6e18fc7728fb9088a3f94221876923d63b4c0e193070ec637ec3af8ccb22b2387a7dcce1b0ef215ec7dc87632016149485384bb21e53ee66fd93530ebe0f44867527583020cd43e38f09066e0cc43bc857b230e1dc4772915f01763af43518eed0e0a1df41c591ab016a1c2c31b863f26ca05e496d82ef259a49d43b193531ece3ee43b485291fca3e742a64f678b623d9a93ac5251f863c827b3c59d24fa3b4a7cec38b06621de46fd875f1f72403c7ce9104a3571d8415d9091259a0bba8c3cf0926ca0cc43e3817f066a06041998337230e46ac7b387631efa1de42bd84730ec20aec8489275051e3e4c13d8f4b1a2e1a6469e918aa4eb11cc3b082bb1eb21de42bd92750d1e1a64991935f0efa408469e919123171da4294859d23154c8e34c84730ec23c743b1857b0c86106438d9323072a0e2c3be85a31c824c9437590e319ea46dc69a852d0ac94c8e6be876105760ba47d387650a4240127d3cde31e4149d623987611e3a35f415d8f590ef215ec7718eed0c86107c38587050efa0e2c73f902125b649d469e91911a663b7c3b98fa70ed2351c294859d1a6a15348828cf319ee331c8ac8f489ecf1de42bd85250d4a3b8c77687050efa49fc239828f0ec20aec1c582e91f863c8293fce9324fd439e3bc869723c9))) (q (q (ReplayFast.packedGroup 6 0x4d8a808d3250ef24c3c3b58765072a0adc14782e920223b7c12587710d4619146fd8cd10ebe3c8c36384ad248a3e2c8a58fff0a994c3e3b5857d0afe15ac3b187671d2602ec1ca8cd120ea378c9874e699d463c643b9907b0ed60cc43bc87c702fe0cd40c083331cd215f42bf85430ad61d8c3b3922b0efa1d4c9908c9d1c5e1a6434786a30ee21d948d49167008641d48708e47264a3c9c0c7835b23bd4c863b2932106621de483d876b0f8e3a8c734856b0ece48ac3be87011b460e548034da3a64a3a8c3e38181226a41ec19887790ad61d9c2a1923f213e1b1c71387691c1a42a41b491dea6430cc43bc907b0ed61f1c7518e690ad61d9c915877d0e021c742be87630ea615fc29d85431e321dcc0bf833503020cdc3af8039017a41d41559321264a05640ad87651b4643c41ca90a91aee38343b491a71dbe3d0c6f191dd227e42142ef90b6a34f3c1437787430d8e3a5a878c17f0f8e41ec75183310ef215f42b587670afe1d8c3af8039030202f49908f190ee60cd483a82ab1d1a1dac915877d0e061c0438e8e050ea6151429d8179066643c41b483710ee61d943b390751a9e34d4050932502b2056c0f28da31b26469c7a18f27218e3b7c6aa839f0dde1b1c69c50f18e061c0438e87530a761dac85590a9264a35dc70687650ed243c47f286c71cd63f8e3a186f69cd33a8c78c877320f61dac19887790f8e05fc19a8181066e39a43b18dd91fc61df49158e990ece0fcc20183ef07fa4d4c3868c6f017a34d47468c3721913f8e19b87c706621de483d876b1d4639a43b18dd9225e3c643b9817f03020ccc71287050d321a8c3b387710eca459c8f68fe3215642a499281c122d13f8e83d83950ed547b635187711bfa12b46aa875f1e4e00fc7234e998ed644bc1c68e9f24563a6485590a90ed21d9c9928d770eca1c342a68dfd095a13cc360875f220a43ec7f28d7d089a47b46a5820b210939a63b28ea31e321dcc83d83310ef21f1c0bc817f066a060419b851f265239a42a68e990efa1a947124e698ed61de41f983fd0ebe471c63780bd1d1a30dc6998d4f1cd23f8c3be838d245642a43b3870d082239f27f1c7790d4a389274cc76b071a3a7c9158e989d4741ec07f876aa1673bcc1ab8e6aa2cf35f41e78fa39f46459a98dcef326353c6683d876b06621de478c90b30afa1d8c0798ea2a1673c6483d876b01f242cc3b48f1920f60cc43e383371fc63fe43bc8dd9225e1da43b2932507ae1b246c09325228a37f2897c76b225e1c2c65f877c9ff31f1c83d876b072a42aa7f1c76b1fc60e548554fe39fc60f5c3b24fe3a64a1dac3bc876522e61b241ca82bb051e4cbc85482e90a7e37f46bb868f23de4c2c3be8d1b1a3e48ac86950b39e3241ec3b590b30efa0e3407c8e9ea1673c6483d876b21664c947f150b3866e0cc483d8f1923de1de43a9868f0d3242ca7f1c0f31fc542ce3b5876507ae1b2487d8d811fe237f46978f77072a03e46c751ef8ed61de471280f3072a0aec14787531e22487492b93250ddd37c63a986a51be140263a990089e330cc43bc8f190ec615f48f7907b0f8e05fc0c08337216615242a083f308060fbc1fe875f1ff2484a98ec765213e398c98e52138ebe1de43b1857d0ed60e5407f90ab21524d549928d770ee2471c3569213016a3a4c98490ad23321df4690909d24563a846be87670ed239ac842870d09763a9c39c85d322b242dc7754ff98ed61de471580ff26aa1dc435686371c4a42b43be870d197f48ac3b350b386621de478c87630afa47bc83d876b0f8e060419b8eb121661fec32c8657072a03fc85593250eca127c2a6932f213e461c6698cbf0d9a3fe47078d351c364cc431d863d016946663b587791c4a42b43be922b1d424662859d1ef21360f5c3b24f199e3241ec07f876aa00307040e190010ecd46668cc87669e3347bc83d83310ef21f1c19a83371d463c64859868f20523f8e83d876b0f8e0e5485550298ed64c943b283d70d920e547e54f198ed61de43a9877d24563a841c687670ed242ac3b2932507ae1b248b9923f1b0237f43af85490e163ac49a08f191bb142ce3b58ee3072a0a3c85590110eca4c949a086c9243a1bba751d07b0ed60cc43bc87c702fe06042be857f0a8615142b58ea30ece02d4915877d0ea642cc7239028a16742cc3648764a05336449928e4b0ec947be83d876b06621de43e3817f03020cdc98891ef20523f8c2be857f0a8615142b58ea30ece391c6c880b524564c943b2877d0ea6392a7f1c76b26221de41ca90ab266e1d9499283d70d923f8c6c090fb0efa14fc257922b1d421d9c3b48e270d1e1c2c6ec8eed25a20a3c6685029a62241ec3b583310ef21f1c19a8181066e1d8c2be90290efa1a943a98e251c660e543b190ab265a4c947ef8df09c674c442138e1b1c6540a6988876b24563a841c690ab266e1d8c3bc857d0ece1da429490290ebe4c9498886a522c63b8c8738ced1d2602d46f992610ee2186c8b74ced8ef21d8c2be8ee31dda33b499287670ed214a423584711fc210642138643252e40347f284c30982464c88251638ef21d8c35293250ece1da4294857d22c61ffc23584711fc2153424a92d11bb21c2c8b78d390c2e465494b8417214d46563b491951f0e13ec88252d18e2e4b428b1c7790ec615f43b387690a5240a43af931126aa) (ReplayFast.packedGroup 6 0x12bc29e876324764c4420985b321224a4c3b48e3b1c4e354c6f78e05268537be3be8def1bce315c65182d51e76452469b8013187a442291dcfb10ec61d9471e877d21f248ec3b490a11c76389c2ce8def1bce354c3b38ca31e7634dc793801302e6442291dc58b2526442c91d8ca724193c763be82bb1e3a42249498769214243e46f3859d1e764b3499c51ed8ef60aec8838fa7261e0fdc3af880107e6361c8f687791da235f47678765092e151c2908ea522be378471e841f0ee242447228d2b228a3cb43b44ed18ef64c3c4008d871e3a3b446ee51ed8ef60aec8838fa7261e0fdc3af880107e6361c8f68ecf0eca12bc24b85211bc2365c7b68f2520221da49458ee10de5404615d9091065e4a4a792c2bb1eda148424b84af22a547b63bd82bb07e6361c07a8ebaa20f1dec987910707161df43ab88011da2377a883c38b0efa1d5c1c9877905760fdc3af880107e6361c75d90911afa3b3c3b29315093e12bc24b85470d9214843b191531ed6457c8a78e411bd23b7c71787710ed21d9c01f8f4b220e47b2949c77d01864a4a68acd151e494c3e987876b072a1dea987c76b01e642a27ddcfbb0ec54b3e6478c8d264a3a8e81386f49927324c790523ba4761da28b2d1650ed53ff603d8ffca42312cc24c8d38a08b3d1c5758ae716022c548378d45208a48445a1933f1d454a3e7939156a63b0584625c08303053c063638f00a2af455c6c9506da2221de42b88eed0e0a0e2c3be4d8395c24bae57b92e59e8e4b927adcedf1cca0ba2972cb1325c93dfe3b480c31da53d767ae8f7f1eb53d761678f5ca50335bc6de8d7b25e63f047a389d72086288c51b903b209640e44d689a31372274c8208a2114664154824906115aa44546df89b5139e372450f8a2f20ae40dc7ec8ad315d62bfc3b1928120ca356c5688ae715f62c5c6a2911315c2487c57b92eaa5034bcc9404da58eca398c3fe91009aff35fc3b34d699ad235b46d28919122e4b1461d8d830ec1444e6b78d7b1b7a3d1c7e092f31b42275c8218a23146e412c81c9113135a268c4dc89d32082288451990552092418456a8ae915fe371c3b18dbf136a273c6e48a1f145e415c81b8fd915a62b9457d8b1720de41145a1906d16262bdc5708ad11ab64194940d06b20d228fc7ed8fd11b5639e2876d0ed0ee13dae37b8eb11d5d3b0e71385e51d8536f66bd89dd1b7935ee6b78d7b13423dac3b3928123df3f444d54f6b9ade35ec4d0928124633e244d64fc19f821dc49188f6b0ee544be1c58f3b22a9395e3bd838b1cad3f2e123824d0efd35be6b7927392ba4c444ad513ba27642127b5cf6b24e61d7a6a6cd4d1fc9383676f90809ca71da46c383eb07f642447298e6aa3530aec0734d299a5a34a47b74fd39b52005c6114fd788821da2936caeb15fe2c04578923315c93c4e789926d1a6936b66d68fd7172a3f4a949c0c91e7634cc19c8de69ef338047bc4cdd9bc60c7c66e86eea3031d7c3b291812526360291cd2390ef94ade2eb92b6a5d72c445868dd51ba64baa928c3cf203f12cc6c04eb19b02331c87d4f47967e3b7c59e50a18ed60cec94587670ade43e27c1cf831d594abe85192af21414b5683d81829cd341d49668e6899c31d9c3868ce519c215dc96a535f8ef215c49af517b8ece41d48bd4ca5994a3bfa98ad3150ec9426e3b0909b1e8e3ac28dac0f52369445e30d9117056e1dca749c6a30d4a1dc40218762a00f4c9429090aa9d472b848368afd1621495692a87629e33167c7644e739d62426c0678e72a45348a43b54c2f816a30bc05b51a18ed2299c95191a0a0f70cc40c083350f8e1de483d876b1e321d84751857f200e3a4c1ca91aaa00f41ec3b583310ef23a8c78c87610afe03cc2b587670a861f1c19a81810eca401c992901f0d321a3c35192510ee21da48d4901720e9407e19887791d4641ec3b59007264a1d943e38f190ec203cc2b5876724561df43a9853b0a8605e419a8181066e436c7028701203e42a46bb8e0d24ae469c3b491dd1f9644fc75d90b7058618043b9501fa64a1d84079876706e60da40f28ebb1db2364c6be91dd203e1b1c731500786621de483d876b0f8e3c643b08ea301e60e548034ea39e321d8483d876b01e63a8a6d9c1cb1b661d9a734c35f1da53a8e78c907b06621f1c19a8181066e3a8c7348779264a44bc3b581e50eca1d8414782bb23563aec3228cd11afa1dc43b991ef0e42312a8f7c6c90ef20aec14782e91dbe44bc3b586ef0dea47bc38b877d1d3e48ac3b48eb71a3e3c92897c76b072a42a2734cea31e3241ec19887c702f2060419b8e690eca44bc3b152518ec2398c89f8d7d0ffa4942897d3290ed61de46ec86a5225e389498e877c9cd33a8c9928f1920f61dac19887790f8e05e40c083370eca37648978e690e0a1df41c68e9f0ed24c742578dfd095a389c360875f1c7a3dd49478772a63b1d94992876105763aec6be91dd0d8e4c72734c3370f8e0cc43bc907b0ed637648978ea30eca4c9478c876102fe0604199876724561df43a98e251d7a47b43b88e690ee64b3c89a92571b0139a63b29257251e3602751d07b0ed61f1c1ca90aa9e3341ec3b583310f8e05e419a8181066e3c647518e69261e0e54855530f8ef21dac3b98cd11d2602d470d930f264a40443b1876526521a948514cd1851e19143b88395056e)) (q (ReplayFast.packedGroup 6 0xcd496b8ce9030604543af8cb31a9e03d49314ce98efa1de42c292d70ece4d7c38285a3083e33a47768cbd263e43d28c8cda9237b46f469b4fbb9c763eea7b6cf6d1b5538ee3bd875b07261de27ddc77b072603d43bc8fbb0ef6361c3b286c9101e1dcc71d875f232206fc7ba519188a60e543b5857b1bb938ee3bd81bf1c75377e6ef8fd49c771dec71d83950ed538ee3bd83950ec638ec3bd8fbb23221d9436386c10d921dcc3fb87790af6203c6c39135213e336c1fe8f751bba33041c5914f1efa1df43b487710b46405c3518767264e386c61d86e70c32188484b854b1d79425e2f685eb212e408c66c8d390e02431261dc7790ee21a8c61d8f04a3231dec1c9877b1f761d944078779072a1dac2bd8d969f7738ec3b18fbb1b0e03d47be4fbb8ef63eec1ca876a9f773eec3b24c3b8ee21df43bc857b0e8e152c9244fbb8ef614847dd83950726365c2bd87789f7714843b8877b1b0e03d41ca838b07263d7477d877d0ef2186c36786d30b3e15ec75287731bfa1da422981b925d93d761c986ef0d461de2762c771210642e43f792b721093c367868d3698e71c14924508f806a027405e52ed85864bb299acdb726693ade6428f9e9bd705949ad4de5855248da6efcfdb20cd4cd67ea8dab266a419a946d2731b7236ec49992271ad936966d287649f9f36dc6d54e3b87ee1d7c71d877300b60fcc6c38fcf0ef606f49464fcf87ee1d7c71d877300b620041f98d871f9e1df43bd82c31bbe1d927e7cfcf0ef20fdc3af8e3b0ee6016c40083f31b0e37946f58eb69bcb37943b58fcf0ef20fdc3af8e3b0ee6016c40083f31b0e1dec16181b90eca1da47528521262210748a7908f18e60804762824b1bc63d747dd8c3b007e421a639c8010ee244448af4de58ed63f3c3ac87789d6f3a943b24deba62237aa946c0f9251937ae15c8ebaa2274aac8894fcf86621dea6efc76b0a421d5c6ef8d9725ba3f3a6d4cb1f0ee6323c8fe91af1b5138f68288d82a4173cec1794da59c4e36928a2c765264a45149054f9b9ab644245738e529b9342844ee8dc89cfb34fc6d4d0451b5d308e3af8c231b52003c008877e9ca7357457e8fc125cb2c5c9724fd39fa61d7a8bac76722ea34d2972cd4525c945163fe909e9f8f416c8a44cf7a06e360c7a34cf3a06e360e7ec8f1c9f7f1dc45788fbf1b053a6e48c92e7122d360e57d8d829dab356c76a4db39b9242827b6cd6d1b6d4b664e392d913894a066b68db725013d2e6ad91089dab44248224f639ec6245a99ace791fb538ee71d81bf0ef53eee3b287631f76127c34e8693227d38ee1fb875f10020fcc1fd83eb1b0e38ec99a80f90ef60aec1ca8f751d7642443b28d7d0d923b543b18f4b0386072c3b487671eda1de46d984411d3633cc67b81151e923e048658edf0ee208247ae803f18763f1a7b6c1cb0ece070c3b487650d92361c1f98ebb1afa0fdc3af8f751aee20047b690071b0245147298dfd0e2a103473e4f4ba66a1dec3b286c91b0e0fcc07c82bb1d7635f476a876307ee1d7c7ba83951c7635dc400877d1e961d5c3a988270ef23db47cd90070dea477471e8e2f262a12bc6f587691ca6389c38886911a321dc475b803f050e397c0c88de49bd71de407c82bb21220e5480b80c31bd60cbc1778de518e646427a5c77d266a1dec3b28d8707e603e415d8ebb1afa3d2c3b48ecf095e1d943648395200e38f4713930f1bd21de2987c7650d923db468a4ecfa66a1dec3b286c91b0e0fcc07c82bb1d760e541fb875f1d9e47748554f4ba66a1dec3b286c91b0e0fcc07c82bb1d7635f484883951e96401c68a531fa63e34d299ace3b10021dac78f93351022108487c4e538a7a0fcc1fd83eb1a6a394c67b8cf31e914cd63b58f1f10024cd46cb4f4b8c3648747a587709dab3b543b24e3b9c761de498787531bb61d643be876b072242a2987c8010eca377c987876b220e42a2987cd8707e61dec15d88010eca377c75d8d7d21221b2471d8779261e0fdc3af90951d9e14847528547095e43ec883915f0ee24a4c90e828f1e9644ac93c4ed58a3e3b52979d2f323413f067e08d58a4e749cc6e1525fa5e6497a7a3d2f31e8e44628decf4723793e3e9398f8ea0b34bcc9398fc120b139ee97992731cf540f6939903c9b6f49cc6db4d579f82355a6c4cf471b1135767e08d5c9d074bcc9398e82a0733f0481c4fdba5e63f6a6decdbd25e6368281dd2f31b7a40ea850d2f3143d44267e08ad0a2933d1c5a04d7b9af6275a6b7cd6f1345315e6bd89d8a6874bcc510523ba5e6288a78ecfc115a547b67e08ad49f533d1c5a150d39e8e2d126f7cd6f134138ee198877aa5271d946be90071a293f5e5e6919a9bbf03e43b585211bbd4bae57d8ae1162e4baa88ed11d04ad3d8e48c8f631fad3ec65e68daea20f0e543bd4ee98ebe30ec774530f87ee1d7c40083f31b0e4c3c3bd82bb220e0e5407c8fa71d7642440ff8d7d1d9e4c94758853d0a8e3ec43bc87591a2a457c90e8771051e3d2c72291450ed13ec615d83951f4e35f47d887630eca3b3c25793151d6238f407c8f6d22a61df468a85b71e42324c19792930ed238ec7138d531bde381419d90d31a323ea268ac6f31a2a1bba883c77b05764c3c1fb875f10020fcc6c391071f4e47b43ab88110eb21df47908c930ef20cbc78e8d7d1d9e3ec471e8765262a) (ReplayFast.packedGroup 6 0x44fc3b481c102c21d94880913f202d35161ae8f269cdf39bc8f651c98ef21a3c8e451038ef60e543b28e3b0ed614848814dc79b8e351490f8b149f771dcc58f8fbaa5bb06d47b251f7a3ee34d4472841111cd32068228c81160d440e3bd83930ef2440c3b592dd0b0a4534674876524e637743bd8de11c82396c78f859f1e8242543b48fa11bd23d4c98a907b0306023c3af92f1096640ba7a9c2bb0ece1d948808d81265e40bc0aa8f530ee6354434c8f4d0ebe4a3c7655017a05e3e8296ed2dd07261dea71fce3f0ed536b64e78db2a0b73abc77d52e39aba3f0457e8b13161a4b8c82d8fa9229236b296ec77b037e020c3bc8ce922061dac3b292dd0ec6405c2bd857122ae1d9c87b93111efa1dc47ae8efb0ee63d0c3b4816103064c548f492ec9e87020c7be87710af606fc3b2911106e20cd47a1875f226a40949255017a20633a43bc92dd0ec61dac6cb907b22ad4b760df80830ed61d942c193491b8a37847208f1f0b3e3d043b493291b0235f422a92dd202e3b9c160902a99d333a41c9877a99d31d948818ce90ed61de42c2914d0ef649cc6f08ddd1c823c7c2cf8f41212a3dfc15d9111066a1b248af901d0ee61dc413d824b23820bc271fc56d1c7d4aee3b585671c7d4a7694e87789ea735f422a8f5299d31dec1c980830ef606fc6f191030ed61d946748779071603d436086c90d8e4aec93491571efa1dc43518d950ae21d9c974816122220ccc19a836918963d0c98a8cf50ebe027c89a8f2b1e0e427c6248cd50b1a456a974c76b0ef21d946f1877b0d821b1c36492bb220649a48ab8d950ae21d9c04180f51efa1dc435182bb071606fc3b490f722220cd4974844708aa3d0c3af924b1e0a186465c93150a06312c83e91049e871dcc07a82bb010606fc08a80391bf6016c625926505ce46a46448f42a5d31de435191b30ed21d9436487730d8e1b0407a808325d23aec3af8d7d24963c1430c8cb9262a126428192111896456c380907d0e6a436c8828d85269532e665c875f0ef21d9484f8e6309d61c0486d90eb1c66330c84b4d958ef21dec04180f51efa1dc435181bf0ed6453c6ca876902c241b43b352698d8e1b0407a87790ed61d8c2c186a50ec61de4041911124d244c295dd07b0ef5455e2d18767010606fc2cf8f410ed2312c19a836922ad40763b481b91e3e34cc6b5901ca5e31d9487d87f322014d7666a8f06a2071df41c5877aa56b1a5c95a5357a35e35247b0528186f6364a674cce9072a1dea674cce90fd21dea737d04920c133a6674877b0ef238ec737876b0b021a9421290190ef14cd66b6933499d333a43bc83930ef533a6674877aa26334e4707913099d30e541a48e6f0ed6160c6748e3b250206e46c3935708a6440c9ae859f0b463d043b39111066a0da480e8ed3013e035c9785357a6ae33a4737876b0ece160c2928e40a6af444419a8ce91c764a047378d870ed6160c0dc85251de239049ab8e0b202e4aea6adcdb71ab636ac8848e7915ce377a940c7690ef60e4c94083950ed54a0673787790eca147c2c1914e98fb2c7463e928098f731ec642909099d31df41c5877a9cdf39bc3b583950ef54b5e7178e93196d439611490e4a4e7365c40290f69cdf39bc1c9877aa3231dcc58f921b20893e665848b0723fa089410e8f98a44b2c7c6e391af1b5e1dcc91291909cdf39bc3bd4db99b7249ca841d0b90fde420a7ddd1c5208931ce3bc857118e53efe08b902d1e4e0d046c95281960e411263bd11b1b7249cc47f80a318ee239c56c928098db399483b4ddf9bbe394a8abcf1f0b3e40748ab8c5d013e04ec95d8c6d01713f663b88a671bde26e462b87692546274c6e7923b146e3a1c824906123da36c46dc9273133a26d44e78dcd268628cc71a90371fb23c749368dbd1d1240e4578911525e6356c8848ae71ca62bec7ea8b1720ce35147ed8e791b5636dc6b68919122e10fc21d8fbe9cdf1de47378fa51f7606fc5f48a271b7a26b43b18d87072a0e2c54f8bcd0efa4b5c3b88af119d216142b888ff0ece290407a92211fa245b46d88def1372315c8bc92c31e8205840b2876914ce3a2481c911106660cd45fc91bb23363d3c4998db90eca49cc951899d13a626d46e78b91139e48ec6e68a3726863a1c51990491c6a418481b91ed1fb2445478e926d1eba1dcc58f8f751b8e27743af92f3204a356c7a3910923fa46f27aec6c90c363d727a7c45321ed4b0e8bc877919d2161447f85710ece48846d88fbb037e361c3b1916d01ea4b5c3b886a315e20e2c3be8bcd072a2a7c15d8e6f1f4a2fa4513818322220ccc19a9315022a46cc5fc875f0eca27748cd9025226a4b0c67a809f20ea025c7a78d691a9e46ec3b48a671b76470c93989331cc2398c6db8b91163e444a67ac0bb017a0a3c97cc13b25f13d3e6c3809f20ea4bbc675cd4f238545e6290876499d31de496b87710d4639bc6748645203133a63bc92d70ee20e2c3be83951f7606fc73787631b0e03d46ca8f411b2e14843b24d9587161df41ca87791cde060c8888ee524921d9405a8e050e0a148409d8767231a365296bc38b0efa0e543bc8e6f0ec646d42c292d720fa3d0467481610ed21d94290914e99d31de42c2877d0ece33a48bc870519d6104c20a8f4f21ba33d437590f4a5af1de43b18fbb236a16141c5877d072a39bc0df8d872222))))) (q (q (q (ReplayFast.packedGroup 6 0x186c71590769d3b35dc0ad81bf2206401c0c1833322220aec1769155204e4d9475d52cf9dbe3c8c79090bd21ca1bd462a92cf1d393aee88182bb05da3b7c8aa907d037e401c19a83331d7634cc6a38c3d02de46a46be90e5263642cc36392c908a233e2872cf231d473a8c85e50279dbe0d549a88f23217a1bd462a92cf204e3a766a48c4f1d3a409488e822d21c93aee76f8ebb212230f4699835526a23c8c85e822d18aa4b3c88ecde1223a3ba275ec77b037e440c3b2900703060cc419a91110576406475e92570ee244bc61e91a91afa3622935d31d0ef61d9415d81bf220649ac8474f139a6a0fd4789526b86620cd488885210eb2376462590191a2e1dc434c915524d61df49af87671eca060c3b4907d1e823c6474b909508e61d0c7408c7b1ea231a2935d12f059e0b2c0c18c7b1f2205ac239876724d61da2847d31d0ef60cc488891b50ee2312e3ac8ebca63b1dec0df9103263a160c2c385750ed63c443b380f9028a020c62592051b1d4c763bd833117d20cd419991110eca0aec0df8b91144e36f488189ad13ba4c743b58aa11e2203e40ac8bcd264a056c6c78d77211e1c643a9882517f21df47d58d3f1cee48ac75081d10ece28fc3b48a670aee4a8c74491b51af640e404193650ee22bc451b818324b23a6c743911b2092418488a8f9f251a31841aa9351252a3b7c37a8d990ee63d147b480bd1a3a33fc67e8cfb0b9e32c485c90bb20ee337c7a28d4f01061da43be932521f613c42758e3708a219647358cef1b3e435c39f912322421b7c26792cf1f2938de6a78e3725ce32247358d9d1b3e44943a04d1d9a9e1dc43b390fb1fe241cc68e90d72172103c2088d429b333b7c3b882bb045a091c11480e71b32031c97890250efe389c01a8d1d1d894a3653389dd0ed24a8c6bd8a371d0e412483088ff264a0cd4199911125064994699928d007204f40b791090ebe264c4e99025133a41044da92f114664bcc7138e351e96354c81b8d371b06323430d8f689f3f03e415d93650ed20cd419981bf2206378c3638f2326a23e7c1a98d331c4e05bc6f6508fa63a1dac88180f91b1e3c44992877b0eca06fc92b908f0aee1d9c91591f30ef932160df818320fa444419891c90ed24c9419a82bb22061bbc78a8fe31dbe31a47c88c7b190a46a474b91b123ba112c7f284511a26352a8f9c0f90ef606fc88180831896061c92187710d4647cc77d86ef1c963b7c3b98df500b64602847d1030ed603e46c7877b0662495c788932502b244443b282bb037e46d4041877103061a8c8f991e30dde09fc72587671dbe3e443b9908f03920bb48f08df4a63b20642c285710ece1dec19a808301ea06fc6258165231e1d9498e907d236a1dc419891110576440c29086a321b63d343be91c91e82469c76f861b05da1dcc6418c851e4646a47f192c91d2d3d363b285210ef60aec0df910306aa4a547918edf0ddd4b8e2c187590d4a4062618cc3101cd3e7e15d81bf22063c8477990d898f7060c8488c7b1f3d375e897877c9eab0aec0df8f551cfe40847c84fd79fae375a7d5cfab1bad369e6d38dd6a2831a5c8a04eb7a5a60baa6fac0f50106440c15c917f1bea0ba463480e7050a3ada916d22d25c54bee97d87709f4b3b7c1744dd79bae38ec7d24da993a6315a6e9c99d1add4b1e24987790aea37dc70791409aff1d9c98a84a324b235fa901c75f00b602f496680e7240608c49634e859d0a374a8e6c7671a0247329a1c6c30d9a38428a4c3c50d52483a7d6cfd51f5a41bc8a4523b9d5e41cc6698f389e3b12841e98d80a3db1d941eb8d88a45748ac3b5528391ca239c94191da98f331d463c92f49acb4b8c6b28fad2069475e3b28d81227e3d148eb90b71dfe4adc3b84fa98eca12846e8526b8a4249aa821d1e90ec9373e3b581bf2206495c6e8c765226a401c6c04e819bc63c827e3c3d3242243fa823c08f007e060c0c28e5e9f833a4c870535fa2220cc49af4d899b121d927dfc3531f7d45ee1a9835522f537ae3b380971bd535766ae8fc09b13360487d8d091c4d3b0e76185e11c4d486690c8762a2ef2c241138b06a537273c82f929b237e3f3a8f0c2c923c1486690c91769ba7374c6c48b95208e3f1c7408dd0a2934b8c6b2503f838607fa6c4cd89207d37466e8914898af315c6e74d7b9af6410a869cc57208535be6b789ba9bdf37bc4dd51099ade26e26dfcdef137136de6db8dbea0bb41748844dd59baa434a6e9cdd31f5135866b091ec9abf357c78e4dcf9b9e48ea821d043247537366e69342a08341049a152e78ec24b9c8484c8d991a36a2662cccf19894b5e35292d69cd339a43b451aba3561d82739ce730ec13e2e71d8f8a9f7f3efc3b352afa55e1d8a968c80725a13c663ab8f18a3071f348c14fb7a6223eda846d08d0ec54d469a8877aa6934d243b54f53a4561daa6f0cde3064149ce992815c9dd33b7c12a4c3198623ba297ed11125f9463e72191faa5d71a6436286eea42b1dc4579921525d536b651789b51b593b568328ed4a1432bfc9368af299d333a486d4dcb9b9642828eac70123a9423628f908c99c333848c7506fa0de434a830d06123d933a63a286f8a29b2b9c5708ae916022bec972caf725c9487e8fe9044a0673b7c7595031a06234e27f1cfe321b54b76047811525b932be7e78e789ee33dc46579032a02f) (q (ReplayFast.packedGroup 6 0x3b7c0df8f8b24ae1bba629c77b0576440c0df8333066a314c7d38f210ef606fc7aa931d051e0aec88182e91dbe1bbc3a9877d24561c5c322877104a246d46688773100e3dec3b18f111b1e3a8465d8c510ed21d949398f4502be360488f8d7f1aaa3782629cf7b0ec63d548da931d051e440c3bd82bb05de0ba46298edf037e38c46168d8f1fd602ec6228c511c36306c966877f235201443b2875f1e461284377872321453dee8da931d051e1dec15d910305d23b7c0df8f7b1f16495c3774f7ba36a440c7aa8d8f1aee3c443bd81bf0eca4c747bd828f05760ba476f82ef1e461bbc38b87530e461df419a922b20423cec0e187671a8e1da48d5864319a234d43b98f451b024c5463d92590cae3f949688fb3082a118a8d5d31d051e1dec0df8feb028648ba7aad1b5263a0a3c881877b05760ba476f875924ae1bba639c75518e546d6041876b236a1d8c2c1877b1eaa1d9c8d5875922c946ae3bd931d051e0aec3b591b50ec6440c1748edf037e46ac7364f55a63a1dac3b291b50ec6160c7aa9315214638cc7524e6d8eb239b27aac76b263a0a3c881877b05760bbc0df8f5503061df47a08f28a36b020c3b5931d051e1dec15d910305de06fc3b291b50ece15c4720877d204239343b4835723560cd415d81bf1e764bbc0b591e9030539363b585710eb239328dac7650ed64c743bd82bb220606fc8da87691eca4b7498a875f066a44d46c08de3235639649228807212a37728dac77b066a1d943b5931d0ef60aec0df9103236a491440390951d4946d63b5931d051e440c3bd82bb05de06fc8da91ab1fd23d543be87551ce13fa698a90431fd146ae6f18f20a36b1dac98e828f0ef60aec88182e91dbe0bbc0df8723100e46d405d8dfb23561dc483a92cd0ebe39fc8d4877d0b3e3c8487b8de3045a115c70f531d81064c743b187650a3e1dec1989111190a3bcc971876b01f24c743b18765057606fc35291cf0ea61df491583570ece1da42ba91411bb242cc25184931c4e3c0487d924d24a542ce3b190af0976154c2a88f01216649346c051cfa63a1d8c352877b190a0db4198911125c61dac07c8765057606fc88191cf23c61d9c788922924ae48ac3b48f8d0dde1df468d8edf20060ba48ee8e4b23ae1dca642c0830ef606fc971876b01f232143a9877d24561d9c1989111263a1d8c2ba910305761d9479186a50a3e0cd47d4908d1aea4b1c3b580f9057606fc9b28ea119764ca43b4907d09e6441487d844f25cd35d63af931d0ec61dec0df92e30ed603e491587670aea0aec7978771225e00ec9978d810ee635f41008d7501cd3ea63bd8331263a1d8c88881bf25c61dac07c8c850ea61df491587670aea450488182bb0eca3c8c28f8ea119761da47d4931509464964713924f21f53ea6971876b01f2440c3bd81bf05761d94791931d0ec632147908e310ea61df475087691f521d7c9aa87711b1e07440e793650662444491587670aea376470291410d4a147c19a8333241e4cbc8ee913f238e1dcc07390b7240617bc95b82ed21ca421c6168247227132163bd82bb220606fc3b28f23263a1d8c352851f06620cd4199911125c61dac07c8f8d23c6473c37787671c0a346c76f8f111b1e48a491582e905da35dc04182890ed21df47258c850ee2400c3b98175202e477485b80e723ae17bc9668cdd1f06424a971d31d0ec64b8c3bd531da63a04543af93150eca1dec15d81bf220605f4625876b1e2203e499291351b9e1d4c3be8ea10ed2360479186c706a640b46a98e629b9f4c74625876b01f205f43bd81150ebe4c546e74c4b81ea1d643b2852122221dec1988c4b0b0a345c0df8765263a05f408a875f226a05d498a8e0b26be1df46c0909f1a16389c8178769261a0d5c6cb8f1f1f41382e888877b0662312c2c28e2d1c0a345c0df8765263a05f408a875f226a05d408b93150ece360484f8d0b1c4e1da470591df1a8a364a625c77b066244448da877118961d942b885210ef60cc48da877122223d3494e8767037e1d9498e817d022a1d7c89a8175066a4c5415d91030d46409467a907518fe3c8c6c04f4d8efa1d9c888877b066246d43b8931d02ea05f419a86a319ea025c7a69074a63b1d943bd81bf22064444198931d24d63af43b580f91b1e3c446bb8145027e051c0ad8dd90d4a3814712877d24561d9c8a0870d01061df40df851f066a0aec8818183259e0b3c79d82cb070230f479191a91afa4902967c1bf03061df428f83350666444415d910305da45541778edf0ee24b3c813835306fe499475d83c518d642048388d371a92313c7808fa91d1a3a2c2e987729d7b49ac98e87591d7949069208d810946389c7ab4ebd8ef61a9480c526b810603d498e877b066244443b281bf220649ac3b58d8f200e376475e877d1e6a1c14712875323921d9c351869924ae48a43b88769208e389c978875e9d7b4c743bd833122223764702876b2206363c6bb8f1102b206fc3b2900703060cd415d922b1d4207443b387690e0a1c2c3868ebd104a3a743b891b522aa44bc1c082cf05a60b5c6a38c3d1e4631ec8d48d7d23ba43ec2788e2709d612cc9648d130ebe1dcc7118e2b1a7641dc30e86171d521e04205846b1a813a763b481bf2206401c0c1833505763a741c082cf1e763c8c63d8d47187a46a46be91dd21f6389c9648d130ee6) (ReplayFast.packedGroup 6 0x33ac8fd4c658af6331a8cfc289233d33d61ca877aa43f1dcc58f921ea40b04540438039240a060a92bcd8324ad4aa683d8a26a34b24648d289169d3f1dac07f83911d3d4ac603d92b0a5cb4b946d7505d810e045405e818b1abf1f1c0c14deb8ece318403d8deb02ca31343e3813b03054b965748ae115fe4b9290dc1d503ae486a6abcafd15f64cfc57052d7a6220bba770c7351cd54cae2cf875721ed3d965fc8fd698af449c7934cc79da61de2939d2730ec6160c7698778a48b01ec7c85273a4e606f43bd52738b7a16e42d785bb24e6440c3b08ed30ef2160c2b88585248a03fc3b38be9198e315c3fd844d0ee61dec1ca8f7b0ee21a8c3b28d7d22061d841e7875f0072021c88880bd189a42140c18f65031a061c105907d0ed2441499585050a0213b485b8ee10ded315e520876701fe2e4451389ad1fa236fc881893111fe48846d88db9133a26d44ea8c57146e36f474390530ec21dec5fc83950eca27748ec83d72082060c7b28f7d0ee62c7c519816525ae0cd43b48a6725e62bc471a918f2376489c9519049206e47146b68d571ac2357c7e791151cf23f6c833905d208a3f5c73a8fc32551331e66383330ef5331e2de85b90b5e16ec93991030ec23b4c3bc85710b0a491407f8767198e1dec1ca8cf51de61d9487d8de318c933d68818761248a43ec1ca80ff0ece1de46f18765213e1b043638c6519ea0dbc86c8cc920fa456c0c1835526ca3ff2663c77b0b7a16e42d79273144e440c3b089311da61de42c185710b0a491407f8b91135a1d9c7e88dbf11fe48846d88db9133a26d44ea8c57146e36f45208e8720a62fa41ca8cc70ebe00e478b808726aa37ec19a8c6f189a46ec7d381831eca2bc496292d7196e1da45338d6d20921d944ee8e951f9e355c95185031c964bcc7b68e79263a1dcc58f90371fb64d348e28d611abe419c88a905d17f241147eb4d5381fe3fd41768c831c85331e1ca85bd0b7216bc2dd927322061d8476987790ae2161492280ff0ece1d9474a8cc70a0612cc9378d5318ca454c0c1916d1eca3df496b87690ee233746f68e26a2a71de43b08d8700f6023477b9341222205dc8a982891cba1dc43be86a31f864d3272ec28f1c86472472e8e27217d31967908e6518ca0a9c8ec918f18be3e426a9c39501fe1d9c7798cf50ed2389c2798d530d1e456c1aa83531a6e4d6c377916d1c863d6c8ec4e958eca0e5407f87671d2a36048c387731bc61b1c15b8f211de633d43b48f3722b64d941aa911e99eb1d9c0e09182a48b03fc3b38779262a045408b87650ebe47a41e78de3230e427c3bd81bd072a1b243638773222205f40ba8335056e3dec79087711de6491435190db19ea381483a8d8f06be456c2768768a23f3ff47c852738af63b4c3bc4d8f839645ea7bdc289049648d27aac769244e4a8c6ad4fa785660a9c8c74f4587ae41da788d2111e2143e698880ff21f13c466c086cd1cc53db688d8db92212274c820899d136a273c6d98a351c6a415c51f8a311fb648847b64d5b94ce446c6dc91091b52274c8208a39133a26d44e78db3146a415482490612076412c81c8a2f20ae40dc6c18aeb209a42843b38a4124424bcc6b68d5aa4ef4c4403d9290a47b34cc952923c9ca345cc3b28df71b4b369467f8e50a47b05bc91e4d078ef21c3431b90ac9f370bcc3dc82eca0c73f548318f9aa523390c9485299866a1dea75bc2b31d6d4ace1f392b2a4b70f1492d526fa4de4a62943d2870ec14cd66d88db92212274c8208a331c6a40dc6c1899d136a273c6d98a2f20d641947a58ae71af628dc743904920c236f4825903915d641348508dc7242a394c9629334a50f3f949434d199a32360484f91871a0e3fda880c7651b0244041eb92770ee548260db81bd24114946928876498fb1b2498c4c5998b231848dd82a518f93b4e198877aa5134c546c392889f93128499480810ebd470678f8f3b0efa168c7a0859f23823f2476952579e963eea80fd01f0ec94aee71a9057148228bc95d8a26a46b3df40219234a1331dc485a90990406386c75952178812103478952a1a542485c3b38fd10ec538e60928e390ec548361e783f11ded4a6694c920ca4df13d493750a195d6428290cc7630926128c90c4ed9a27a0bba64dcc9b1db1420e27687711d8645ac8415129a20641ec3bd52fb851e0a3414492faa6b71d9c04b87671a6e3c9c9ad4e079f0a381c894535b82e64d6a7b6cf6d1cf14c6630d9318a5ef273c7e789b6a12b42547f792f6a4bb3e0486582090ee132be835906914823f6c7c48cae9c0f35247574c538d1e452a98ece2f1dbe1bba916ce1b189944ce89987789ac73c7c0f58d96a3cf479c3bc526d8ee6471458f8db3146a38d48279061222a28bc835903724be360c7a5926d1f762b9c58a8d6320de3f6c916513b9f763f5a841d0830ee130c6618913aa207440c3bc83310ef534c669890d8a2a70ba41778edf1e76454c3be5103a2061dec0df82bb263a0a3c629872110421dc4703876b01f20ba492e8edf0ee61a3c34c92571e224c943b286f31e8a3fc28dac6f30eca48ec7814e0781ea1d9498e8c5310421dc43909103051e49743b986c90ef60aec17485211ea206fc7a286990d1e3fc291dd23b1c0e43fa629cc53264a440c7888c530a421d92629c0f50106314c8da931d051e1dec15d910305d2))) (q (ReplayFast.packedGroup 6 0x31942908ed6a4bb07047664c31851e30c2640d1bb190234ca7a4cf4924ba40ca831ce1b2125495e3b385752399483690687609cb7396c3b550f7a1ee49cc2e54dc9837a0e547184dcda08237344ef92a3139d4b965e68d0325563d8497252c181721ee405e5153988e3ab2881ca9f1482289c4d687631fa236fc4ee90d3146e3a1c881893124421dac3b0877d0eb2396c47f8db11b7226744da89d5208228cc71a904f20c2076473b8b911b7a414c81c852102c21dcc79d9153054a0d8c9608d6d1f9e417c6e48a2f20d6497c8288f4b1b062bac826925720c61df473b8fab17221dcc3b18bcd1f360e2c5fb8c8d071e4582646cdaf191a2f1479392809f373e6c8bf8de31f4d418e199877aa4af26b45138a4122a641ac828925f24ad415e37a869b227d35c63b284931ae140f66bd911b1b7235b46db8d6f13a6410451c903d136e273c6d98a3520aa4124830903b209640e473c8fdb1462415c81b8d8315d641348508dad20c640f473c8fdb20ce39ec7c48a4098b7316c630807b23f547463bc875322653b3676681fe99bb4b6c3be4ecd9a1e42a2886ce652219343e6878764a4cf44449334ff7a13e461c7fb50a5a32e428a68cd0a31a324292687ced32222343c36487730d821b1c3bd8ecd0ec633740f981e703e207b493993250ef21d6435291d11de249547718d9319a205dc7574d0f99ba1dec766876303e607c493993251a1e1d6435290af2222499c83d91030ec236048808e029a1f3b4c3bc4e619dca0ba2766ccdd0ef63b347308ed30ef13b3615b8e011d99398693981ed03e207cc66e91110eb21dec9928e6120f63b4c3b991031a1e1d849b187710d463b948af924905d2404c6fd917f1a461d7c7918d03079e427c7318cd50ed23c1c1ab8ceb0ef94d8e14493629a1f44443ac81f303e249cc99286990d8e41fc93382e8986b30d46994cdd83e607c40f6932519ba343c736929f0eca127c3b18497095e12b43bc87590ef64c549398d1518c63b7c17482890ee244447724c639afa1d7c3ac87650dde3c0c351877d0ee200fc6318dff0faa37943b04c639afa1d7c6318f5f07ae3f9c6b34d158ef21d6468a8edf22da0ba294fc7651cda127c3b184af19ba1de43ac8d0f0ef607cc0f89273264a380494f8f791a2a3b7c8b692ac9cdb33743bc87591a1e1dec3b281f303ce07c40f69273264a39b43b1912b1d923b7c37786f3267a34247008ff09d93440c3bc93250eb21d9470082b721f61dcc98c877105120acc7008e650ec20bac91a84731d924d0484e92890b120dbc3b4816b238144ae73687630ef21d64939912b19fe33f46888d091c8a1bbc1478fa4a257440c3b087790eb21d94895877307ae3c3c174921d200a3d42787c7790eb245b2895c7790eb21dec8bf82e9051e44ac787877122223b92787c75922fe0ba41768c6922061d843b293151ef60ccc140804308e63b24787875f0402422c1eb8efa9e1f440c3b084730eca0f3c97883f124de389c77b87691e1e442c84a9182a1171d648bf91030ec21d9498a82011df61fcc8454efb8eca3ac487d8ff11a7249bc71386f71f0a3bec6aa923d1c8e3bf472a508b840235f48b38d6721164a9464391c09cdb1de43ac877b24e639b43528edf1f1a0ba414790149f1b1d9425192730ef21a943ac8f8d0eca38047f891111a363bb2687c7651a1e378c66e87790ef607cc0f881ed24e64c943ac86c90d821dcc83e849f095a125c6fe87630ebe1a3c88892671cea452c01f91170ee139d63bc868f0ef644449338ee32266479c668877d0ece39d477a507d8eca33740f981f103da4c9436087790eb2343c3bd931524e641f498b91d91cca0cdc6a98f22a62f1de43ac8ec90d921dcc6f1877b03063d043be8e75056e060c7a0877d1e463fbc3b393651f2141f688187610d921dcc36087790eb2140c687931524e616d423982b722220cd47918ef31aa6060c8d6907d21b20d5c1af93169aa71de4043807b0ebe354c24c92111dbe314a6ffc7591bfe45f266ec3310ef5401699e8ff09bff1d948bf8dff200945b6147828922561dc47f88efa9d5f1a946e080b524cf0a3c9334c31869e38926e0ce1b028a4cb2698cbe91fad34b66968d30a62f4c5c3be4e39932638e44ca4d0199f634049504d5795ce355a6f2c75f1bca0aec8108dc1186149de0469276998b33143b44f11a2e63c4272dc5211cb53d8e6718f629b3741f46cd5225a142489291dd23b1d5d420e2799082998b12e46624f119e221d927afc38b1ebd3f1e7e38764a07f06c481f5009a0121de28a0d1410ef1473667d91cc9e3b3c743b25149a2921d8a8ead1d50ef13e9e7d3877a98e731cc3bc4d639c76358a97ec28f25f93d8e6728f62995f15c46634c1d9032331a64cc583198d38567178e14a37f3e248df8762a46344249188dd29f471d7c0298fa2992b35f43b9824b1b6a0f3c64a875f0402044c6528d370076326460e4fc19c5e3f028d2d2fb01693d8e7b191a50ec14bde71a9057148228bc7c492f71b6533d63b58cf5215536b66db8dad195d454e3b3816123e948f63b48169191648f2716c6431c59396e6378e5a986b30e461a4e499dca392299dd0752675426678390989d2b0b8c17280b4996f04440b18d5e9f4f1f1c79051db9872476a637c585198d456e16582a705d933ae6c39111066a31cc92487670e06) (q (ReplayFast.packedGroup 6 0x1d9429087791b0234248b6531985121dc43be838b1bd6390c8ad917f26321dca648c7650a4232447a4877a99231d942908ed30ef232443b9901b00864c643b8501b8eca14846488773135a47a472d8f1720364c146268de9153e3c5c72d87650a424c145208ed317d21de451393190ef62fe473f8f6b0ef937a63b2852123d2343c6f490e099231d9429091e91e2e32448c28d971a1e43849828de9810e1d7c76987790eca14843bd81bd241a1df46f48fee9b2f1d942908e5b1da61de478b8d971bba4c44626917f18ba0a948e082f0a30b1d9429080870ebe348c75892511da61de402180b10ee245fc66e877a99231d9429091e91cb63c5c80d8c91260a02ea648c7650a4200e43af8d231d62494402187711da61de4056917f0ef6337615b905b19b9406e72d80b501724c447da8ddd203607bc0c14f178ef63c5c3be838b19213c5e78b877b19321d8c60e8cc7195e31948c2918299231d942908c6518de331c60e8c99195e1d9c3b191e90ef63c5c648875f25e249447c28d231b023ac493987630eca49bc3af8d231da62fa45fc8fab1a7e1df43b38fd1135a23fc5138a9f13ba2e4473b92991eaa3d845e68daea5331df43bd87670eca05840db81d906ae06bc94c8c5f251247d48818f3b1ce60a9c96b4f8586661dea648c7630072021c6fd8d5f01724c440c3818b031a43dc72f8c911f0a021c65b9239066a449a78bccc7051e1dec6328ed317d21d942908c990ec647a46379273153e307465789dd050a0a243dc87711e2e1d7c69192f12562380c6c0917121ee460c2c4877d213a3bdc6f5838b1cca0e8c1d08e0d26993c5e5c88bf90ef61d8c3b38fd1135a23fc5138039010e41747988f171abe397c8dd81611eaa4c747eb838b22b5380e701910118de0a243b887b9051e1dec64c8763195e31943b285211a4649449788eb11b024ac427884eb22e23b0c84190c31dbe1dcc645877d1bd60e2c9534c8b85121dc42908c1d20b54ac63b285211a463ac4978925105121dc464c876318ca47a46578767183a1da40b081b725620ccc721926f1916076482d877ca3071d9429091e921ee482478f859f1e82060c3b48333010e460c3af8fa124a249bc978518597f21dec6328ed317d21d942908c99135a32bc5208767144e1d549398a9f1cb64c446fd875f1a464944758905b1ed737ec3af92510eca348c62d8b911fa2488447f89dd0ee2010c7be8c4d011a39fc8dd8de91ed63f5c6c4918514d24cd28e0c08d00f605ec7fe8c832381317e62f8c61248947969888f7a986b3bcc7d34fef8eca348c9288ff11f093d268888e5b1da61de46578f49260a3fbc61a83951a1e326c8f2876920024924776877126aa1d7c70a8773207f0adc9b14e158eca1b2470a932ea3cb3fbc61a87651da632bc72d91111a1e4794982903f1f861dcc7838f111ca21d7c3b18fbd25fa37ea7e1c3950ef20adc9b18fa70ee21a8c7e18e60a07f3fbc61a87651da632bc888839523ca326c81f93051de60dbc0d08cff23a6389c8778d930d8243ea67fc7651cb63b4c3bc8caf19fe33f46848da50ee64d8c3b88c7322d61df49338d6a9a1333f46fb84b31a121d8c3af92671bf53fbe81f91110b4616747f79276a3cb1de434791e49c2b3fb498a8e150ec540fe65790f7207e377293bc77d07164c4478f8e5b1da61de46578f4924ee323473f91ad05ba0acc97a8fc5185e3a4c77651ad9cb6323473f838b1da64d947fe91ad066a31e293bc77d07164c447698caf1e92456c93b838b22b6396c64691ad25b60acc63c4f49836e06f43b287690ed616742908c358ed632bc6cb505998b64702742cd6d1f9e39e47ed90671b8e3f546ae8e5316263a148dd92bf20b131e678f90750ece3fbc63c8c349c533b647144da59e0e3692852c7630d5a4292779cef30ef537c63698df0a2cf348c3af8087022a459a770c76924aa3b82906c38d03963b3281ecd230ebd495e92b8df6a00f1dec1ca90069f373e6c81e5129a25248326d6cf9b1b59325664a8f4899d733ac7a452f79f364bda90bd2171e914ace9598f48a4a349447a45287a2524a1a7b6cf9b1ed93d567cd8f551e914cd67a48f9b2669356e7cd8d5aa087410c7a4529b9f364a6a8f6d1ed1e913f3e7cd8fce9b6f3e6c6db4db99f3636e263bcf9b18ed3f667cd8fd89e273c4c7a45167a2ce3d226bcd1291af1426e894909a9ce744a473952c5a58a3d22727ce4f1e91489e9138f48a3d347a47a4523fa47e3d22662ccc51e913e3e7cd8f8ea387470c7a450599f364162741cf9b1d053fb67f68f489b6b36d47a44fe59fca3d2275fd1291d7d39b632c8f489c5738ac7a450cfa252433a783c3d71e91348e1e78f48a0270fd47a44e0388ea3d22880c46d1e9142be3ff8f489d5f0f9c7a44d93888a3d2292ac4351e913bde8948ef6a13b44a484e4f459e921dcc3648f449de33d243b286c907ae360273dd2192145372e6d98dcb13be4a8c73c503f81fe343c2ce85a30ed21df41c8903e9d232c7c3028b1c9cb73d243b2847318de14842e58f1f1cb61dec64dc1bd250135ae1c08e12a24f449c6b58fef0ece41d464d8e90a5030e5407f8ecca2c303fc7664d4da2523d246c38ffd1a9a433a646c28d1c913e6e89489309e9344a43b052cb872a4b2a8a6cf4b229a36ba7c0cf811e9131e62d18c78a0671dac2908d969daf) (ReplayFast.packedGroup 6 0x378c3bd8d271a5e1da44128c1f1de63ddc64d4c1f9df21da40d982b71e413ce66bb81e30382400479c80b4994338bc35190ed0ee21a3c98a92111c8e1d7c6508201010e34dc759908506ba08ac7904d2f9df21a643478d391c5e1a8c87687710eca05640ad877b264a34bc0de907b22ce398c98a92111c8e1d7c60f8201010e3acc7d19085048a1dfc0c1822b01de3a047698ecc9a5f1d948b38eb09a4f3be43b2877b0d324c943608d270d461dc43b2868f104a06f48b38d891fe21da47bb92809a4f1d943608e2f0d461dc441293251a4e34bc3798edf1d660804978875e9df332443b54e39932a264c71c8ef89da73bcc6bb927aa2eb1dec809c6a506621de292dcd7d1e0e496c3b94eaf9d5e404c8ba520b856e482a6e5cb85059a2e0a70cce771c321df27c8d2a51f21417e82f8dca9e6300e47984c9199221d9c3b2877b0a423b4c3ac8f489da73b4c3bc4c9199221d943bd8db11da61de479f87631932148477286c90ee60adc9829363229e1da4125828925b61df49658e3f1ac64c1c352919f1cb61b1c360833523463d040db8d8d1cd2399a6d8c7591da61de272dce5b0eb23b4c3bc4f3f9e7e41ec3bd4f3f9dca0a24910876519221b243b9877b056e378c6da824b17221b1c36092a117f214844ee8a271da60cd479f83331b7a1de45f48e5b1e9223fc5208db11b72374c4ce90d3146e3a1c82993132376482c3be8fd723ca0e5454f903918ba0bc498890f71b8a4cac9048f1f1e8226b43b48a69136a4b6499d9049266a27544e78fa120c248cc8208db324de2ba45198a2f2576427c826906b206e4c548328d832602060c7a58f5f243e3c3262eca2713ba1d9464886c70d824a849108f3f1cb623fc6d88db91ba6434c51b8dbd0ef614847a48a411d0e414c77282890d921dcc19a931323ca0e5454f903917f23b4c5f482b70496482c7eb877d133a1de4199804317222c7c1708df3189a31746418d691f9e26dc4ea9041146638d48279061268a4d244d6929b1b6628bc835905124be360c7a58aeb209a32029a2c77b0b3e4d1482c51e599221d943bd86c90ee60adc772824b24161df479f8e5b0666378c2908fa705e6479489b90f718ae4632905c38b24153d7e8dd877304962e4405490751ebe44ea989c07b012e4c4a772d11115e23b949398a9f13ba1d9464886c70d824a8492489ad1b7e434c6328a27146e40ec6578a411d0e414c81c8c6f244223fc6d88db9133a26d44ea9041146638d48279061222a1d8c3bd8cc71da62fa43b886a3183a1b243b982b717222c7c5fc8de30f8e0ccc19a8f991bd63f5c97c91bb1eaa058496c89cf1b6628bc83591fd1e4e3a0c5348cf7238a313483a80350082486c7334e839dca49cc54f8caf148227743b28c910d8e1b049509249135a36fc8698c65144e28dc7438c6f244223fc6d88db9133a26d44ea9041146638d482790610ef60ccc5c88bf90ec6331c7698be91bc61b243b982b70f8e0cd47cc8deb1fae30743b886a325f246ec7aa92d9139e36cc517906b20a2360c8508da71a7e1df4578903b20a640e488a8521244e4cac6b68fcf24be3d2c5738d571ca63eec9728e831c863edc81851fd9b7e36c46dc899d136a27548208a331c6a41446c190d3146e40ec74390532072413c8309115163e1dcc8fe921f19ee3d2c534925f244e3b5a97ccc6118be316c04b8165189a0a3c97c4deb8ef60e2c9b28deb26a234ca7cccc910eca1dec7728c650f8e307465792490ec61b243b982b71bc6148498890f71e3e3e641c5917b1f4e317c0b28fbe9f333b9460e87650a424c4487b8f1f18de03f40788c910ef6319419a833315e249cc54f89dd0d8e1b049509249135a36fc8698a27146e40ec6578a411d0e414c81c922111fe36c46dc899d136a27548208a331c6a413c83091150ec63b4c5f487710d921dcc15b8b91163e2fe46f1877d1fae167c7a0876914d24cec7d382e1170633dc8e28f9923f145ee3bd833506661f1c1c593511f4e34cc1a1917a9dcb49243b187710eca14847698f3f1cb64c148888ee51bf61d943af8d231cb614849828ed31dca316c3bc8c910d921dcc3bd82b70d8e1b04690877d226634e4908909f19d64d72690cee5260a0e2c9b29237066a34ca924c77119321d9464886c70d82148476987790eb2396c98291110d521d949248ee5232e4abc6fd875f1a4612842748d211fed3b5e6b68fcea6771d9c1ae835f267548fe147828922861dc2648cc911da61d94290923f0ebe3b5c3b18f3f1cb6444478b93051c9237ea76bced30ef2324488887650a4248fc3af8f171e7e021c76b91a499233b4c3bc875919213cfe76987590ef1324664887630eca148479f87691ae2396c7f6875f010e3b4c3bc8f17260a4d543b886ad2222469497d92491c36471c95784a309e643ec783877322fe33743bd4f3f8eca148464887631fda1d7c79f87650a423fb43af8ed30ef23c5c98a91c7010e44448d2ce5b260a469279fc0870a421dec7a48f3f1abd32463b2852119221d9c7a4877a99231d942908e5b19223fb43af93191bf6444497d53198eca148478b930499231d9429091e91da61de478b8c91051e4c640598fb5250a438298ccc910eca14848f48e5b1da61de478b877b1e924c648a38d230ebe00e4043905d1abe36447a08d0f2065451e1478e5b05121dc47698f17228e)))) (q (q (ReplayFast.packedGroup 6 0x400e3a99002a323444419890daa1373c1c84d50d7999a435a7cdd11b1b724424869903b146e412c81c89d3208228cc82a904920c241346b68db725ee40dc6c18f9b232230a461150d78ef60cc4648876b21ae1da40e081b125021dea809c7630942404c76550d78ef632443b581bd21ae1df439a876524aa1de469387731a9e0e5415b916126224cdc92e90ab21de4c9427991b10ea637e4363907f24a247a43af8c691f2146c63b290d70efa1cd492a8c910ed606f41ca91612622497499b90ef09e613b485593252362349c3b982b706660cd488887791a9e338c67387631c1e3bdc9169075186215d471491fb1c86317c7e490930ea637e486d86c720fe42dc70291dd256e3ab46528c46a3f7353c83a87650efa1cd492a90ef09e647ec76e8d870ebe348c7f68d0d1bf138a63be8ce319ce0a3c391871f1c5130c698882b722221df43bc8c31255e3b648744ef78ef233442c38e24a2c332443b590d70efa1cd492a9161236235dc64d51618eca49548b08ef71a461d7c6988115207a357a698cc910ed60e540de8e3122c234c45338335264a1d8c3b292551dee348c3af8bf91722349c3b982b719221dac1ca81bd21ae4a8c5f48779010e03fc99493630ee23f344d587630eca3bdc6918d4f1d8e324455089dd144e339c6718e191ec623fc8c792bf1f363f5a8b0cc911542289c4ee8765254635ec51b8dbd1a62299c82590391a4e1dac1ca8d4f066a3b1c0de90d724aa2fa458f8f63223636e46738ce31c32361c8b0818325121d7c8948ebf11fe33c45c88e3101fe35b45fc8b09189a36dc89681431ade27546e687631b5a28cc97b905120ca41548278d611b063d2c82690451fad4586648876b21ae1df439a9255236235dc64d52899b0e32443b581bd0eca060c08a87630a3e32443b581bd1b0e060c08a87632512349c3b982b7066a444486b877d0eca1de46a791611b02461c84f8de309da383c7d78f33193603fc83a8033003e006400e81c70392463c77f8ec1221e309c7e5516199221dac0de8d87030604543b1928921ae1df43b287791a9e338c6738d2322c232d47998c9b0d4a101c70d8d771ae6424c9078ee1199e366a8b0c7630ef21a947d74d3199221dac0e08c9aa1af1dec648876b0396326a693cce519ce38ac3b28f0719221dac3bd8d27248e1da40d98c910ed6435c6988ce519ce38ac3b28f071a4e491c3b481c122c1491e92a90ce9a4f1dec86b8c910ed634c46938769038206cc8b04d278ef6435c648876b1a621d946718ce519ce49546939311248e38c47a99337264a1df439a91b125123bc2923cc910ed606f43bd4d31872a0e5c1c88bf71a61435e86b9247038232443b55247a48e32443b552478ed249543bd90d7248e33946738e2b1a9e338c0e58d770efa1cd482f85ff0c12180c30390cd227a0e5415b90ef1cd64a1c8678d2519a64c448578d871db24554993828f051a1dc470d93030ef1417e3b490d703961df439a8d770ef6324492a8ce519ce38ac67181bd2362417c94390cf26224a2467a93251b01417e7838764a1af1dec64d8c910ed542d692a90b4a48f1d949238c910ed5491e92392550ed2070486b877b036645826d6c763135636b2896c9b5136e26ac7e88fcea48f32449234faf8ef21d8c2c390a30846389285acf0719ca339c7158ce3216a349a923cccd1e0e33946738e2b219e1dac86b80ff248e289c3b48ce519ce338c69390af1f5e2a843b590d701fe491c5338dbd13ba1da49518d7b146e412c81c8f63223636e491088ff1ada36dc6b789d3208228cc82a904920c241346718ce7163a44b470c8763135a3f444da8fcf1eda39e482f90371fb628bc6c18b9120d23b527d7c76b21ae03fc92387691ec648846728ce719c6349c85788ff1ada353c6268aa10ed6435c07f924714ce27743b492a3144e3d8c88d8db91b6e35bc4e9904114664bdc81b8d831b7a35ec51b904b207241548249061209a338c6738b1d225a38645c890451e9641946d689ab028a37243bd50b5a15e433a86bc3950ef548061988778a20b13cc6bb859b220a1ccc90050b1992242c266ad2b71949333683d877aa67f274c8205115a0f61dea633c0ff1dbe319a619d3250a42382261fcc3f18663a3287ec80f21f941368269115267e2ba27e3c5750ece48460e59160a40f3f9477b4cfb99f64b9290cd219240d40f66c38087207a3bda923c76b036248a28fbd1f724421d9a95bd2b7248d349e78392869ca31d947838e509df344443bd8ef90d324c943b288250d1e1a8c3b88d270ee61b248f68769066234a48758c9b1a0b34143b28f070d924c946bb81e30382070c80087670efa48ec05b8dfb016a1d7c6c392111f8e334c6668cd521ae42d405185d90822103c7d78ffca4771d9c2bb923aa1d73be43b286c91a1e4c943798edf19363a7c07f82eb246a35dc0e090010efa43ac3b392d30aee38b2694c7731e0e1b24351868f104a3be434c8e2f1a1e4c9469c8c9b1d3e03fc6bb90010efa34a49a38f031ea23d6c75990cb1f024cca9a3c8250dd24d1a693cef90d1e1d943bd86991a4e34e46a48d2f0ed206cc19991671c5e1a8c87693151942391c18f8efca2cf3be46938d2f0ef61a643b2868f0d461dc48b38c1f0ed234e47178825264a43fc6698ccd19aa3ddc79c8d87010e45fc84c4f7799363be260fcef90dca) (q (ReplayFast.packedGroup 6 0x3754674877115e23d943b98b1f21fa398c3af8f311b9647149368d64a1fb1dec9928c289ecb1d4c3bd8c7d264a30a2674cc251a721d8c7cb877d0ea648d48f187671fa21dec1ca80ff21b640043b292a3244e415c5c889dd17d223fc4d680431ef63df41448773016e1b246338ce9170a356c7b24e27984a03fc3b186990d46389c3b890fd1ef64c543b98fc10d924c948f64e63a03e398a6c3cc25192234e47cb877b199a06f45138d87246a2fa43b18bcd01fe37247be876513ba1dc457891b30ea63d4c5c88bf90efa3eac6fd80b5017634fc73b8e9f1cfe1d7c0a1876914ce4094917922725460ccc19a93571a6631dc6d751b3992230948d987671f2e1d8c6c380ff1efa1dc4351877b199a37249928765072a06f491a8c7d0ee6478c147863726b202d405d8e132386050c63a8d4f245e0cd469951b3984a3e5c3b18d8701fe3df43b886a3199a1dec64d8395037a48d486b920524221d7c3be91b32385434e8698a371d0e41248278a691c6a4a8c99f8a3298b33bc43b94d8b984a34e48508e7717221da4951922714ce415c07f88ff133a26d49798f4b15ce394c7ea90671fb639e47e78d6d1b16316491b4f979f2e1dea82bcccd144d44b66db912c9a7332445504c2599221daa84fd04f20c143f63b290fd213d3fde2628ff6a46b0cc43bd520b81fe482c99e87711dbe48d2905c6a30dde31f476f920b0ee532563b893151de2360489f8ff3192933866708813184939ee3b1851f1cf5445614691149aab355477887731e0234e46c090570d3642dc6be8edf19a936a60d98c910ed546761469114a5cb1dc457892e4a22b44443bc8c910ed606f488a87630f7246747a9877919221dac0de87b9222248343b3828f23c61a8c1448770a2831de43a991c8a22b324488a8e9f0ed14456648876b037a0e2c88a92110ecd445688a8779051e32443b581bd07163f1c35291111dc6147c8a08b9119221dac0de838b1cee1ee46148e9f242232ec7a98da8a2831de428f828f222232443b581bd07163f1c8a08e510ee60adc95b913f1c4e378c7918f011cae3bcc29890d91aee326a95bc779222232443b581bd07163f1c3bc851f051e450472887730d4a1b1c85b92b71b0235f480f875f1aa232443b581bd0f7230a46e080872012421268cc7631a46128468c4f539ea61dec68780ff0ea61df475087691c760a243b88285051a0a3c0ad93250ece06f464d8cbb258a450c8e88f111ba21d7c01c811522b631841998e431a0e4d44114822d21094b166878aa113ba1dec07f87530efa3a843b492a31af640ec5338a3f1d1240e4142827f258a446c6dc87672462274c8208a391d0e4124830904d199a289c5198e35206e360c0de828d17d23eac5fc8d3f1cee2e4471d82890ee21a8c5788bcd02b64c947e38577135a23fc7c789b525e63d2c6ab8cfb1e221d7c01c8115010e4b0496a8333187245448ad92651d2a353c1aa93511e461bd47468773163a3c1c7788ff11a2641dc73691f7208a36bc5e28ca306564472822cd7b223636e491889d3208228e4743904920c228cc71a90371b0642846ab8b1720de2b9c81d8e89207241348228e8522ee46fa746ce8d045e313c9124f538ef6343c07f87530efa06f47a95189a64a1a6436386eea0b73c0482d5001836640047665359a6b2021c3af53598ebe4d648c48770a6b30a3c07f864526b146263bd82b7072a0a3c12580ff05d138be71786a523114b863bd85770d1e1c2c3648773066242b407f8cd0a03f348c363901e9cc7348c7314dd1837a4b541999009999a289c98a87791de21dcc15b80ff037a0e54648928113ba2fa45508b9126c61dc435190090efa3eac0e581c31cee28fc6e8875f022a4b8408987631356428c8a490a51d1e46bc7c483c311fe0a3c6ec855517f2239c69f8fd91f6137463bc8ef10ee60adc7888dd123ce48fc7c58f22a3a3078c0f29325010e01ec04683310ebe348c78891d1247e1df473f8f3b1ffa0bbc7098edb1cca1dcc7a285d91a993ece198925925aa062419a923f1f653c466918f110ee60adc9b18771204a398e731849918453ece38591d11bb23ecc3be841b1cfe476c05d50fb9aee078c0f09325262a021c198925925aa062487d8d2309661264611870b247e37647d9841b1bf543ee98a81e1010e4b540c4833506660cc401c815b1aee078c0f2932518c243ec15b8e8d26c6313c3b886a320121df48a88f3b26ca0bbc699828f06aa37647408e051d4543ee98a8039010e0cc419a92d518c2496419993250ee63c1c36490fb1a0e1dc41448df324863be43db8e172012435476f930b0efa41cc8978d1318d9341e3b98c6124b21a8c68390090efa456c79d8eaf054e39fc9a88355051e376470290bd194631548aa911c9d5f3c1c9328e43216a19141778eaf1cca35e2630cd4718c230e461f926524861dcc7ac8f12a2b7456c93292911eb2351c61c8c3f24861dcc789c771216a3c4a8a8cedf22b64a4461c8c3f248645426d4cc911542299c51f92a3244e446c6dc923113a627748208a27146638d481b8d831b5240ec744903914723a1c8249061209a2f3498a876313561a94251849309423e241988f610ebe26745f49009010e26d47d5925925e6495c8e68f4b0d8234b493f8c2316121bd45fc8e911cf9308e7138f0121f5426e85a92b3213530a66488dc90ed5) (ReplayFast.packedGroup 6 0x39449a192b4a3e31a943a991f0a25f351c8975003a0061df2908d21118493f1e7e38c24a20b44146124d399a723e6a87dd0fb18494b869708c24a6b34d646124e859a723a12940d281184932466488e9e9ab734e46ad5229992248a2915cc9124553d2e69c8f4aa15f42bc7eb4cd199a23092718cc911c6135de6bb8c249a7f42bc69f4fd59a723f527facff51849418e6488e309a3f06c46124f6f81fe30928a6c1e31849360e0e58c249ddb0e3461250ab992242aa854cc912151428e1ca8c24a6873c1c9a184d709a636028bac76322ea428a750d111215a20a480c4da9a40232446128da9072a1d9407f8ea10efa3bb48888c709ddb3094648875301fe48a43b386a5222247c286ec5750e0a437291ad2351dd9437691a90dca1b748d486d4ee3a46a3b8a856d2352159483e98a920ea65f40dc9974ce199c21d9a68ccd190ec936e67318764a0730cd43bd501fa03e1d92829cd3920a640e2825cd39209640e288dd11b1b71427e69c909e9cdf34e47374e3d9a7238f2679cd3919e540de0de8c249b4f30948578d3914ce446c6dc8767148248840e58e351ada369c81b912d1a7e360c979914ca3e348d48f851d5a46a475438085871ede02f468f9062a41f483c84991530ecd42be91a8be898e330943bd81bd184a31c485790cf0ed21dec91a8f97200e3764906877d0ea647247128fd11e0e1b246c48f150852426a7e8cd39184a31c485790cf0ed2401c3bd8dd9241a1df43a992352392398c3af87631f2e38942bf8115135a489c88d8db91fa226744da92231482277482b92f31e96299c951910913a641044e78db3146a38d481b8d831af640ec51c904b20723a1c8249061209a2fa43b982b71d9a1b1c34c907f21b61bdc3a28b8517f23f5c5c88c691f763e42766cc2518e242bc86787690ef63764906877d0ea648d48e48773056e401c731875f0ec604547668d7725fe1dc4351905b1fc63c8c779927b010e4b527f1d1c90ed244fc7f18cc8a5ff1dcc15b8763022a00fc97f8d49191e04847808e071cbd38966128c71215e433c7cb877b1bb248343be87690ec6401c3a992352392398c3af8ecd1c4a457c3b88115007e391c0c2808725a937666128f9718e242bc86787690ece1d8c80392350aee37643858e630ebe0454911877d0ef6467492e87731f16478c8af8e2e9f171d7c15b83351f16384c1748f211e7a3cec116822925724b5292ecc91184a1dec7cb90af0ece31c48678769246a401c2bb8dd90e16398c3af90ab1d9a1d8c87d8ef0a19f30943bd8f971b52433c92e877d24461d9a857cc2518e21dec91a8f97051e190c4038cd10ee63c1c36490af0ed236a480390cf0efa1d4c800925d1d9a3bb43b38d770d3246d491d8edf243a3adc71050cf99223a82857cc251f2e31c43bd8cd10ee61b24783863b0c860a3c84d8fe5216a42bc86781bd1a6a39947ad90071a8e0bbc75892eb0efa0cd479d52eb8ea64bac7815223a46a15dc91152ff8ee61d8c08a8333049600fc97f8d37063e32ac7d34dcb9b963eea638c0ff18494bfe97f87629f2f32446128d391f2e1dec0de8c71071a27743b28d87246a2fa43b188ff179a26b45c880ff20ae39dc8ce8e9f2422401c6fd8dbd0ed2299c3b38a3f0ebe489c9518e091c9e3a24691901f1a0634048a08db920723d846df899d1eda3eac86989b5206e2fe483092f31b0634fc8268f4b1b5e355c6c592e519ce33949238f7b1c561dca7cbcc91184a3e5c3bd81bd18e20e343b28d870ec60a3c07f8e9f242232ec64d90071bf639fc3b487670ebe38246918dc90ee218fc31b91171fca433c73282ef26ca0e047fe8f23267a47a43918fb29b9332446128f970ef60a3c638838d0eca03fc74f87691c1206f49088767200e1d8c64d8dc91ef63df43b9808d00f647443648723241531c63b28c2518e20a3c7cb877b01fe30cc3b48c7d0d1e382263ecc2518661da43b18f970ef60e5407f8c71051e1df43a98c7d0ee2010c7be80b718ce3c143698e0898fb309461987691f2e1dec1ca80ff18e20a3c3be8753222e3c143698e09984a1d8c0de8dfb200e398c3af4c33984a3e5c3bd839501fe31c4147877d0ea636a461992811c121dc43518c7d0c7e445c37787731bc60adc7098335186a4b4c7fd4e09992230943b18f970ef636a4940839501fe38246198c71051e1df43a980431efa02dc63391891e06340c77c8f051a0a3dec3b94ef99922309404680ff1c120a3c77c4c71992230947cb877d0ea61dec91a876323921d9407f839518e21da46d490011c124a0486d86991d261a8c3b88f7b1efa0a243b98d29011a34148754c71984a34e47cb877b072a415c07f8b910efa1d4c3b289dd18e2369c91a8be90ec623fc5e689ad244e4a8c88d8db92212274c8208a3320aa3c1c6918e010ee62c7c3af93630ee21a8c8f190db0ece29048008fd124423cc48698e3514ce26746b68dcb238a418481b89b51f9e356c6c192f31cf236bc8508f4b1fb640d458a8ae720ce3eb282acc251a72415c7cb877d0ea61d944ee92a31af628dc6de89ad244e446c6dc910913a64104519905520a640e43bd839501fe2e4491a91c918e2369c5f4876311fe2f3471391e321b61d9c52090011fa248848698e3514ce26746b69061206e26d47e78d83139e4bcc73c90a11e963f6c6ab8ae720ce2c5c7ea8d5d1626))) (q (q (ReplayFast.packedGroup 6 0x1d946488769206e3bb4908876718524c946f792011f8e436c9408d19265a48643af9315257a441281fc77b1c623bb461493251ede37bc81f91ef0ee61d7c3b286c91e3947be8f793549c6338c44ee87650efa48046f78b9120ae333486d8dbd1a3e1da4533922725461ccc88d8d7b0ef62fe451b9351206e4a0482588ff1dde0a24142877115e2444498485750ece29049108e871ada39bc6db912d209a44244ea8dcd1466428c98a8df70926128c62f92ab1d5646ec5e68da6a14738c468f87690ef640dc85192f71bc63c8415b8df10ee54bde68f8a6720ae27743b28769254635ec51b92011bde1df486d8eef22224c242ba8a411d0e39bc9138e310ef64d4447f8767244235b488d8db7221244b44ea8dcd14664bdc67990a125e63d2c6ab8b1715ce36f4825904d05122bc414290371ede147c94090a317f233345c88ef31fda4cbc6c0875f0ee62c7c700920520de3c8464989ab063e38e474290ae9ddf1df47188d1f0ed21dec81b8def1ede1d9428f90a321b648046f887530ee60adc7778f209a3f3dbc3be92011bde347c888877b214648a48f887669c631d9471892a31b521da2718cccd20ae2e443b28da90ed2489c4ee877d240237bc35287530a3e1dec9a89037214623fc7188f6f250235dc76f8f0523122fe481c86d30d9e474c85791111b724a843b38c5b0ebe356c90289aa9dbf36a43b4877d240237bc3a9877b1be21dcc15b935111fe428c35289dd1af6415c51b92272236299c3b28edf1fea0a3c86e8767148248847438d6d1b6e44b4737910913aa37349798bf9146642bc71a8cf31e9640ea6f8c7651bde147c3be92011be2394281dcda914ce27746bd903b20ae28dc825904d1dbe1da43be92011bde1d4c3bd90a326a240dc718928118a235dc7b788ff0eca147c3528ccd1722489c15b903f1fea0bb46348771051e0a147258c450c42186486e8b1f1b961d9c640922d189a3ff483a928318be05947e48145185647548888c97232226ac8498db91c0a34e4662920f18b635526d4cda90ef5436e90086a51bdd437690090dd1bdd316e5c291bb0e8a316c14790daa40348043bd4def9bde44447cb4defa6a21dea8f7d3510ef5442688491ef1bdd40fe7b7903ea6a34d446d48768a6a348043b293512222428c6385351a6a21df4888920121ae47c43b350d7a6a21df43b292010b0e435c3528ea11bce4c44668851f0ee637c47285351a6a240dc77692109bcf379c322863b0c861dc49599207221a36d29a8ceed206e379c9a88767222248048f88fab25c22fe469f52e1a2221d94900876725c2161c5c88e77233a147c5e692a913ba4a8c6bd8a371b7a28fc7439053244e446c91889d3208228cc71a909f209a3e244ce8eed066640dc83d82cf21f626ac4da89cf1b6628bc8358e3d2142371c92f8fcf1ee23f4c8d78c9120c63dbc6d792f31c2640847a587731c022b9c85a917522e6485490b8e10a4bf4aa44ee8d7b146e28fc743911b0ece48c44e99041146638d484f8f89133a26d44e78db3145e41ac71e90a10eca36f4829904d0666497c73c8f4b1fb6394c8338fd51b52299a87dd1110eca48042c382cf0ece4b843af919d0a3e3bb481b876520c64a047b790fb1c263162729c2cf172239dc3b2919d0a3e2f347768ae71ca636bc9ab84a31fe63dbc177507ba2221d94900876725c22e448ce8bcd25524a8c9138333066a41ec81b8d33254a404a970c7650a3e398c9708feca54b1d7c9528115030630e401c8f6f2371404e73b87650a3e27746bd8a371b7a28fc743905322361d9c91889d3208228cc71a909f209a3e242c389ab20261d7c95f92a51ee236b47e78e3d24be42847a58ae724b636bc7298f711f9e39e47ed90671faa3244533525b8eca147c5e38bc526ae46bc36884a30d8e044c90c925b1b013c867798f209c23128c6fb8e110e16434440990de9bcf1d946f390b106ea378c9008335246a191431d87711e0e426c9158772a137147c84d90031de1426e85a909b1a6a4c44897522ba40248d47b78cd09e0f36a43b452359bce48042c392350ed21a947508c910ef948d66f391112402161c35290ad1bce147c6f39111240248d42c3837706e2378c7f68f070efa48ac89f87730ece1c2c3528ee31ede44547c593151e5e3252783d2010d4a3a8289fc37706e2484291ad2351bc6379c88892011b521da489f85871e0e3a843be9115215a40641bb837120863fb491587731ede3e2a915ce510e161c243b3909b262248aa783d0191bce48046d487690b0e42c41bb8de30c761c5c91a8fed1e0e4d6426a8773216a426c67093112456400a91ac51f1bcd40666f18de7222248046d48769227e161c19a90b106ea406491a851f0c8a1dc431d8da90ed23fb49ac8773216a426c7288d3526221c046a38dd69e0f378c6c08f0726b21dca89fc6a10d2e136426d913e9bcf0dc4888876518e24802858c371216244443b28c71240142c685886a5240142c68588da90ed142c685893252402190c1bb83712222378c3b28c711fda161c80c8ea10ebe42b43be8de7229a360c3b3870b1ca21dcc88a8f8b262a04548528c949bcf4804321911106e21d946388587215a3814750877d06ee0db41ba8de7222a3fd416f90a8a16348041bb837122221d9463890b12156161c6bb851f21f145d699287630aea45d47838d81228a) (ReplayFast.packedGroup 2 0x44543b2503fa07e1dec7188c910ed240dc77692110ece30a49928def24023f1c86d87651cc61c2c88890aca07f0a3c6f78e3119221da47b79201207e1dc431b863f232e3f943bd9351206e38c477692110ece30a49928f6f1bde48047e390db0eca34646fd875f1a46128480f8ff709d134663bd8e311ede)) (q (ReplayFast.packedGroup 1 0x3dbc6f792011f8e436c81f875f010e4d543b891170eca46746fd91971d6a39ec98a86c124b2472a88bc77b26a23dbc81f875f26aa1dc47188eed222e) (ReplayFast.packedGroup 0 0xef64d447188c910ed240dc77692110ece4a046bb8c29264a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000100000000100000000000000000210002000000000120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000100000000100000000000000000210002000000000120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000100000000100000000000000000210002000000000120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 97, 112, 117, 188, 224, 241, 252] 0x1002000100000000100000000000000000210002000000000120100002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
