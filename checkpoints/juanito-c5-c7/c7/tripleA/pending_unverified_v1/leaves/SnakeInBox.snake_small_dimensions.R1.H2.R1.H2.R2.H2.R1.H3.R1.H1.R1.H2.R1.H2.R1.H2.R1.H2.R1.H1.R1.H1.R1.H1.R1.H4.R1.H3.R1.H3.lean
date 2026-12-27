import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x820e418829)) (.fork (leaf 0x1c62ac51883) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15623c45883) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xccd92242)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xb45612c0)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16e25c43817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12789e)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1c236450899)) (.fork (leaf 0x1d22a4538a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xd7da8248)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023c4778e9)) (.fork (leaf 0x14a22442883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xbf57723a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xf21d42c839) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xd2d9e33a)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1021fc3e841) (leaf 0x10f617268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11c808)) (.fork (leaf 0x16e2d459833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x4c018)) (.fork (leaf 0x13e2744d893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe75c738c)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x106605262))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023e4788e9)) (.fork (leaf 0x1762bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xdd5b324a)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13222443885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc5d84306)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf1ddc256)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc3a839) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1021fc2083f)) (.fork (leaf 0x1ca2a452885) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x19a2744888d) (leaf 0x124641274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd0599244)) (leaf 0x37c3005f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb7567236)) (.fork (leaf 0x1e230458831) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1b22844c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1288a0)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22a452829) (leaf 0x1766e52a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x13a2644a815) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e23a4688b1)) (.fork (leaf 0x3105209411821441004) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc257d23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x5209404805)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10216d) (leaf 0x12b8a6)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 2 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 5 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1c23746c861)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1021fc3e87b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a22c44888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd55a3344)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14621c42883) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xbc5712e0)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x64048)) (.fork (leaf 0x17626c4981b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a424829) (leaf 0xea5cd252)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1fa2043e86d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xb1d5c2b6)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1816fb5f4)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xdf5b736c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226448889) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xc958b240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1151a1) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x108175) (leaf 0xf45e1258)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 10 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 7 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf21dc1c837)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13a23445885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xced96242)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x10be10266))) (.fork (.fork (leaf 0x10c14b) (leaf 0xb65652c8)) (.fork (leaf 0x1e2304588ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1422644b895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1da394718a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1e23a4588a9)) (.fork (leaf 0x15229c44829) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x110a1f)) (.fork (leaf 0x16a25449885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xd9dac248)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4778b1)) (.fork (leaf 0x18a23444885) (leaf 0x11662526c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc157b2f4)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1be2844f88f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xee5d5254)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x116a2b)) (.fork (leaf 0x1f22043c869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ce2a453827) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x2023e46c879)) (.fork (leaf 0x16224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xd45a1246)) (leaf 0x1822f450841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1021f43c861) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbb56f2dc)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1298a2)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fa1f43d875) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x119882)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x13225c49817) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xde5b524c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15226444885) (leaf 0x11d633270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1822844c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12c8a8)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 13 2 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1f21e43b869) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf21a42c849)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1f23dc748d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xd1d9c336)) (leaf 0x1822fc5e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1131b1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e4708c1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xe65c5250)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1de39c718a7)) (.fork (leaf 0x104a07) (leaf 0x105603262))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xdc5b124a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12e23c44887) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc3d802fe)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x5a09406805)) (.fork (leaf 0x1822844e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 2 4 (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18210418821) (leaf 0x19a31446885)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1a626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xd65a5348)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x12621441803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11d80a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf3)) (.fork (leaf 0x1422744d88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12a8a4)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11a804)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2644b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe05b9370)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3103205409011221842008) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xcb58f240)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c628c31823)) (.fork (leaf 0x1c62ac538a3) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xf55e3258)) (leaf 0x1fa3846e8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15626c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xcdd94242)) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3783f) (leaf 0x133836))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xb55632c4)) (.fork (leaf 0x1e22c4578a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc788e1)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe25bd24e)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1822f45089d)) (.fork (leaf 0x1622a453889) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd8daa248)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x18a29442883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc057923a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1f21e43a839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1f23643c859)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622444788d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x123896)) (leaf 0x1822f458841)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3c841) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbad6e238)) (.fork (leaf 0x16a2cc51893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x5a034)) (.fork (leaf 0x13a26c4988b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xe7dc838e)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1f23c4748e5)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x107145) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x13225c49887) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12681c)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3e47a875)) (.fork (leaf 0x19226444887) (leaf 0x138840))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xc6d8630a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1822844c891) (leaf 0x1478de))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf25dd256)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x19231c24847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc7a879)) (.fork (leaf 0x19a27446885) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd159b244)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (.fork (leaf 0x10e1b1) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1a2334648c5)) (.fork (leaf 0x1d22a444829) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1aa2644a885) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11221404805)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xf05d9256)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1c234450861)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x13225444885)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd5da4346)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x11621441803) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x107151) (leaf 0xbd5732e4)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x78070)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x107169) (leaf 0xeb5cf252)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1622bc5388f) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x13225c43817) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1922a44c889) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xca58d240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1422741081d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10c175) (leaf 0xf4de2258)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x106a0b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1021e420839)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1181f7)) (.fork (leaf 0x19a2744688b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x122814)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1d638c658ab)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11b806)) (.fork (leaf 0x1e22c454891) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1b22644b895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe45c124e)) (leaf 0x3a0380688ce19832048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217428821) (leaf 0x12589a)) (leaf 0x19231444849)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4748b1)) (.fork (leaf 0x14a22442805) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2a04c02803)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xeedd63aa)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 14 7 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 66 [68, 82, 2] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1c237c6c861)) (.fork (leaf 0x1f21e434859) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1d638c35863)) (.fork (leaf 0x16e29c51887) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1622844888f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xd4da2246)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1021f430841) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbbd702de)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x43)) (.fork (leaf 0x1b62744d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xe95cb252)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xdedb636a)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13222442809) (leaf 0x11de34466))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1a624c29813)) (.fork (leaf 0x10e1a1) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xf3de0258)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 13 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3846f85f)) (.fork (leaf 0xf21d434839) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23dc6c879)) (.fork (leaf 0x11318d) (leaf 0x126645488))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xd259d338)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1021fc3e879) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb9d6c2d6)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4708c1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe6dc638a)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1021f43d875) (leaf 0x105e04262))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1762b45582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1aa2744a885) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xdcdb224a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x12e23c43883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd212414809)) (.fork (leaf 0x1422744c821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xf15db256)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d639471863)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1422744c895)) (.fork (leaf 0x1171a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x124898)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x10ea1b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe57523a)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e07c)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xecdd2254)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xb3d60234)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e25c49817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe0dba372)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x121812)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x720dc14827)) (.fork (leaf 0x1c629c51883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xf5de4258)) (leaf 0x1fa3846e89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf21a41c829)) (.fork (leaf 0x1c62cc51883) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcd593242)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb4d622c2)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda19431825) (leaf 0xe1dbc24e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1f43d83b) (leaf 0x130830))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15229c52829) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13225449885) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xd85a9248)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11221441805) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbfd7823a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xed5d33a4)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 66 [65, 68, 2] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2a453887) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x2023e47a879)) (.fork (leaf 0x1422444788d) (leaf 0x13b846))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x1822f4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021fc3c861) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x11c888)) (.fork (leaf 0x1762d459833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe7dc8250)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1fa2043e87b) (leaf 0x106605408))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc788ef)) (.fork (leaf 0x1762ac5182b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xdd5b3364)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15226444887) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6585308)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12223c0880f)) (.fork (leaf 0x1c22844e821) (leaf 0x14785e))) (.fork (.fork (leaf 0x10116f) (leaf 0xf1ddc3b6)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b875) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xa213424845)) (.fork (leaf 0x16a2b452885) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a27446885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb7d68236)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e4788e1)) (.fork (leaf 0x1b22644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xe55c3250)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10117b) (leaf 0x131832))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1622a444829) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2644a885) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdb5af35c)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3105209411021441004) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc2d7e23c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x9211404805)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10616d) (leaf 0xefdd8256)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1c237450861)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd5da4246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x14622c42883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xbcd722e2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x143856))) (.fork (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xeadce252)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23c474869)) (.fork (leaf 0xfa1d43685d) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xce12423807) (leaf 0xb255d2b8)) (.fork (leaf 0x1622bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea3545a875)) (.fork (leaf 0x19226448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc21741081d)) (.fork (leaf 0x1c629c528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x10a175) (leaf 0xf45e13c0)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16a2a452885) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x112a23)) (.fork (leaf 0x19a23445885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcf597242)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63ac718ab)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d662ca)) (.fork (leaf 0x1e2304588a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x13225c4a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1822f4588ad)) (.fork (leaf 0x1622a452829) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a2644a885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x12581a)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1e23bc688b1)) (.fork (leaf 0x18a29444885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0xee5d53a8)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1c237c6e861)) (.fork (leaf 0x1f22043c839) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1f23a46c879)) (.fork (leaf 0x1a224447889) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xd45a1340)) (leaf 0x2023045e841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021f43c841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa213424811) (leaf 0xbbd70238)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x60040)) (.fork (leaf 0x1762744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219424829) (leaf 0xe8dca252)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3685d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb0559232)) (.fork (leaf 0x10d1ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23d45a875)) (.fork (leaf 0x19226444885) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xc8589310)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3a06c0a813)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xf35df258)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 10 3 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 0 1 (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 19 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3846f89f)) (.fork (leaf 0xf21d434859) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x19a32c2684b)) (.fork (leaf 0x10f1a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1f23dc74879)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xd259d244)) (leaf 0x1822fc5e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb956b2d4)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x2023e460881)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10817b) (leaf 0x105603404))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a2744a885) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b1360)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x14e23c44887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc458123c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x11e21c07807)) (.fork (leaf 0x1c22844e899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xf0dda3b2)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 18 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1ce39471863)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1b23244c889)) (.fork (leaf 0x1161a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x124818)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1181ef)) (.fork (leaf 0x14621441803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x7c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xec5d1254)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11a884)) (.fork (leaf 0x17e2bc5588f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ae2644b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe0dba24c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3e47b877)) (.fork (leaf 0x111189) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xcbd90240)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x620b414825)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xf55e33c4)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(bitC h 3 1 2 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3746685d)) (.fork (leaf 0xfe1dc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x820fc1c837)) (.fork (leaf 0x16a29451885) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xce595242)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10614b) (leaf 0xb5d642c6)) (.fork (leaf 0x1e2304588af) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc788c1)) (.fork (leaf 0x114197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea19431825) (leaf 0xe2dbe24e)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622a453829) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x10ea1b)) (.fork (leaf 0x13a25449885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1c22043085f) (leaf 0xd95ab248)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14a23444885) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x790da1ac35061092)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xeddd43a6)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1021e434839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1021fc3085f)) (.fork (leaf 0x16e2a453827) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1f23d46c879)) (.fork (leaf 0x1a22444788d) (leaf 0x127e48276))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xd3da0246)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1021fc30841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbb56f238)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5b036)) (.fork (leaf 0x13a26c4981b) (leaf 0x142854))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x129822)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x119802)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12689c)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13224444885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c230450899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xf25dd3b8)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 10 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1f22043c877) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc216428849)) (.fork (leaf 0x1ca2d452885) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2344280d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xd1d9c244)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb85692d0)) (.fork (leaf 0x1121b1) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e478881)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xe5dc4386)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10317b) (leaf 0x104e02262))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1c2364688c9)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x13225442815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xdbdb035e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc3d8023c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x3a05406805)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d93b0)) (leaf 0x1f23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 2 3 (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 15 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x20238450861)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x18220420839) (leaf 0x19231444885)) (.fork (leaf 0x10d1a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a62cc4b893) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xd65a5246)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x14624c42883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbdd742e6)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x73)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12a824)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e23a464869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xb355f2bc)) (.fork (leaf 0x1de2c45788f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10218420821)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xf4de23c2)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 10 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x10e1dd)) (.fork (leaf 0xf21dc3a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16a2a452825) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13a24446885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x122894)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11b886)) (.fork (leaf 0x1e230458891) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1422644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x128820)) (leaf 0x1131d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x15229444829) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xdadae24a)) (leaf 0x1a232444849)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c4748d1)) (.fork (leaf 0x3105209411822042804) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc1d7c23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10a20c02803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12b826)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 12 2 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1c237c68861)) (.fork (leaf 0x1f21e434839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1021f43c875)) (.fork (leaf 0x16e29c51827) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a22844888f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xd4da2342)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1021e430841) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc214424811) (leaf 0xbc571238)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xe9dcc252)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x108609264))) (.fork (.fork (leaf 0xae12423807) (leaf 0xb155b2b4)) (.fork (leaf 0x17a2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13e2644b817) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1922a444885) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1141a1) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xf3de03be)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 10 4 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 3 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1f21e43a869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15229c51827) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e23c4380f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e244)) (leaf 0x1822fc5e841)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1021fc3e861) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba56d2d8)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x42004)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021f43d86d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c4708d1)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xdcdb2362)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14e25c47887) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc4d82302)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11e22c0780b)) (.fork (leaf 0x1c23045089d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0xf15db3b4)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 18 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1f43d86b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a4538a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd75a7248)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e23bc768b1)) (.fork (leaf 0x114a27) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbed7623a)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x7f07e)) (.fork (leaf 0x17a2844e88d) (leaf 0x144858))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xecdd23a2)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb4561234)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e27c4b817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12781e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13623c4688b) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x121892)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15229c14827)) (.fork (leaf 0x1c62cc558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xf5de43c6)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e483e8b1ca0f341e475c8b06a0f341e48218af6a0f341d483c8ae6a0ff41c483f5075a0e241d456a5071a0e241bc5605071a0e241cc8368aab155a2a845518a9314fe29e44ea8a7aa0ff41fc83a907920fa3ae48218b6316762d1c5b08b4d16962b545738af7160e2c7459a8b1716322c345878b0515ea2b945698acb159a02b42dd89a2a0fb41f475c8b08a0fb41f48218af8a0fb41e483e8ae8a0f341d483c8ad8a0eb41d48378ac2a0eb41c483a8ab0a0e341cc8388a94a0e72a3481f8a8ea0ff41fc59d8b48a0ff41fc83c907d1d72410c8379071166e2ce45918b2520e62b0c56c8ae915f22c2458d8b1d161e2c1c57b8ae715aa2b047598a9515562a8c2c589a09d672a347598a8ea0e741d48388aaf15622a8c54a8f6d151d41fe83f8eb9208641f483c906f20ea41c48368b1f16422c345848af915d22b5c56c8acb15862abc5588aa1152e005453c8a7ea0f341bc83c8ac4a0df2ae48208abaa0ff3ae483f8b0a9d732bf48258afea0ff410c83f8afaa0872bb48218aeea0ff41f483f8aeaa0fb41f483c8adb15ba2b2c5628ab91d722aea83fd07f20fa2b7a83fd07f20de2b2283fd07f20e62ada83fd07f20ee2a7a83fd07f20f62a2a83fcea51d4629da83ed06f20f22b1a837d07320de2ad2839d07720e62a7283bd07b20ee2a2283dcea31d4229d283cd06f20ea2aca837d07320de2a6a839d07720e62a1a83bcea11d3e29ca83ad06f20e22a62837d07320de2a12839ce9f1d3a29c2838d06f20da2a0a837ce9d1d3629ba836ce9b1d3229b2833d0671ca941ae8338e52a0d33944833c9b71c9d416e82d8d0aa0cb416c6845063a0b6341a830d05b1a09417e82d8d02a0bb340482dc9ad19fd41660048a2d0015415e0048a2b001541560048a290015414e0028a23000d41460028a21000d413e0028a1f000d413600489f90015412e00289ed000d412600089e90005411e00089e70005411600089e50005410e00089e30005410600089df000540fe00089db000540f64dc89af139540ee4db89ad139140e64d789b9138d40de4d689b7138940d6446800aa067222c00550319112002a817c887001540b6442800aa057220c00550299102002a813c87f0015409643e800aa047216c005502190b2002a80fc8570015407642a800aa037214c005501990a2002a80bc84d00154056425800aa02721240055011908e002a807c8450015403600588430011402e005884100114026005883f0011401e005883d00114016005883b0011400e3f58006a0031fa40034fff8fce001a7fec7e5000d3fee3f180069ff31f840034ff78fbe001a7fac7dd000d3fce3ed80069fe31f640034fef8f66001a7f6c7b1000d3fae3d780069fd31eb40034fe78f56001a7f2c7a9000d3f8e3d280069fc31e8c0034fdf8f42001a7eec79f000d3f6e3ce80069fb3001c3cd80049faf001c3cc80049fab001c3cb80049fa7001c3ca80049fa3001c3c980049f9f001c3c880049f9b1de40014fcb8d02000a7e4c67f00053f1e33e80029f8b19ec0014fc38cf2000a7e0c67700053efe33a80029f7b19cc0014fbb8c06002a7dcc60100153ede2ff800a9f6b17f40054fb38bf6002a7d8c5f900153ebe2fb800a9f5b17d40054fab8be6002a7d4c5d100053e9e2e780029f4b17340014fa38b96000a7d0c5c900053e7e2e380029f3b14f40034f9b8a76001a7ccc539000d3e5e29b80069f2b14d40034f938a66001a7c8c53100053e3e29780029f1b14b40014f8b8a56000a7c4c52900053e1e29380029f0b14940014f838a46000a7c0c0030a4200027bfc0030a3e00027bec50500053dee28180029ef314040014f7789fe000a7bac4fd00053dce26f80029ee313740014f6f89b6000a7b6c4d900053dae1df80089ed30ef40044f67877600227b2c3b900113d8e1db80089ec30e740044f5f873600227aec39900113d6e1cb80089eb30e540044f57872600227aac39100113d4e1c780089ea30e340044f4f871600227a6c38700113d2e1c280089e930e0c0044f47870200227a2c37f00113d0e1be80089e830dec0044f3f86f2002279ec00906ee002a79dc00906ea002a79cc00906e6002a79bc00906e2002a79ac2fb00093cce17c80049e630bdc0024f2f85ea0012796c2df00093cae16e80049e530b6c0024f2785b20012792c2d700093c8e16a80049e430b4c0024f1f85a2001278ec2cd00093c6e16580049e330b240024f17858e001278ac2c500093c4e16180049e23001416080069e1f001415f80069e1b001415e80069e17001415d80069e13001415c80069e0f001415b80069e0b0a8c0004f0385420002780c29f00013bfe14e80009dfb0a6c0004efb8532000277cc29700013bde0c880009deb063c0004ef3831a0002778c18b00013bbe0c480009ddb038c0044eeb81c20022774c0df00113b9e06e80089dcb036c0044ee381b20022770c0d700113b7e06a80089dbb02fc0004edb817a000276cc0bb00013b5e03d80049dab01e40024ed380ee0012768c07500093b3e03980049d9b01c40024ecb80de0012764c06d00093b1e03580009d8b01a40004ec380ce0002760c06500013afe000806300053af602680009d77012c0004eb98092000275bc04700013ad601880009d6700bc0004eb1805a0002757c02b00013ab601480009d57009c0004ea9804a) (ReplayFast.packedGroup 6 0xda28d3c205134e0814100820d13521a6c3675163a2c637428d2d1631b9d468e8b18dd2a343458c6ea519f9bc60cb46f2519d833a1a2c0a3519b860a0b3a8ccc199028d465e1008240a32b26ac24f89b5137e1a2c37e8730a32741541c4518ba31626c41d8827ea32326f4167847d1e6a40da8c7c9951369463634588d2a31721bc4da5189839e269a8c3c80b101226f418b89b2a30b413c1f482cea30341448c051838b56028c4d4518186420b828bfc8e311d645f623b89bca2f7263c4c1899b137a26fc8bcc44308f545de14089b0a2eb09fc4d8517390e221cc0a05171a1fa24b480d8865207945be4dd8931125e238c475899b22db11f44de516b91c623ac8b4c4791379459e3138111134d45960ad83c302fd458e6e590531b99458647789a4a21f198c887515f9ec63da40c1515d926626ea812c8d511a6407c812903ca2b7206481c51598fe6200481c515791c21ffc3d3515592e626fa8a9c6592079454637289a4a29f422c2a9854d015e453602b899ea29724c4532892ca293268c00b8019015d451e4c087cb126545061f48476a287415444b9142a25f26fc4b78ffb12e9449610081fb04064494897914110ca26d27adcf5b207544de37886eb226d45068a080cb0de2268a8a0c9bf134e23e44bd88e3126a24dc51289a10f9644b449d89730de220847f889a306d20c344ac88951369450e3a1884ea25f080c0fd8201225e06648a1513f91aa26d28a1c9a7137e450c49d913f228240f44bd88e311f2451c49b885d1369451606685dd1345451e4df89a711f244b44d0514183ae26fc4bd88e3134e23e4881869d22621b443678fab2282451c0a2813f13a245144cf5147875e0eb449b89b11fd21f0481c5143a27e26fc4bd88e3134e23e44ba9143207a440c34e91310da23eac8a383af075a24dc4d887d11341451e0eb8145027e27444cf91459342154c35c5143915226d28a0c567134144fe4df897b134e23e449c8975114226d289ec9a70da21b2c34f913b9fda40e289bc9a3019608fa897c9bf12f6238c4d388f9126624d48979136a2731a747d886d0a26f26fc4bd89a711f225d480c88e3134244cc81e869d0da21b3c7d5858d0d7144d64099038a26722844da5131934e1a7431786d0a25f269c47c88e312f624cc49d89a1225b269c3e287bb225740e434f85670d9d44964df897b11c6269c47c9125095e24cc49a84ad136a2174895893b127240f434e86cf1fd226843e28567207144ae4df89a712e625d47f288bd1142256481e8fdb1fe21a7481c86cf0ace2682894d103224f189481e5125934e26fc4bd88e311f212bc49a88651369448e48088fb134e102c4df5121936a21dc3c388d2a23f03d40be511d888a25144df511b830644660a9815b2075445e05681df0309445602f89b2a22726842b385450b39444624b89bea21f199c0ab903d20ae40ea886c2eb05ca40da885c9b51152217446d5109934200f4022899f220f154c2cb5105892a26fa881c9a70c3a1a743685101932a43fe06589aaa1fb26ec4998a61126143ee14189b0a1f323ac4d250f79d2e3a9a87ace951d4d41268248d8ca1e741246c550f1a0923622877d0491b0d43b68248d84a0ef41dc62050eba0ee30fa874d0771879439e83b8c3aa1cb41dc61c50e3a0ee30da83fd07f179942068408bb2a1c342045d850dfa1022eba86ed0811759436e8408baa9d673acc5c550d99d662e2286bceb3170d43567598b84a1a73acc5c1507da0fa2de2868d07d16ed41e683c8b5aa19f41e45ac5075a0ea2cba866d075165942368468b12a19742345884eb99d722c0a864ceb91601410e8218af2a18f410c5785071a0e22b8a843d08715a143168438acea0df41bc55f50c3a0de2af2839d073152543068398a90a0db41b454050bfa0da29fa85ece9914d542ee4dc8908a17326dc22850b7936e113a85ac9b707dd42ce4d68284a16326b413050af935a097a7f1cfe30fde40e2856c5e9134142ae011899ea15326a42218153035607da853c69b0d4642960e689a6a1471bb44d250a1934a080437189a8a13f032c4d089a309ea15342cb509d937e26f423e83390929426e0fd81cca13321b449a509789d6267a84ac9bb11f224ba78fc3631e3e0d9a849c61f0c5240f2848c9b1049e0aa413d508f93621e043c589b3049e09ea844c19902f941266c090491b0541de6199047186941f683c8b5f20fa41da83cd07520f2422283ed07920fa2cd283ad08d20ea2c5283cd07520f22c62846cb0d161e422e84589a30aa22682845c081133e155c4d0508996622cec5a25075a0ea3ae45825075a0ea410c57a5075a0e241d45725071a10e41c4569508795962b34841c0611346145c02e899ea0ff420483f8bb4a1032e9c8268ba8a0ff41fc83e907917462e4459d9081168e2ccc59a8b25162e2c3c2c489a0a1033acc83f907120ea410c83c8eb917462cec5d28b8b210a2ddc5ae908115a62b948418af5160a2c62842cb91171e2d944fa8b66a10741c483a90431d722e445c78b5d16be2d2c5a68b45166242045698ae515ea2c1458a8b0d161e02a42db89a2a1032d345a58b91171e2b2c56680ab0b72268a83fceb320fe2e32759cb7f208a2e0283fd07f20f241f45bd8b7d16ca2d9c7598b17166a41dc5ae907b969627c45a6507796762d1a759cb6716ca2c344f78b0ea0fb)) (q (ReplayFast.packedGroup 6 0x38e47178e2523623844944845d1e320fb478e91db21f649340578043007201444e09047041e06540c981f71eb2068c81d528993620ba464389a7134a413c9348c011836268c65789a91be640d46ab902920b240349448479251e02bc05a919b2106017c028805500ae07940f58257136648c44cf81c50ee2152440689a1101e15a425e859b0cd613b413e8eb11382411c0ca866903063de407784d0a51f26c44d2908b1e3626848ed8043007201142cd8f970d7203bc0bf818300a206544e0528993620ba46e08be91a7e363c63689a5209e36a46eb8b8f16ce43447598b9f210241fc64f89a3198e0f141e4924d1ad62f3c5f28bfd182e30bc83b8c512512422c78d807f13422cec68691db14f2011485f8aa30b3641cc5538f930ad23e5c8378b4d1646315435c9087219e433463480ef20e22dcc5a18c81176e410c86c8b5519362f2475c8b9b16de32ac5f0908d21c2435c6618bf916522f145cc8cd318262d045ee90df19c630ac5a88bf5178233ec8758b6b181e2f6482d8c4f21aa309c5f88d1f18ca2e548748c0b18fa43746268c23192e2ef463090e719522f5463c8c4b197e2fb46498c5d19a2301c6538c7519c2307c65d8c8f19ee43946678ca520ca312466f8cb71a3631646798ccd1a7631c48318cdd1aa2322c68c8cef1ace328c69b90611afa32cc6a68d172092332c6b18d331b36336c6bc8d4919d643cc6af905f1b3235d46898da521e234bc6d88d971a8a46cc6d18d5b1b9236bc6b891a1236a43bc6f08dc71b2a468c6d08ddf1b5a37c48d78dff1b8a381c8b18dfb1bba37b2944c2e9209e268c057919b2106015c0bc817b04ae267c0a18549008a4a244d0528d86c60ba44d8928ba44226d2944c59b1f2a1352930c6e7134949ee19282e306d53e7e7cf89a9205e40cc93d89ab01a649841218a0104814a1e186830f137a293c4ac5283934626a49289282a50b268c18689a905d249c4941c0b503e607e422492819d9e40da93fc36706c60ba492b527da4f2499293dcf9f24da2914391871b1346033c819902f24be26a493d8443137a1bac4d2526ba4d6498a791cf2323f949ee934927b206640bc92f89a3135240a40f98ed7136a49949109279136249c41b28363060e495a93dd02f20524994817902924f240cc92f89a9141e268c93489a50dd626f4186847d06ce0d8c78f8f1324ae494405a8ecf03e149e615889b5244226c27cfd26d205240bc8198f9f13561c6c92f849f137a1bac4d252778ace15dc81c4f9f9352034c39484ad24c2129c4df926f24be29447cf8fc50e221c4c25e85ed24ee17ac7c68f8f24c949de4de86f1134949b68149033106e20cc93689bd12b2293c4d2527591f225e2939d08300be498a938c2e305d24942937c977137d49b6936819d205220d441b902f24c949b681a9029106620d49369263079249a493789a300be19bc0c0526f8bb62682936c835106640a481a867124d249b40ce9083030206141e480eb24d6267a936c835106e40a48179264a4d726cc51c8776a4d3199c0ae89a8a4cf26fc4b88a5112ed499646b89b4a4c71dcc4d952618402080c92fc971137d49764de847b090e0d9a91ec5991341491e923923ca4b717644d1525993b2060292bc31b064240da92ac6d1134d494e87c841f229542b6856830d0169494604a809b206d493e4dd87cb224624ca76bc9a903e63b5c0fb524d820a03e481d524b88f626f2924c7590ec6270a923c2150df626a2922c597221213dc4d852438dd226aa920c5d9061a477a91fc20d043a26ac91ec6ff134d48ee02f80aea4731ee43e19038a46f1f543e88432a30702848c19036a46b09941f283f0a4671c1437e89a701f2068c8c4523181fe040c4e0522f933e135c51b84d0a41f483c48389a6a45b268c02c80b0a457269c0d381cca453224c81e52278f021e2c912c28f1365488e4cf802122ee3b9c7b0903aa443236c52c88d6a43f045481d521d934213d490dc7d10b2d48662ec89a300ae0c3405751ef87960f248f788d2a42f485c22689bea42f24f44a289bd089626a290ac9bb10e2448c49a5213852226ca906d20d13a642aa908c9351375483e8918405137548364cf8ecb1daa0072905c0b7134548262cf89a0a40f269c8fe86a3034e26a2902c9bb0fa64782901c92d137548068ea91c5222147fe3c289b2a3fb072c4d351fb8dfa1be44d389a9034e072a8fcc87910e247de21989baa3eb1a6c35091f383ea26a28a0d141137942260759088a3e31a2434880eb02f947be3c089b2a3db26fc4c188f90dfa25d28f5c30d08ed43e61f590f9137547a64d180b303be06028f3c9b305524796127828ea3c705f40c28ee31eca40ea8f0c9bb10de24b28efc0af134547764d3869b0e121b428edc27b13614766255823ea3af0f2423d51d59152228481e51d38392269a8e8c8b3116a40f28e7c2010489449e30e9126a39b267c28a91cb8e6e133a8e4c47f143a11f28e3c4a10402090a8e2c8ab114e40f28e1c9bd05fa110424f847ca253269c89486d0a38326ec471898d125946fe0e389a6a37b26ec4bf9094a37712044de50b1936626c439c90b0a35f46bc6dc51b9a35e36da8d6d1ad1c2d46de8d68e18a36b46bc6dd51b3a35e36f28d8d1ad1c3546be6d990511b6946b670990571c2946ae4de844908f9454e32d9152a35326f417e847d1e62) (q (ReplayFast.packedGroup 6 0xd9c91088dd033a090411f8a07134e4ad487c91eb08fa0f2424389b3137e4a5c3bf88f913624a4c4dd52b5937a12b41b192b5136248143bf842113660f248f552b5a5260bc4901529389524a4a953c9a7122616443674f79936a21c491052afa55e26fa797cb230af22c927cfc487137d49860eb89ba9f7b06144f08182a06b26d481a866d033a3ef47c692610e52034c4d48f9f1f4249b481790331e5e12b425784a7137a26ec4df92b1048e07444d389a511f21bc452785eb126a17bc43884bf0d321a4a7becbcf0c4e2f42934c62313853cbe0ce872901a626a4120823f2562075c4dd5259a4b2060a81ad029205e40d47e2c9b5253e48827e6c9d701654ab64d9877314aa1dc281ad2610e52034c4d48f9f24da40a48179035206626d4932928b24f226c44d292ad1f9a3f141008203044a4ac44df929713763fac90782ef08760d8c1b28f17250e3cbc1928821206e268c82585c10b7e1bb43789039137a49a4184847313661dc40c1874124b2267a7e2d033205e49b44d48f9f24c2034c39489b1255a28041204fcd9f3e3f347c792610e52034c7d0926d205240bc819900d095a12bc25389bd137626fc37786f1149e268c2f592a524d24a1c2f685ef1fe2074425e84bf134e2684335878f11f2453c3c6929721fa1ffc7e28fe50b2219a481c8f7d1ef2412c34f853ea55b4ab495892a6a567133c4cf52b1840207ec10189bf134e4abe47c9296a55b26ec25782ef08660d94121832d04064aae4df920f252d4aa617789baa54f066412352a592b226f2951c911252d49868149033135629144d19261250e2692950c27d13a643ea94ed29d13614a7e43983af13754a7601e8195033609f4133826f13814a6e8379086a53309b481d522191b626d2930c9ab24c229144d180cf0e361c8c6728f9f24da48844de86eb13494a5e4ba89bea5270bbc1b151578e82455a940c4e9099d48866eb926918362e3c66b8c9f16ce268c4d48df3206a355c814902f206648849408e57251626c469f927d24f6494494180b50166017c028805500ae26cc6b5899f14f2269463686eb1d024a44949836306ce11dc177832d06520cbc0bc817b137626d446d91ed10e221cc4d3820f24624a564e0803902854a4e8688eb3173e420483f89a924a22d2c8678b7321b22e6c8708bcb17ce42fc839927d1b1e369c6008cd7188a331c6578e9321ea38cc71e8e7920b2389c8038e0b093e12a44da8e4711b626fc7438975137639ac43888731d1a483c8f6891917d238747428e61134e321c6e08bfd1cfa28141078211182e39cc62981f1185e39a422490771cbe40dc62890671d923b3459d8c691c9a2c8c5338c811c86433485e8c9b1c722d0c53e8cab1c5e2d548608cc31c4a2dbc5548cd32362435c8378ce31c222e648438cfb21be41c482d8bc720862f8c75c8bf9211a304c5948c2b168243ac5a88c4f16d6319486a8c7d172a325c86e8ca9178632fc5ef8cd117ea33846078cf7184e41948748d21189a318463c8c93194e32ec6678cdf19e6418c68e8d3b1aa2359c6be90491b364a2469a8d4d1ac635e48798d991b4a36c48d98dc92342378468c8d311a92357c6ba90f11b2e368c6d791b51b8e468c6ef8df11bfe381c6fd8deb1bda378c6ee832922c648c46e28bcf235e2f646d68bf11b42302c6ca8c2321de439c6b88c4b1ab631746a28c751a5a323c68b8ca520c232dc6778ccd19b94a4668687451a1d4a266918d2504d609dc4e05281a502269293dd27d24f54a0687c8c011836327c6228b67134626a46638caf1d2643d47198d570dd63a04940928b136234fc93e927b24e24a1417782f1169602d40598b3b137639ac6e0915d00be014402a8057224624b47f58c6d136635ac4cf8a791cc242fc83989b51c8e21c44398be91c3a4a240f88ecf140a40dc4d3831d23da127c1b35289971e43447598b9f210241fc8678b7321b22e6c8708bcb17ce2ff460b8c2f20ee31446c7927b21f239646d38dd71be638f473c90591c4e401c705844308ba11240ee89bf1d0e47b41b3903718a6208474689a7190e0ca4197904b1d923b346348e85041e48c481c8b23190239f44e08bcf0e82433464d8e73207e00e45f08d0f168632ac7348aa100662fe45aa8cc31cbe2a9c13b8c1316de334c833906f1a4a30ac86b8ce31c9a421c8758b9919f6390c8388c4f21be416c71c904318ca2f1c68f8e2f1d7231f45ee8d391c4a423464b8bf51aa246c45948ca9181e359c7088b41197e309c6be8b5119a243a48248b6b19c231346cd90d519ee31845ca906518f2437468d8c93178634d46538bd91a9a32ec5f88d63199e302c6bc8cdf184643cc67990e71b32418c6258da51a3231746d88d3118ea46cc6a48c8f1b92357c65291a11aea32dc6f090f1199a365c66e8da319de36bc83091b51a2e371c69691a31a8a377c6ad8df11ae237fc8778e071b2a37ec6d08ded1b5a37748d78dc522c54a06940928b13614a064d189a924fa49ec1b1836b24a2117418e80b5250207c2910d26919ae31144d189a91d2643d48148e33205e38f48198e7920b2389c8038e0b209e26943758e8124ca49e4946849f095226d472388db137e3a1c4ba89bb1cd64884438887312223a349078feb11f224644d88e1d1cb23a1473089a705d239f41b58e7306520cbc4108e692072397c8338e4d1c86) (ReplayFast.packedGroup 6 0x26a29edc499137d4f663ba89b2a7af1ddc4d953d5a0aa213a9e9c4d1133d42ee89190baa7a3091c4d553cf848a26aa9e6c43b13754f2e21a89baa79310e44dd514ba29626ea9e3c93113754f1611f89aaa787090c4d553c188fe26f29dfc5c513454ef626b899ea77702cc4d153b98b2e26829dbc0b513454ed614989b2a767413c16753b18162268a9d7c59d13414eb600d899ea75723644da53a98eaa26c29d3c75313614e963a889b09f6340bc7d8510f82c2443a7a1c18102fa056c0a98f4320754e8e37489aaa74313b44d0539f9376239c4329210a73b1dbc4d9511da42e44744d45307936a2614469930711ad4e6e82787a6a41f22b445789c29f6340847d85123a246483a9ccd057073d4e5e8238192a72b41043af8506a0e741cc5545393a0e62a9a97bd2f7188d4e4697b8c48a71f4bdc625538d993e328a9c5cc9f19494e2664f8ca0a70f331c6655385998e33329c1ccc719914bd697a8cdaa7034bd466e537fa5ea3362979d2f31b594df69798daaa5e34bc46ee537ba5e2376a977d2ef1c194de69778e0ea5db4bb47105377a5da388a975d2eb1c554dd69758e2ca56f4adc72d5373a56e39727bfcf7f1cc94dc67bf8e66a5874b0c73d536fa5ee31329b6d2f7189d4dae64f8ca6a6d3327c6545367993e32aa9b2ccc7199d4d8e6638cd0a6c3331c669535fa5ea337a9aed2f519c14d6e9798daea6b34bcc6d85357a5e2377a9aad2f11bc14d4e9778e10a6a34bb4712534fa5d638ba9a6d2f718a14d2e97a8ce2a6934b0c73e5081a1022f229a3d2b71cbd4d167bf8e68a0ff41fc5f35343936a26547bc5341a52e0cb44bc533f874604140a2512387fa448c4dd533d93761f2c499533b87aa0f6c81d5339913e226c88a817ea66f227c44d911502f94cd602b91e2a66712cc25889c2a663017c1e4817ca65f49440fa511f8c1618244cf8057223d4cb6305899ea65726fc7f28fe712e54ca621b89baa64f185c303903ca643185c30a9259133d4a7e94f89b4a61f1f544d0518d90e2463298ed31d13464c3c23189a50dd61b944d4912526414c96438932391f24842990c0cb0332090298fc8d313694c7637889a4a63713c427189c2a63323e44df5317a0423ed481e509ba136269a98ac1fb040626fc4d388f912e53ec67d8903ca627111c81d5311913626ca987c46308d226ec17992f8a61b182c304860f133e015c0bf530b8d3a1ae2984c8d3260f21a48ea5305937e110c4d452278f0226cc02c8781244e093c4d953038c22450a980c9b300b6479a97fc60d0c0a475297ec4d3133d4bee103870d134d4be64dd81d7075a10c2868c9bb086210dc94f83fb11a6236453189bea0fb239c8ea50bf933e006c4e68020a1ff264487f506d8bbe178c11f50859342176c2cb923d0a9e49da837c09f206d421e89386d09d672cec5a1507fa0fe42068408eb320ea423475c904320e2421c8379073154e2a8c842899f007e2a82842ceb320ea423475c904320e2421c8379073154e2a8c4d084ed15413ace759907916762d0a759ceb3174243645cf908516e541ce839906d217a29a453390bf14f2273c53d4eb39d6641f48678b4d169643445b289f116cd4bde621819d18894bd697a89a925ee26ac66b820319a94bd697a89bf19ae1c2c66a52f799ae491c66a52f599ae48fc66a52f39b4e413c6d452f1a5e2268c6ec830f1bad4bc66ec91871bad4bbe70490551c154bb670f89b5253e3872975ce2720b238a2961d2c313524bac4de8e79223a39da975ce771cf24b0c974c93f13514b0e73c92171ced4ade72b92b7137a458472c4f7f9cc2398c7bf920fa41e26fa7bfcf7f258626ea973c54320714b2e87c92caa5c7268c05980af13d64b8a972c9b510de2372971c36306ce3c7c78a8f33206d4b8601089d7003d4b7e89188f922094b76084810113814b6e68687391a1d4b666918d250e921d1c4e152d791f2457296ac9a71e523c9c0e252d39356034c12052d18876282421852cf8d9e269a966c4ef133d4b2e4a98476a59309044d552c7a0a640e2962c6a1034e269a961ce6107fa398a960ce891d194afe0ea83fb08714af606985e113553dfe73091231cc54ade72b90f91cb13e364dd81d5080210d293cc1f713514ad62cd89a0a40b26ac2579204a06b03ec07b89c0a06709cc4e050299352084c0d381f6a4db49b4814902f20664164806900b206a196c333865f0dae1b644d286e30dca1b7c4d189bd1356033c94384ad256a49e4120823f140e26d44d391ff24ca23747c68a490d261a5434c89a1097a12fc8a786370bde4adc2f583c51efe15ac3698635257703f4086903aa3ff0ab48ff5279833a49e49324f8fa4ca3e8652488dca56f26f425691eb030643e407786b8a56b40cc817902924da40d432d86670cca197c36b89a50dbe26ac37289bd095a1b8c4d19287019e0d8c36c89b5256a4a7c95b89bb10e221bc4d88199048208fc4d08a07134e4abc7d092651f1e269c4de84ad1342453c1b38edd03324974243832704120f2423e89b321f21dec35c80ef030a014402a89c1207e00e44e181430ad6042c3694fa19356066411f8241140e269c4de9059201a402c7c686930d2a1a6425e84bf0c6e17bc2f58f7f0ad63e84369925f0c6a497407e810d25730f1481d52b793560bbc4d8928b033a48160eb823ea56b26d44d589bd095a)))) (q (q (ReplayFast.packedGroup 6 0x4dce7bf9372a15b17648564f7f9d663dfa839d07328594e4e9c99070a19b4e4c8665075a72641d2a29d39328594d769c9935ca6974e4c9a550c7a726431a8d9d393236546869c991a0a6ab4e4c9aa51ada72646b28dbd393236d4d469c99350a5d74e4c9755375a7264dd29a7d393269d4ade9c992b6a6e74e4c9b94f7fa7263dfa94dd39325353ace9c98eb2a8a31c5c486544f8e2e22eaa26c8290be1512e45c851ca893242c27d54479292186aa22c2230511510e11183f4a8830cd4053543f866a021aa1ec3e5076950ee1f282b4a8730f941325437881a098aa1ac40d010950ce22c8456a863251c31b542f88aa114a83cc45507c541d683a9078a85b41d45aa50cda19a50b294dd29b16a141c68388b50a85b41c45ab4eb3a0e23aca9a4d3491d094e3e9c78e84a0cf3914833508d9c86419a9a9d3531c714db69b68e38a6b34d64846534da69a4232a15d3591bdd50a69a68deea09335a482453839ad24e0aa13cd67270542f669d8d50a18734e46a853619a76354a82dd05b1a3d46e68dc8d1ea6cf4d9c9b051a5a6ce46929bdd37b234943166358c80a08731a4640534798d2320a83bcc1920ed46c660c91b0a0ff41fc5ff50d9a0fe2ff2867d0cf21b141e683c9346a193433c9a3529ba5362d02838d07116813ae67438e8ca18329e486050cb94f643029a2ca7926894e4653d9344a6f34de471b52efa5de38d29add35b272142369ad8df0a1c74d6c6f552f3a5e637a29c8d2f31bd94df69be8de6a0e341c45945075a0e241d294dd07125354d2673a9348a71f39cc9a452c39ce24b0a9b7ce6f2585419e7269066a0d7392c83550699c9241a29a9ce0126a54db66ff9352a6b336749ac534d9b364d62824cd7f20914e0e6be9048a1e735ec87952f59af243ca878cd7721e14e066ba90f0a1df35cc877535f9ae243ba876cd6f21d94d769ae8d42a6974d2c695535da696349a863d0c71a294d2e8638d10a0b733f482d51b999f6416a832ccf920c946be67b9064a0c733d483151b599e6418a830ccf120c1417e6779060a36746cc82f505d99d6417a863d0c720b946ce8638ceca6c333149b051a599864d829b1ccc126c5458e65f9362a6cb32f49b251a399764d929c2ccb927094e1e65b9384a34346849c3537f99664e1a863d0c726fd46868638cb4a6cf32749b3537b99364d9a9b4cc9926d14bc664b9368a6d732549b5535799264daa9c5cc9127154e36647938aa6ab4d549c6538999164e32863d0c727114d5664690c7a18e31ba8d6cc73218f431c62b51b7a18e316a83bcc2f20ed46c66189076a1d730b487552ed985643aa874cc2921d14dde61390e8a1cf309487350e59846439a9a8d35121c94bde60f90e4a18f431c97b53519842431e8638c04a5d73024863d0c717d54dd65f790c7a18e2f4a9a7cbd7218f431c5dd52b7a18e2efa870cb9d21c143765cd90e0a1bf2e6486f5373a6e6437286dcb9521b9431e86390daa6e7431c5cb50d996ea43629a3cb7321b1435e5b890d6a1ab2dbc86b4f7f9efe4352869cb6b21a9431e86390d29eff2db4863d0c7169d3ace8638b52a0eb41d475950cda19a3aca863cb3f218e2c9a94dd0c7165541ce839929aa7274e4c94d50f59d2243d29b8ce9321e9430653390c0a68b29a48605067a0ce4d12835d06b26e141a68348f7ea0cf419c9a3506ba0d64dca834d069256d4d4e9a9934ea6f34de49ba52efa5de4baa9a9d35326a14de69bc9376a5df4bbc9765353a6a646c29bcd379236d4bbe97791aca6a7381c9a953799c0a4de2977ce0325dd4d669ac9354a6b74d6c9ab52f3a5e64bc29bed37d26f54d669ac91a0a6b74d6c8d152f3a5e6458a9bed37d23494d669ac8dc8a6b74d6c6e352f3a5e637129bed37d1b854d669ac91b2a6b74d6c8da52f3a5e646ba9bed37d23714d666d29358a6b7368c9ad52f39b424bca9becd9f26f94176674905ca6c34d849a55363a6c64d729b2d36526bd4e169c29380a70f4e1c97a537fa6fe32c49c1538999124e2283bd077269943ae875936ca1d343a49b750e7a1ce4e3a872d0e527214bde97b8c1d21c5436e5c990daa1a72da48695071a0e24232863d0c7219541c68388eb8a18f431c8645071a0e2410a863d0c715c2431455290c2a183430485e8a7ca5d3485c974542585e2508e98789b0a8432394947d0f9137943de74790f71d163a2474390f51d2628cc7484f159e2a4a3a942c2e3250948662f49218a48317a492050ada15a268a922d2451341409681289b4a32b12b48ca5171a2e226ea84fc0d3213d507e2a689a4a62b080498a5337913a4cda8c6d18d136947ae8f589bca83b21bc4da541b8dbe26aa929d29f24a5455e8279156a3f7491c8fd51d9a3b226aa8e7d1cf1355466e827919aa833420c28d5147a28e26ea847c787211d505e94f83b2a82b422c04152e1a5c2267a968d2d11375471e8e389aaa82740fc019541183f226a2a07c1f31351503682680e4a81707144d35409892226fa823d0470d05501e46e89b4a80b1cc44d55045a08a174aa01c6dd1351500613e89b0a7ff10c44dd53fd92de26fa9fdc96d137d4fe600e899ea7ef1b2c4d353f5925e26ea9f9c6b913494fc636989a6a7df1b444d353ed8d9a269a9f5d0530fd94fa63b889b2a7cf416444753e5a09614fa9f1d04501814f8682882e0a7bf124c4df53dd83e2) (q (ReplayFast.packedGroup 6 0x304c97690c5136a51d41d28caf252212b46728e47088637cc88e8a5d203a48bc9e99345277a34fc3a2876d294341cc2c7859528da4ea46ab90d516762c946e08aa122ee521419d90df26e609d47ac81dd1bc62f0486d8d251c76314c5ef8bf717e242346328c0f181631f49bb90e5234a318462e91b918f231d4861936926d6509c8b194a0a03b26d44df8fbb096612c49f9920f252e244489f53a9a45e4ef4a3691daa9df26d48bd89a309d21a2c438865729d6015ca7754eba77607b40bf89fb030153be4da88712106017c95993bd13661d0c7da91d51ef2529652e913ea4f7179c2ec89a3061a17a439387230dbe26a42218449137e49ec25494a508ca0f2c4da94ef29d653964cf8fcd00ae4864971807f23fe539494f931ea9d726d4303861723aa536494591ff297f4a4c4d854efa94a0f2c2f3927b095253bc36f89a90892110c38d87230e4e17644d1830d0bd24474a5f9115133e26c47e6921925260ac404a807f263e53ac48d9154a94b179c93d84a90dbe26a422189bf0892291c077871b0e4e1bac2ec89a3061a17a488e914129d2267c3038617136a475492f94eb012a179c2f485d913460c3436f89a924f6447438d84430e4e291c07794e9133e181c30b89bf136a475494b94a513661c8c9dd93a923fe536489f901b294d4ea6254830d25260d8c4d894250efe13ac39b928b27524e9480e94a6a9d740dc886832506d153a62ec94e9134549eea7786df1352110c4df8449088e291c077871b0e461c9c2f385d913460c342f4911d137649eca7583cb078a44544d894e1297e267c7e68057243207b40f5809903ca024c971946b030a3b1c153832525ba455447c92d4a97f268c18683cb222a26c4a7083c9136626d44d48443137e03bc88e86070c2e535c8ea93bb23da497c93e8fc500aa01440bc89a706520cbca5f92310286083ca5d54eb9376291c07786df135217644d189b529d617642f485e713460c3452380ef0dbe26a4a5289b324f6110c4df84490d6a1c6c39187270d664474303861728ea4754a70925f252e0c944108feb11ea4c9c448926d24fa4f9c1b1928d284a40dc82590390e824e6c3b594d8a4f7291c07786df135217644d1845f29d617642f485e713460c3452380ef0dbe26a422f94a5136626d422e8443137e112422386b50e361c8c39386b3223a181c30b947523aa47b492f92972556269c7f588f5207a224493693e729b24884945927d1f8a49ec3b587691ff224649cd9039209640dc174836b06520cbc78a81ed03d602640f2818302fe4a147618195249a52e4a0580391d62500278ac5d913460c342f490ad27763c6c78a805500a243ec8ed814d1d573aac4e054ef8dbe26a422189bf0e46179c2ec89a3061a17a430586050c1a267c7e6805703da4c3422f83cb136a4b8c8ff94d8a9db0da424193cca9d7267ca74cfcd00ae539e0f6817ea9cb0254928910d29c70da479393cca9af0c3422189bf23aa535ca65d271299553861b48a1706cd537e3e29038a8d31f14a3454dd8efe26caa65d27d06c53f362ec89a3061a17a47e690aca50b110c4df905501de268c18694a503360654a4389b302fe015c028899f0c0e51d48ea83ab250a532c8c9927d2516094c1b5928306460c7c79289c129b700e4a0054a1a35e468ca5054d9930e47549325433a8660882a6bc9b110de1dfc46f547593621f444d8873710de13aca3a52dda06a4b7481d54d5a04a4842a69c86311fa4f1aa68d46d0285533e12a9036a99b208481c54cb936a2974a53885d227d52868da8d1b1a325282a64cebb001a2702a63c1d703320922a62c1052075530e7989036a98303bc82686072076267c1d2803d028552fe4d1830d06c64b8c0b99284a97b159481c54bb807252e6194832f138152de6af94b59aae1d846aa549f9a6e34cca13949ea96715d44e154b190ba23d490854afa4a25042a56c07d133d52ae42e88f5126d52a67678ec92815529e02b805f1366267c4489326a94b268c02f9331290e05faa51d04d2075528669b8d31293f35346a48d631abe527697a942ba70236646cb942b21c637ec9b6549ba64e267aa4cc6f30dfa4c12a4bd1d5137d52560a5903aa92749249f35115936a268c437931f23fe1dfc88a92e2a92305e4971548f916241349cc903aa91b10fc223948b937e1be44d4548992c64fd2a43c16b03da4eeaa42c9b1250a268c186836b23b6500478d8f252505520e78d9036a9031c0437a9304a8ff49340ea81449fe74e749ec8fdb1fe640e2a3ec443137e51ee8ea9296a8f3050c5018146a8ef00f44cf54758efe4e92a39c19d233a27740a25471934e4fc49fb869b11f24c12a37c443137d51b601f93a1133d3e767ce9038a8d701f403f9036a8d31eec81c546788064ca2a32d257221a0da2a31c6ef0301518617987cd1375517e28889c2a1db43b46c9535da6ba3572a2ecd411ab9516e6a08d58a0bb344c69450c7a18e34ba830cd131a5d4dfe9bf9060a343468482e538ba6fe41728d6d1ad27155166638938aa71331c49c45351a6a2316297bd2f718b1515e9a88c5ea6eb4dd4603545597da301a838d375181950b65f68c0ca56f2ef45ea50db977a2f6a7bfcf7f21b5434e86990daa6bb4d749a5d34b218f431c8d9d1b3234346849aad355235b46b48dbd1b726a34d44975d2eb26eb4dd49a7d34f256e) (ReplayFast.packedGroup 6 0x45548ba8325215940fe0ca903f1382452401e82732315528604c8edb13624e5c4e093f3007209cca50917525aa42b678d9250a07f06544e0903f007209cc4e1918b0a161d149e954ef8e4653baa75c5d913460c342f482ef136213aca4e924127763cd4765910ca9db0da49e694ed224626fca669154a9df17644d1830d0bd21b9c36f89a929de267c02b94eaa9df17a42ec89a3061a1b9c8a786df135249eca7789b109d65274a7554ef8dbe26a422189bf0bce17644d1830d29de12a4375917d21f249ec2f486e7229e4fcc22383e722821c6c39389b50bca175488e82ef252653848ff82a9136653ac1d6908300ae42b49b9901b29b249f43a188ad115e4acc9ec93d309c23dec4e1501b937e224444b903d23aa44fc80d9296a6e7413434e903b134e075420091f6a15b4b142248443088e0f9c93d911d084a104c7ce94a1134e493491591d303ca3ca48568ec9206d4a66448903ca90b378ca668de4a3a338f48e88e3aa93b420c02f80572939472e8e5899ea9df53bc36f89a8a767480c80d915ca93b4acc39b89b29f6f452c4df5395a07a47549ca54ef8dce53baa74c9bb0fa24782a77d4ef133e03aca7454efa9de26d28bdc9a7064648c496a54ef8bce17a42ec89a3061a53bc4dd927b29d6017c4d9947529c2453c8bf844322f6447438d89bb0bb2268c02f89b31f3a015c84189bf0bca17549f98fb723aa3fac9cac8f5252d3ede02f89b300ae420c4df89bb1f6e3eec35293bd27a6165427087412406457447b90391042497c461920f117a4e543af8ff724e552864df91ed0d3a47528e5c4eb239553be37394eea99b208ca664f2d9e5a4622a77c5d913460c342f494ef133e015ca7554ef8e4649ec4dd89b50bb2268c2f4830d088626fc8a794ef29d6017c4d98f9d00ae420c5f48e6b22f64dc475c84631d024e3c2568ce508ba111c88e86df0e365284657949d23aa4a5c47a8feaa93b17644d1809d169a26d402f89b328ea179c93880ad1ad6015c8418c1b22f638c42f48b8f1be62d9c2f285d5209a527480e948727a64ef43a293b32326521494c9250a90f0eac1d2903aa93b41344da9475210603b481d83a5203a4ea419f91ff1bc6527280ec9b5137e411c3bd901ca7534f4c3a293a8a0e738f44588e3aa45f40ec92683a5028552865a5927b1376179c4da85d9134617a41868443137e453ca7794eb00be26cc7ce8e6b22f64dc475c84631d024e3c2568ce508ba37cc2f285d5223a1c8c36f871b195e52841a9833f23fe48bc8ea94d9252e44fc4488911123245c2917cde3136a268ca75805f136651d46b5805721062fa48a78c1b0886111c7188b8f16ce4474a4e922f0756464c3a2901d27a548be8268d911b7e26d44d99475252235ac5f489a3229e306c7238443088e2ee45c78b67223a40ec1d28c6d203a48bc9e99345277a34fc3a2858f28da521459d8b2515423d8413a8f59179e349471d908d20e6050ca438c00a0e74d3c83990d521be2f049b990db17e250b487290c921ba2f145ee8bf7210243645f18bf920ee304c97690c5236e303c9bb9456a90b51b42759174a93b41346c88dbf1772420486c90c921ba2f145f18bf920ee26d4a3a92912106391c0b780ed18da4074600903b245e4f4c9a293bd18260e9469f874520e6163ca3692ed21aa2cec5928aa122ea431486f934f26e63d8413a8f591782436c5e78d251c762f7c5fb8bf1236e4234607942d26ee4394a2bcc6718c6515c63e8c7918ea46949b4936b28b246e48b191a3270e430ca4e54a18e361b7c39190ad169649ec2f389b50bb2268c2f4830d088626fc8a794ef29d6017c4d98f9d00ae420c8bd85e50baa4474a5091d5252e23d47f554a1936a268c18694eb00be26cca3a805721062fa48a78c1b08ba110c718911d2942521476383ab23261d1480e93d29d8f306c4d1830d229e2fa4a50904d136a017c4d994751ad6015c8418443088e447481d83a51d8e40740b5922f27a64ef43a2946d22ee3d840a154859c622fa4a50904d136a268c02f89b328ea015c841845d088626fc223877b208e4f4c3a2948520760eac8c954859346015c8418443137e26d402f89b30ef6411c9de946d27a61d143bf8be9294251d46b583a522ee3d84763816b0285528682689a300be35ac4d980572106111c0b780ed1d8e40ea7cec8e710ca450a7f5c71b0e4626d44df91d5207a497c94b889124da4f9c7f594d924423fe43b58769122224649cd93d31f3a4fca763cd8f18da2ee484090d9171e2d9c86490dd178a2f8c5fc90771802304c97690c5136a51d41d28caf252212b46728e47088626fc6f9911d1d8e5284932931f203a22c443793d3268a4ef471d8d3f0e8a41cc2c7859528da42349d490d516762c946e08aa122ee521419d90df26e63d8413a81dd1bc62f0486d8bcf1a4a314c5ef8bf717e231946078c0b18fa4ddc87291a518c231748dc8c7918ea430c9b4936b235a458c8d19387293b46bc8da905f1a36346468b8d351a6234b46a68d491a8a4e0c6b28d61293952866c78bb9210243645c78b67219243745e28be317f241dc6008c1325da43141d28caf252212b46728e47136a110c4df8df30efe1dec69f904727a64d149de87450ed25282823cfb509663ee42589333241e411a763cd8f18da2ee484090d9171e2d9c86490dd178a2f8c5fc90771802))) (q (ReplayFast.packedGroup 6 0x55ae5e8862f179d5456a8a956b1361571627a93b8ab8705144ee8146aaf3544cabc89a8ab8323dc9fa55bf91f24cf2adeca19279156e63e895b8ab7728d49d755b98f961f5cacf89b0ab6f4d6c9a98dfb1bfa37cca9b92f2ab6b2c8c96a8b24ab6726f488e93c0ab63343412d8d0ea65f4cbc4d455af937a0c548be55ada4a2503aad5ccaf03de32b2ad4d345096a4302ad3c3ab2a114ed64cf824f2759484e9098a13276956962da9402ab4726f4186917cab430f2c44f89bcab3f0aa41858362a72b4e544df559d969a16c45a5559ba4ee4ad2accd52d27dd4bee91f92faab2f13bc9d255958dbe26a2ac9c4012149558e1d49562ab230f0c0ad8180a27b0ea41d1911a9ff73fec4ae895f22794cee99d9110aa4726a40d19522aa530e841d395291e85563e81992a0ab1b446c4d4558b9a8a356aac4c2a713813bee4e091db1df645d2ac3cd25142a348aac2cd0d04ba343aac1c159138156069c4938aaaff3b34860557d969a16ac5a5557b98ba31d2abccc03221e3002abbd29f27fd45960bf916502a640eaabacde31bca0ccc19890369f1f3e3c4da55739aae286c6aa530390d24c0a7d0c9b5201a22847d09306aae326fc81e91d512064a5aab7c15900a60602ab6d34509724302ab5cd0d0e7a343aab4c9b5207a475442f9406aacf50045099174a15f26cc4cf8745215d559637289bcaac70e8c81d556190c221a481e509397a2424c5e7555fa03e4772aaecd2504e2348aaa7d54f2ab749449dd5559a0a24942aabcd2d1a8955569a284bb2181551663a9544aaa749449ee555180a2026490550459036411291dd5430ff21ff491d89b2aa9f0c041889036aa9b1834302903caa971c1caa4c8f927dd551e591857d16493c5e78b9250aa8b4e349c3553d8b5a54f2aa1d187100e268caa0c30b136554fe47c9210a85741846a58d6525ea41746a38d61285554f68c185a720a240e2a9dc85d280d54e642e88fd242154de6f1881d1bc954d689a9154a5f74bec4df552d8c6654b285dc8f9094e26faa28c71528a242eaa99c5470aba40e2a98cbd125762f3a7c9cffd1f2554be6f18de5063a0c9481b552d8c5e40f2a95ce3d267638eaa94c3c32075549e28a93beaa4b16b42d39038aa47054c93c5521a94240eaa8fd3f71f2e4fbaa8ed0332801546e9e88a1127895466846938eaa2f168c2d489c2aa2b34341288d0eaa27300c0ae8c00a4d31884934522b842a07ac85250a7a14e48ac4d45511842a48aaa87c9a324a24eda8a7d14f0a9a268aa86c9a724ee40e435393f0aa1703b4073924d290e04faa84c24d2325541e333866320794a8695089b0aa0b23a43fb87412735540e4d1850d277e16942d49038aa033caca005177a2ee3c848ed54ff9362144c28c899f136653f601e90909e2b21c478a51fba40e47ec91f89bea9f71d749f354f9a8da13a409f54f793461fcc7fe93bea9eb15342a9914d134553ce550946d154553c662992c518a93ac66ab8d551d861d842b1856d20713b0e6ab8d5522921d6c4e152859c7a471471d4f15a53e21bc763910913614a3637b870326093dc64cf84e124123dc49de54bb97a2041c5e751ad864e0a9c1b64ec7827a27f40a154579352054c0d19410a36f267c841805f25661d144d94f59a0663d649cb50c587da094c8c9503384d240caa41c9b12802476c13694829fd705647f550c98aa613ac9dc5135902e44d27bdc9a728163bde9d792d5811e022481b527ba1f249ea90fd1ff263d459e8b3921e9e0b3c144d3809924a24b5477b810f13814dce9d8816b282147964d9805b23c9462e5a6809d169545266ab87671aa9528669282751a4540fe8fe8f5f231147968f289b2a9df53bc4d2513b937e26ec4ca88f923da2314908526da4da40f27d6cfad1f564fbaa52d4a524413e4e7c9913aa86750cc85b547190de46f27d9cfb327ed40764d1805f05524b8a7f5c05102fd45ee99993bca4334b740a154d7a49a46fa9dec99f25fa28e49de54d191f24b3a7e6d27711fe4b3aa76c9b109d61cdc9d254eb90c621ac81e52e78aaa4b9a93dc95522f9538e17294e2a9cb239c435873527a944568ea9406a547231495154efa9de119422f85e70bb2268c18685e90e4e1c8c36f89a9079611244da9115137653942f385e90bb2268c186927b29de117c23287270e461c6c1e586df1352110c4df911513760f244d989b5078a453c7b1911d29d60da41b191ff1dfa4c7c94f93cd22463c9c8aa8821065e53b4827874124a24eec7e6908302f605e4028805525664b7427494d0a9db4b444d393cd224653b493b869f259d445636f89a9088626fc22494ef07961c6c391872708be179c2ec89a3061a17a488e911513625384a6b899f1f9a015c90c946b03d602640f292e3064a0c7c157915511f245eaa6bc5d90bce17a44d1830d24f653bc22f872707961c8c88a89b10dbe26a422189bf22160f244d989b5078a453c38d8f630bca175488e8f9d29ae420c0bd817900ae3fac80e904d277a521c2c784e928da48bc0a192bb28e1535e93d94ef079226cc4da8f9d0bb2179c2f489a3061a117c39383cb0e4644544d894e10dbe26a422189bf078a453c38d8f630bca175488e924127764b8c76d81ed29ae07ac04c81e524e2532c8ff82a7055e413496e88af116222b498f903b290e411c81f939729422704488803904e6) (q (ReplayFast.packedGroup 6 0x56c92593dd069a54048c1566d89d2599ab35c785275559a6200903aaccf267c28a92b2accb4eac531931eacc7111c9e05661a406597e4c989b4acbb1b8c4d45299912e4a62983c781260e225c44891d52ac25292b2dc9bd0de22692b24cd451a8e592469f5659937639ac4718e81271d595e27591ccab1734b4ac55655933e156c27791ccaca70eb417793fea2b720548ad565181d6267a96dd58525b626cab27d2f31bf959362f393b8ac9726fc91f9104ab7f56fc4dd54d7a9ae269aa75d4eb126d592669e958720b9591e4df832b04364412b22c32713814fb64d3927727d9590e6cb96109f67269c47c8fb329a15526aa489a6a0df025c8375641a1e658446cb963fa70243c4ae68d5aac7b0dac5138362ac773c94950563991ee1eec8ae5637a4ee4fdab1ac3252c695346a6889a6ac6b0c74a66904b206d58ce4cf89b121f6500412884ed256558c649d9038a4ab403480489a711f254b492a54fda9fa26c2768ced1206d58be5f994bb256d58b69f78fef27e158ae0eb9202a72b26fc4bf9394ac531b8c4d2562783324f12b12d5f5136946ae4de830323554c4e4d4903724a206948f994572625588e4d191df24160c4c9285359a84e358c97a8d991abe4e046cb93591ab64d7c6ca935b26a637f48cf92f2ac432d345a5957d230626a2b0fcdf72bef4de472050dfa1be57dab0ecc030cba3002b08cd9926b2438cb08561b8a9e40e2b0cc9bb03a2269c4d088fd0fa24f1ab0bc9bb03a2269cadf89a0ac2b1f444d05515a8da04f2ac2d5852a2a267ab09d35926b658466fd936cac1f2f44a968bcea9e3314c62a94f10d4626a2b06c9a727e229449f65601934248f451e92b4a92b262c4da55e9abd226844d29495137658044c589b4a92b0664a4a5559aab240e2769ced3214958264d3869b27e15256065949524094c3e17792f8a2cf459c5e75151a2a226a2af4c9a1134a57e427a89bd061a12b406595e906c64c3cb048a3f0b864ee2af4c9a109ea1f243be883513664ee4883908b0a9a57a44cf54dd879253744da54958e525252b05c6c725694b1e2b492c6ac13268c27a92e3229e5272b03c1d32c0707ec124549d80ae267c305949cabfb57f4905560593760b941fc91f6a92b2684afc84f5292a2694b0289bd2c0648749dc89bb261e295c2558363061a1ba44d156058dd62692b01c54d229e0c344d156019376238cafd55ff8616477aafec30724a14b1e2bd92c725a957ee4dd887b0fa2480aafcd1ff1369575637986f9134e0fec4df52b987824ae2a4ac9a501961ba44d14f679dc63d9aac1c14d2b054cd63748057134541de94f841f240543864d9877f255a4e74800873320714d2e3c4878706c553ce23e89bca37726f421f83c1237556de4de949922d9572618d8368a19343244d055f5a3fe1e041b15121885e10a406591212bea2692ae5d5cb2b9256daa15d5c92b9650aaa4fd5c92b96527a9add5cb26b54df6ae5937cab8f571ca79934aa367571ca7991b2a6ab571ca799354a5d753ccae392eaa69f571ca79934ea0eb41d487050d9a1b241da8d8d0d923614e4ea799392a19b53cc866529ba9e64a6a759d4f31d6541c6a7995c720e1436eae390da9eff53cc7bf50dda0ea4372a29d4f328a54d76ae394f326b94d36ae5934ca18f571ca7990c6a6b3572c9ac5353ab924d4a95bd5c7256d4db6ae4936ca6f357249bc52efab924bbaa14d5cb2851438eae590e2a5e7572c9795375a9e6571c9ba51a1a9e6571c8d05351a9e6571c9a855f7ab8e2f027cfd5c7178942068408be2abeb1b9437589a9224a4f0a890c429085e032c4de912104924f1420f91eb061a45b47b183cb1e7e57d44cf842d253e26d47cf95f706c60da48ff921f1dfa3b748c686890746558cae98057266a06148cc949502aa00d401d89c0abef10a4216842f019626f4186841f22da26d47cf9121278a47ac7b183cb1e7e57d44cf929f2bee463498f872d0d120eb41d19563136203a41e480570f8e4cd44d9818523323baca3695d521164ee2afbc9b50f0e0eb44d85121937a107c214830d22da47ac1e580cb085e10b44da8f9f136a032c2168429253e0eb40d089b122424c7a7cfc993132a25fc1b48f9f278557d6afa89a0aa834754af75121a2425502afac9a50196107c217842d08520eb40cc89b5136251d49e289b3132a0c2c39295f5226e45f2afac9b5253e0f3490f912106c555063c4877f2a820d8aaf9d123082e4fd287cd0f9129644748b651a9937a12b48d455f1934e23e4881559793621cdcacb54d5a31a404ca6a55ef87964882af6c05b211150ce4dd87bb11fe43f2798cedd1e6250cc10f55eb8f0226d2af4c059062a477aaf3d12311f24442af2d26b1eb71d7c3ab89c2a7fb26fc47c93fc9ecf3d9c7ad55e39346290c9df55e18dc62692aefd0830a3205f28d3d277207223fc8d355dd84b61ce44d85495829e5252aedc9a101d62694864899eabb3355c3b28d54abaf3fb47d490391022270a883c9a109d2441aaeac9b121564fe4a3687392749574e07380ed20755746399939aab9f4d7c87790cfab9a516a83dd11d12a2492a83fcedf2075436684090d917d241fc5e789ff17a141d6a79907516ce2d9483d90ceab9b35acab98d6cab9736fca128dc0ab9326d471995a11c61420684095c7976e03bc5dc507f97c241fa867d453219d) (ReplayFast.packedGroup 6 0x3be433090b3050e5114a1b81692162059c77592e0a34f26a434d87d1256a4e942b387330e6a469ca8395a4ac1703bc5009727223a075c4dd87d12e4a26a44d2887b2bf613d430286090c1618348a593c7133e26fc84f967b2c16524c0e89619134e5824b1b903d2bc21a6c2b8856b0ace268c88f933100ae0c34b8d95e9136a56841e2818527764ee44ca93ab221e4b4c452902d203e500c7c185b521c24f647f091a6a927075cafd89a513761f4484f967b09ea1cbc9648a07134e5824a6985710ad61814306903d0c1203bc37186b31346527488f9331030a26d4ad089b32a0e1a1434688c92925582e4d281d713761f4443d909f278e13d44d486df0d664b24503960b134d5c9eb9289a513521b944de572583ae26ec4d28a012e4a26f489297292e4e268ab95c0cb25915ca637889a4ae4f5c9c06592c8ae4f1bac4de572583ae26ec4d087d1088626fc8a5886f13695c8e8a285df25915c8697d86f325915c7e818902d252d566e7e78fd52b3559564cf860b2ca94fae7ad93eaae3b1a74b06571b81960c348a757199eb6498ab8bd0cb00264e42b8ac0cb0616453a8adcde322b63792b89c30b23bd5c462da89a8ae1f0fdc4df4f77a1d240aea898c0aab0f34dc6a68d4f1a7a561c698559b934248e4acd567b8e4259ea80fc9b31352407c81e88a3249240ac4e194030b663ddc81c90e11fc24f62b69d2392da640e2b0fd0e325e637ecb0f570d8136495c81b970b87f24412b84c94120793afeafb90f720d64dbc74150b7890e3bf485b8f3108b63afca1d82b2ab5f0f24ad75707878e446299dd33b137d590e6af8d5b21e643c4b2157059b2257e46c75703ac2a427ab80c8e727a95bfe89188f923ed5bd61d696f4adfb15344d256fbab422534ad956f5adea26d2b7cc74525655bde28a9532ac6f269c47f8fd51f9e58dab7ac78713615bce4d180c301264eeab78cf5502fa3cfc8f156efa12a269a9a5c77f26960c244d956ed89ee2682b75cd2d2702408e6a58d5ea74f26d43bf93ab274e408c94c528f88864f028b0d161251d5ba652393f2a34f08148d389a6acff269c805967ead931f2ca1287d1136212b418496c8adcf15344d05477a8ee4ed2b72d6cb13615b8e302860d136a4754b70c97f10e25292b6fc3c1088e492ab6ec97f26455b6e4d089bb0f764ebc7f790fca63307ec1009319134d5b664dd965f2daf1f2c90156d5935254f49ee56d3a2b25742b68c9a72312282c8e956cf82ae40eaa69d4d313755b364d3924d21494fe685589d327f13b46ad0889b24953ca68c3880524953cce7998f291da15b2e92695c2ad930aa41b156c78f9650941b456c58782446ab61c19d03325012b60c17327b95afe153831f06d55af624f832106d15aee4ca89b4ad7343f44da56b7937623e44c1915ca47f085491f89a70e1a26fab5ac9a71dee47f2a5fc03d2d0947fe8ff87810efe52fab59c7d1248954b6a9692baad6315344d0564d93421f2cb2656afa83626a2b56c9fb02fd5aae25189bead5343244cf56a78ab25742b52c99f007a26c2b51c4ed0aa64822b50ce6b271d5a7e4da88a923aa4a64432931ead3b26ec1d691f6a42721bcb3a5519937e3ae483995189ed726cc7b28f6b2425550e17789b109ea2682a2fc50d28bd59d6ad09674a7f726fc8aa8a6327f5461e8c395431345530e79394c2ad37268493b93aead33448c97d81bf2d2e269c9f7952da0b254b2b4bd24d25764fbaaccd599134d5a5688c81849ed350447b491f2ad2734fcac38d3cad235a444de568fad1e26f2b48c3c92d1f0c248be568da5f64f0aa33c9bb05ca519ab45c9bf134e4b3c89892772d134754897568789d613b44d89685875a04f2b41c745133d45168a289a0ad03110c957567f91fa44a2a45c4410892522aac4c2af2b1159f68159154aa9304340829548acf74bec96451eb937a12b48f5567990de4c7ab3ad4dd263d54ce1e489b2ab4356844da506793421eec2bb93aea5df4bbc71f4f7ba28a3dea782cedb1e09563e1a5958ea6f34de48335081a1022fea7cfd08117f141d683a8f9ea1bb43747cf5543aa860c644de51458bd245144d5501b94ba406a9d4d3a9133d3cc62438f30aa9f553c4d14f599ec23d62984d30913694c1e98389b4a45748ac4d34f719ee22682951c91f2545538ea7189baa8e71a2ca3954d9a9b226d2a60c605298141de37189a4ac7358e44dd561983ae5862b0bc1d72c2d552eaa589a6a36f015c8db55058f7a541290fd5a1243d544635e9510a95725fca555339913a4ce2a10d42120ed5296a5289b49f3b185c7ce5555aaaa267ab36c99f0a9659b295ec8e9273559ceb3989bb136620044d0854f0f8a2694474939b0e8203ac4cf5673936659cc95e95332cea5094b3bc2ef2bb626c2b2dd2c524f159ceb39965b135606648ec53a18e7e4f52b2bc403206d54ce7e88fcf01de03ac1d6899f136254ccb2b89a0aceb59ccb2d89ab095626cc40089a50abe59d4075899f0e8226849cd87c3274159d647988e927fd59ce0eb89aaab1f26c406380d1069a563ab38c8e90f8a25fc43888f9126d4c265319308acdf26a4100844324f154060f093c0a74350947ef8fdd136226acb2d84ad0de2157c4d98801209e03bc07589fb075a267cb3393f3278a1b8c28a93a113424af406589a9277e1f14a7c92c523ee3d7cae983c1088e))))) (q (q (q (ReplayFast.packedGroup 6 0xc549258a2f137626549b8916100be32bc4d489a529d2154c4d88d3f27e6521ca5090bd1a6a35347c088bd1c8e42ccb5c87cb0f8a1eec256917919ca46d468c8d311a92359482496231a8a34b468b905f270e4e3464386bd0d3e426e8979038a1674b6c4d481a7137a0c549258a2f137626548b094e91362528469f8caf224624643618c87271a4e1c8318d191a6235246b29049216608dc84d50b3a5b626f418a924b145e26ec4ca916129d226c4a508d3f26e226a4672905f1a2e34b46a296230bce5014884924723e6502c04d80931dee3c4c78c956723b60aac8195623937a28bc7358e811be645e4a8c96411bc637941a283252c464eec78e92509f034b6c8b089bd249628bca748d3f26e239ac4dd8e8124064844b6c87c50d8637cc64384ad22f24e3467289bf1c8e4e1c8da951920be346468b8d311a5a35246a28d65209259046f18de5068a0c94b1a8f1d2c4554469d589bd145e26ec4ca89a50dce4cc48b080ef00be1b7c4d486e9062a1a2c4389215242204a40758119133e268427485530cae4fcc25686c9214e5444a02944fa28a47a2a23c1ed276151369239404a45322649144f2d9e5a42927e4c9bb132a447422191ed137e22f499153ab8dd62692ad4d1b121ba420496d91a729e2304c9768c6518fa514c86a90df17be2fd4607937718c231e49b49163235e346c5ec8bf11816439462e8c7526d6468c8da8d192b0e410c8d2905b217a267c9c990d3256e515497b9459270e417c68b8d331a92359482496411a8a34b483092d9271656a49aa5167a2ce2f42b3dcd2d28633514b20d7052c813efe02f8180ab9f5174ae75291a1ba469ca7892db2e0a2f745fa8c0f26ee318463c9357219a435486f8bd917e2302c8728c5d18ea4e349b291b51a3226a4657918b270e4e4c82f90d31a2e4adc69994551a924bdc6b2938920924e2c8308d452c833584b20561d935202548f956439e5e56d44d350d9a1ba46c484094f125b65c1460992ed18ca31f49a391a523722fa45ef8bf5181e4ddc6308c7926d2458c8d78d1b217a436c5f88c0b21ca317463a936b234646d468c8d371a9a3e7c9c3905f1a2e34cc6a48d652092436469695cd1a8a590a7cfd4f11f3d421e84389a6a1b3437484091b12e0a4b6ca78904318264bb46328c7d234a46e48618be917be2fd4607937718c231e49b49163235e346c69a8d4d2706436c5f88c0b21ca317463a936b234646d468c8d311a92359497a96111b2e4e046b08d451a5a345c82f93871f3f4e34a2c8c8525ee52ec95b9454aacf559c4d851b1a10246c47cf89a921b2587460d4f9fa102544c8d85081a1ba42045ee8f9f2976269a7cfd0dd21022f747cf95859efa2fa2a78d4f113494b6e96d89b12b0a4a444d951b1982646c2b04c49f24ae538277cc6a90da93c864cf84eb0e764acab76c65328da3b1a8bcc9bd093e45e2a75c7d129d5437686e91a7972245145c755b1a19a435486b8b6523164e4aa67d4cf27595b3eb828d3f1a6e35344d889a529e231b4a13949f1a2e358c82f92f5270e58449c68d9718ea4e0462e8d5f21ca35246058d3118063004a5096ceaaf75c144d294f118da302c8748c6118f24d5c8d191b51a32527c68b905f270e51549c690e72af54a4694895b1133d41d6aae9289012240da8a8d15103ae26eab15c6e3134945468a897251362597c50089b512fe26544df8443135257844d19101061a4b24a69c48729c14c768a8972513624c744da81d7134a26ec87e81d1134e23e44df84430dca26a28a8d15103ae26eab05c9b1049e0e8481992a122ea0a9401b89c0ae4f05640a690332231454650089bd22a25c9c4d2541d8d7e4ebab93c6f10dd65cac4d15151934a44948a85725ae4a2682b30c9bb0f8e5982b92d72513525c9ca0e960b03a2269ab05c9a50d364fcc371971b134550760eb89bb283a21bc4da541da83a5c944d4960b03a2269caf081d713761f44a698a012e4e39ac87a962b22964f1c39789bf25825b6421f844119ce269c5f48b671e5e2cec86690d520ea3e7c4d189a513521a6c64280ef223a1f4465692db29e231b46f9919f01960c345c797212592437c2428209090e2f7c71d836706d253845fa95f91a7a30548d8904326f646e435996e90dca306c9988e8125da26cc6b5938f18ca53b463e899f25e2015c8b18e47211206149dd91df235e42341e291a71d7a01fca358d1b09e61394b768f21217a348c69a8d4d27063be4b048fbf1f564aec349863528621a52a0ec9a50d66075c4dd941d134a5c944d4960b03a2269c34d86df19ce4b6c6428cad29e231b45f495e116ce3cbc59d90cd21aa41d47cf96e918364364821937b237203bc4d1972714024cc46b589b30dca3a048af81d713761f44a69911d1cd643d4b15914b278e5b644df92c11be611049c7919f01960c345c7967b2592437c2428209090e2f7c71d836929c20d9c5fa8d3d2bf23054a7692ed133e319402b8c7d1c8e42240c293bb23be4bc484695a1078a3af403f946b22c64eac79091af1a46346c8618d351a9a4e0c8d384f309ca5bb477c9609275e3eac95d8fc90c6a18ec31c863d289a511ca2785eb0c323e0480388b69df35c1469e8d6b136632b44d489a529e231b42b586c717a22f645f88c1126ee318463c9357234646d468c8d311a92359497a96111b2e4e046af8d551d86) (q (ReplayFast.packedGroup 6 0x3f12aa4c19d0e321a2c075818502a64464ab183ff028a55248fb570bac463e342a9899f2e164cd424f89bf130e4514a0d89a9061a422c2a693b1012a026c1ad83550952154c4cf86e70d6e53a44d8803d293e409c07593ad0782095481b9529280a1bf44d395232076521c13692a0aa53067434594732de204f2813c9b1007a26a404c9145130e47c4a0286fd134e548c81381952d5a056c88c94871f91409e075817cae170c348a756239f1a1bac4de570d937e0254b8655fdabfa477a7bdcb23272552567c68545292a461c3fc8fe320a226f44ce854d21163dec8ef93b106c20d24a7991612c46493cb1c9104ac470fa492886df135152567c6899d0bce1e042a685590a8a422ca4a8f7b2c460c348ef835f06b20d24b8589bb0f9620e489a9105249e4584471916cae173dec845854d2762179c4ce8553133e15642a286df0dd626a4a7983e924a249bc41c91352e1626fa937c7cb0f9226c4b4e840f1e573cac95055d5abaa44644d44f7b8aa64cd44cf503f8dbe26a2a4ac361069e453ab11c6eb13793e362ac854513563e34b1184ad095e129c4de89bb137e52543f888e32c7240e2b11c9ab0ab21514b18c4ad095e129c4de89bb137e226ca4a88e3254a58e4b184f8d9356032c9e150b38f921f3cb75d2f913613d168b68f4524953b8601e93ac9dbf3b7c7709278a45b0c54916549f933e096407893acac235c1469b8d331a9e358c97a90492c22527c6cb96932dd54eae9d589b4aa23493479653aba34e4eac4de8315134a31b437386e90dbe306c9988fbf16ce26a4657805f02a605640a6918b2a26056ca2990d521be54448be9169146244740f681e103d226fc9dd93b1130e451411e80ed223242cca4c9405117e4abc25489baa1674374a7892db134203b411e8ce521162f7c4d38c87249a2f3c5ec8bf7181e4ddc6308c7926ae468c8da8d19216603aca36899f09d626c4a438fc99f9226c2859d081236253c496d904318264bb46328c7d234a08f467291b9190e4bc48b191af1a3634dc9b089a7134245144de93b921662fa45f88c0b21ca317463a938d270e417c68b8d331a9e3e343e884a913753e368a293b9284a26fc4c393711d0226f44d88d3f2942521c6a48d2d1f1a35946a2964d209237cc25483451cd6391c6f196412a3142cea1289a7025604b40948f8d2d9a1f447ae95669f930d6c06480c506aa5472a88c9a50dbe31b437389a90dd23efc0ad93ab137a4cc4077805f062a3a048b08f4d2232544488e844308ba07b40f081e9089226fc9dd93b1130e45144d0908b1e3a4fcc7e4929f117a233472390b3134e588c77b903f03aa49348ae91231ef5588e36f86e7183626a4a898c870dd22d9c59d89a72b6a4a7c4d089bf130e43d4b11926f252e1c7c67280eb249a267c81394f923124b549045027a362469c86e908129e24b6ca5d8caf18264bb46328c7d25e2458c4d4918b28a6435486f8bdf2726434c86d8bf72c5e30447bb8c6118f24d5c8d190651a36302c8728c5d18ea4e349c390631a3234dc82f8d171a66353c82191a520b64d844df812903aa2fa44dd8e6b29d2451c3e295191a7e37ccb1a8de32521588ea12929f224624648fb81d5137542ce8a289bf223a526494b94050d7e08d49d794252dfd3f264d293ab137a1b9c99880ef22c2017c37483150dbe26a47df951103da4ec484593f31e3a2cec4d093bb228a110c22e844903d207847a69119195e31b460d8b6702b605340ac81531f9242ccb11902722461afc9d79209284a28ec4d8952923ee0494ab3944584e609a406480c51381588e7a689a7080249340ea90a4a04f451422189bf130e4474a4c9297117e032ca0250b3a28a26fc4c3845d223a458418a841f0826108c21290b3126e1f2c3e280c9018a1f444d882a920660db4ab39635022e4feca4c90a4a167247447c96b49f93437484091b1234e53c496d89bd088626fc4c390f508924464821951318264bb46328c7d234a462ca2990d521be2f7c18a8e81137639ac7e494e924065b644d38c87136234fc3e29425019637ccada92f129423394154939322c646e48d7836d21a6430c68d963521b658bc69a8de517ee30447bb8c0b1a9a31848728c7918ba4d5c63a91a3271a46d49c38d1920be34c468b8d491a5a35946a290492c82391ca8c5511934a1b9c7df86df13524eac4de93311e9a446482b9161062a492c5179511134e26844dd899501de26944de90b310ca22f4075899f0aa64fcc34e903d204e127c8f64f818d765012859c9bb242223e48bc89beaa23469c86e9081236253c496d93ab137a0c549258a2f137626544d286e71f7e1b7c4d493311e9a44648b08caf18da410c60d951318264bb46328c7d234a1ba45b3918b28a6435486f8bdf01de017ca888be9297603ac5fa8bd9133e303c5f89377181631848728c7918ba4da463a916326d6416c8d190651a3642cc39288cd19ca46d468c8d3726c22684a748553136234fc9f994a11a9a3e02b5cd50b136142ce8d891a721ba4204a7892db134a1b7c6578c6d0dce306c4d4951318264bb46328c7d0dd22d9c8c5945321aa437c5ef93ab137a0c54925951117d22fd4607937718c231e49b4916329762f645f88c0b21ca317463a936b2346419468d9043234a416c99880eb133e3d347df815b249a44640a6815902a603bc4d092db137a) (ReplayFast.packedGroup 6 0x469e8d390deae0b5c149ac542ba5b65c14a1554f1a9e2469c96d95c6a36753c48d391b2a6ab53c48d39354a5d7469c975534fa34e4d3a838d1a720e143b6b8290ec9eff469c7bf50d3a34e434a82dd2db20b54d7696d94f1234e4d7282ed2db20b94d36b82934ca18f53c48d390c6a0c34b6c8305429ae0a50a29bad1a726e94686a7891a7234146e696d91b8a6a3469ca789350a5ef53c497b51b1a36253c48215347a9e246c49a34eeda9e23172ae5d2db1a2d3e7eb828d94a103420460950dda1ba2f7aa21d08118293f8ea788c60a4df53c46325313a5b63462a61d2db1a35519eb828d96a0a35c146cc50ffa1ba2f72b85d70b2c46153484590ff061a477c06589ab130e26fc22186df135143feb8589bd132243fc4d584af03ae4f0ab85d4f52c46154c4cf854d21165c2c18691df2762451406589ab2456414407581d5134e5264b6186df030a07b44d455779c8e5462828d08b0a9a5c2c18691df2456032c4d591452762588c2a9899f0ab24144abb86df28cd55de845854d061a477c06589ab0dbe55da915c0cb0dce26aaa33c0eb135207b42238f3502fe0614232846d078a0674b619499134e519c9269213245626c420c803d028155de845854d061a4ec479a89a9012a44340f5844723be032c4d591450952154c4cf85590d161baca029499134e55dc23283c528ce21c4909921f2d9a26c41b68403298609548c85467878a26a404a910d061a12a499493ff28ce100494f9313232259d412a89b0aaef269c8be914107ce49449268f2ca0a3422c2a6970b061a477c06589ab0952588c1af835920a226fc22186df13514146845854d23be45144d586e70f024ec42a9899f0ab2151489a941b1352111c0f6905101d605fc0c28465078a0674b619265263e55dca4c969f253e269c8269669087955de232957723dd41463c095a1113645f48a0925120a249bc7f18838ae17588c2a6908b137a5c2c8c391df01961bac4d553b59a9234b4a18cd6528613b4e4d383e707d2535c9268ed3206d58c636f89aaa30b0bb48c2570b937a4ba444d86b7254956f6ade9328a07f110c81f56238a9a15642a2908b2c465c2ca7a89ab0196477c8c3963114024b22b88cb4d23165c42ab2c9bd2aca24ecaac89a89f1b45848b6520d894226fa76ac99f1daa48328c2c25523095c2eb85971b21ba469cb118f8d2e160c344dd89950a9a2d9c2a9899f0ab2151484586df0dce4cd435b86eb135249048ef93b129d2462c04a809b01d626c4a298e47167649c401e90d5293e4eb486f825517be54bc81b96432726434c86d93b5137e127c92b916d220a42d4204944303b607629dad081236253c496d970513762654a7489b12aba34fc6728caf18da410c60d89a92a26304c9768c6518fa46948dc90c3133e03ac845803d276a35ac8289039296a509c9d68255293e3a049b88e6b20e655245f48bf5181e4ddc6308c7926d2458c8d78bf11a36302c69a90e51a9a31746b18c7525ea4dac7cf8d9923464e1ca1491b520be346468b8d311a5a35246a28d5f2c7e356c6cb935f21c6365497995cb1bfa4234a8c938f093e43dc8b696df1d0642d49b7944320d6076cafb81d91bee548c6f994871dd955264dd89950d1604cc438940502fa57bc9fcc96324215c2e37589bc9f1b154c4cf854d21163e34b858987132226f4186916d07d24cd418693b12e1a1b7c4d4570b9f1a154c4cf854d21165c2cb8d93f9266a0c3437593b122da0fa4b8686df13514fe62a9899f266a46c484090dd234e53c496d970b061a588c7c686eb22da31b482184251cda1074210841107d23d149258e8119ca15642a2948521ea15345b38553133e422c92091df2762506c06480c5135232bc3738b3b2316494404c8c1b28a64144b6f83c92a26435481c8e471ad6304c86f94b525da2f7c6328c7d234a46e47768df303aa03ac4d38c851e5e1bf49789393280a5b0c8b190d30d1606148d790db17d2053488c8d1b17ee2fc46078f77181631848728c7918ba4d5c63a91a3271a46d49c38d1920be34dc68b93612c225464190849b07ae3d9c4e0803528f13bb682889a9133e422c3c0913506be3f8c41c87c913624a841369119207649e40748eed27f15c2e37589bc9f1b1bac25489bcac47588cb8d9623061a3e342a9899f0a9a422cb859549130e26444ca916d13760fa499a830d27625c3436f89a8aa933e342a9899f266a5524b8594952c463e34845854d061a477c06280c9276249044dd8553133e1b7c37386b70dd626a4a74924b1e8a026c04a80992dbe26c40759271007a4eb4a948255280a40dcb1789a70dfa26fc8d6925725ba0db48b9921eac5f26c401e80eb2a46493481d948722e609b490f92a0aa933e342a9899f266a46c484090dd234e53c496d949521161534b11830d16764ec47c692412e163b446728df316ce154c4cf85590a8a1b7c37386ad0dd626a46578c6d18363a04925916d1e8a462c04d809520865b7ca8983c907d2514c886952f182635acb86903721aa4bb482890df18ca40e45ef8c7d296a46948dc9549280a1bf44d38c872a46100cada92f120764e4c8b190d3235e436cb178d1b17ee30447bb8c0b18c2439463c8c5d26ae31d48d1938d236a4e1c68c905f1a6e345c9b09611204e107c90989b104da4a8493e88b1249a4e62813ce4721ea39b48fb951912d6))) (q (ReplayFast.packedGroup 6 0x56765a5959d2e213be6907862d1df15dbe657908125da49bc63e89a92316514c86a91a721ba2f645fb8c0f26ee3f8c63c936922c646bca619357234646d49898d371a9a46c48d291b9217a01fc59d8fe125215db69c4955525ee515495b90d325372cec94d576b937e250c82457698bae15ac9d754b396462c942b794b2aa8b2fc4aa255cd888e4932824c9bf0e0e4aba9c1d383209257346b15547aa8e40e459185831649587e78089c0a8e326ec3e89470aa23269c93c932f1eca54429afcc0b26b158fe83096491a9635846ad963f26be519c7cf961eaecf1b9c4d554bd8ae652f2bb2c7ef0fee40e2bb1d52b209a4a12756d0bd1d5957064dd87bb2b813deea2990d5234e2f6486d8bcf21a606d47bd5545ab96302caa2574bae964e1abb0d5d92c215d662f39758aebf4204976926f18fa46c49789367237243fca2990d5234e2f645fb8c0f26ee3f8c63c9357234646d49898d3726c22fc460590e51dda31d49c6938720be572c69996111a9e56949c5938925ee515495b90d327262c8c592857f0b023b0a9aed69326b95d7604c815928215d36ba689b4aeb74c1c4d9571380be5c4aa3bd0d328ed5146a28870eac274bd487995cd1abd573e82894f1218e351c6b0963f2b9e519c7cf9612aeb3294ca025757937626fc4bf90950e0e230c9fe52e78f6a4b9abaacbd12a5a2f3aba9d0d5234d5d464099154aaaf555cb825733ae665692ba7d247045a5012b55ca352479437e86f92b6ae9b265c4dd974d137a25f4b55574d932e12a44dd574ba71a5d26605935918e947c602b91f0ae675ccc9c557478dfa26fa915c05724555d1609f89fb02815d0e09f813d01da4932ba0c3a307525cfeae99694ae7b54a4979573b834642928dfd1bf140a474ab9cd29121195cde92386f923fa06944d4515baaea412c8ad55c985fe5722b9ad5ff27155cce97b9388a8ef4adcaffd28727115cb68d390d521ae2d9cabe9392a7034e04a3354f5a1a64ada845d08b0aa615344cf94f513660164b9695ff13555cb635b972d1376154c4cf94f513660164845918f136a53a44d880eb28ed479e4d980590616479a847c03d211d5c5695d9478acb7596c4d455ff819657fab96d72d29ea5c544d9573183ae06649e754e7833a1a2c964522dadea5592abbd57713695cbe8b48a2f24955cb6a7a972d0aa61534845972f095226cc18a89ab133e016436f86e70dd648b44d483c913f6539c925572f936626ac4cf86e701d64cc2b96c9ab0dd626f27f0cb23258e2c927c1d25706d9407e6018157180153d6a7a89b4a93f26a4a4f932ea05b100c17391f6a93f069481b53799d0643da795c9b105ce3cac8fb50e7a84a1f2c8fb52eba1963dda838cf5f27913ba6a078ee923e53dde87f8bf52886433486a91a717b22fc460890eb24de31f49788f771fc631e49ab9363235e530c83892eb21ce3bb463a938d26ca46d49898d371a9a4e1c82f95cb1a6635246b292f520a246c49b391b9217a4e0c97b9389271650ac83096491ac24e04a3390e31bf64de46fb92f31f3e573c82e94f11a4a348c13b949eac070744b0155ad87ee0fe488c95aca86f26a49289436abd30c348bc5637a71e5866b08908ca92740dc92b82e306d94eb612a93aca197267c9c890cb001e00444e055a5a0c2352cb2490b19aca42c2b8bd717133d3f364d38fcd207142c68249640a86f4cbc774940eae235c4481c5623ac46269a813cee31dca49e2b17cd5b2a534d7c7cf5495a6aa4e2a821d1a32cf746d498955079806541c60052d9936234f496c967aab8f1f243be8838aa8b439482f8eed2a8941be5a6906f169559ee6a4967aac8b0cacb224f35a0be3cd2a15d42b20c25a4c6a59430a93f300c6008165293d4d668728eeca1bf4e4c86956cf964615ec59250d987f607548fb5549a70e3cb682f95caa93f058c4e055aba41627cc9d84f35ab965842abdcc6d219a43548d390dd17ea510c5ec8bf1182243ac9378c7d23624bc49b391b9135232bc8c5951322c64e4c8d790d329864adc85e957aa3035c445a54eada85a43947768c75271a4d948da93132c22572c82f9387270a32b49c49513250f515497b5565a53e4c7a987d30f1375453e4dd82ef2d395c6e8308d4b2c92357cb1f8d5b28ce4d7c8718f9f1bf64bcc6fb90aaa24f449c32b50ab9c8e4de2b11d03924ee588aa7ad4f50aa6153484590ab2e36422c2a985450ab21534a7a90ab0196267c4de889b0dca26a402b914f0402482c18389bf12fa559494350ab933e26ac92393350dd61b9c36f89bd13520c3492091df276203240628099013607940ef809524565014880899d130e26ec4df84a3221a085ca7983e924a2495c1fc836d27b63bfc4e080eb006a42ac7568eaf230148ae0ce80eb0309588e48292ceae1726ec43896d8a9eb53d44dd970b061a588c880914eac475c2ca7a96230d6e53a469f89b118da4dc41868e6b0a9a2d9c2a9899f21165c6c02b914f135633949d89145018a48ac37586df1e6a56ac59d8c1b1d0203ac01e89a91daa527c9d6918b0132544c221844703d607b4938825528a626fc0c296432a5e40dc86a96c31c8e4e4caae91a72932546486989a7249a3cb4aa4813121b24a741af8df2ae1753d44dd9623137a4ba444d898b250e1bac4d580cb229d53d6a7a970aa5b74b6cb67557ba5b655eab24d2db2c91) (q (ReplayFast.packedGroup 6 0x26eabf3d2712f755f96502940eafc757f4bf0c2ff01364eeaafec05728d657f2ba3d2d1279a269c2419746a25744ac4d357dda4ee5f74b4d57dfa75e5f7651d9208ade35bc40a357db81de182c09e57d9833a4c7abebca0527b9565e4d8887500be015c4d99597133d5f564d2903d264e41544cf803d24563b1c1d29118af9b4b144d457d393765f4cbe689aaafa71bac4d254cfa19e533abe8c9ab2592449437289a8af9f26ecb85887106c6509490157cd934a066496491250dca26a2be5c69f20715bc608e96f0af935264a0257c7adfe4fda988d18706164c4495257c5a2be51fabe1c1c11ed15f069ff8f5126514f6692493d8a5b326c4ac393831a7a34ccb088d492292359496c57bf93760b948fb8f2706d1565e3bf9596aca7594c4dd57bd9342159c2a19208af770d8c1b495f924ae53644df57b9935210042019553a232554a75fcdf71d7d5e069c79780af6f43349c990d717b22fc4605935918ea4e349c38f2d1a5a35146ad945d296a417481c938b2ada3dfabdad5f9136a265490f931f12ae492abd9c9b5132a4632bd8d3f512fe26d2b93d0f922a95b4e81c854f2da5433e76a80b89d5b5de475653b180a2061475e93b0a1eb061475e93baa433056490c52a3ad6e4a8c84a5577aaee43d2a8cd51921e94b0696090f49d733ae487a50f1a8ba43c48718dfb219e42aa7a3c17d030a3d1cb9357af936a1e0c347931ea52b4b7494a4eb5a90e270401c814325ba3ad47a39174a62f4c5c9de52879fc25e549484f7fa7123dfc943535d9bee4bcca94935d28b954ee4da903d23aa54ea9b8c7d113615866aec92852c31431ea7890c71a8e358487750f5a1ea5d349b857ad981e510abd5cbd921b9421e8919086a1df517487752e78b623f32b55d1ef13694f7e7af94f927715d66bac89aaa62726ac2f386fd26253d5e8828f5727bd4c4e5259404ab7726ccadd9313107228e4b558555273556ee3f787f724ee56ea989c83926264e72867cdf7219e4bca9a9c9bf26a64ceaaddc9a12b764b9ab24d0612c91425e84b93b8af533b940a257a7a8da4ee28d3c4eb277148f6a2990cd169a2d2c04f95b4a5cf5dc4973923c9fc74c244df5593a8ae564a937c57109c248f2989c7412d5726849358ff92d5557964d987812bc9530eb0292512b555aaeb4d92772d55519e4d88d3f2aba4174a2e50518eba49aaae5d33b1ef14bb694f887127fd5b5eb6b89baa0ff07eca2655adab5a26a2791c9a71376100c79191f6a1df43c49b68dfb26b6433ea9490cf21dd4df64d98d6b1d864df27b4c9a9080610049288f6920fe5042a11d31b24115186a309422a1d719149044f17a48e08a4a02520ba4163c5c8ef5353880e40ea9bed3811ab6438ca14d5292c9f593ca1450eda1da4df29a6d34d26a550a6a149352a6db4d349b64f9fa8524db2877d0ef1f3d510ea2190eaa103420497652b7a8864bb286ed0dd17ed436e86e8bf4a1ff43fc5fa50d3a1a6436a7bfcf7f256d4dfe9bf95caa1e743cc82850f1a1e2519a832d0652985418e8319312a1d743ac93752eda5da49ba874d0e91fc54dde9bb8fe2a1af435c8d350b7abf242daa6ad4d513754e9e9d389b0ac674a84b195151ae9a454280dd01b13695cdeb9b89a69e573cac4dd579daf3a26d285dd0bb13755da6bb489a0ae275c4c4d1522b8d1248aa816d02d1375436686c89baae635cc44d5559b9fae566ab53c7c32d4d5e9637489aaad475a8c4d0567fa00a59fa947c4a1251d5b7eb6f89bcad0f13a4b435195ae9a4652bd1c19d0d255e86ad083ceaf3f57e415951578aaa455abb8d771134146fe8df89a6aebb5d744d4574fae9a5d3aaf4d5e9137956aead589a2ae5f5cbc4de53abab424eaab76c19d2dd956f6ade89ba9dab3b2c76a56e9add22692af9d74d2be554162b09504a597461c96550b5a2c242d2bcec865112e4c7abc0d78121ed4c96ba684a9264a26eaaa2c68b0d120674a369687027a46744cf80572de14ed64d88d3f2aba4ed2b9ccbe92ec65d54b9c535f97e24d7abc9c9bd12765e4aad8d0372aba46ba8dad4b5290a58428d7d08125da49bc63e92f122c646bca618d351a9a43fc5fa8c0f26ee3f8c63c9357234646d49898d311a9235948d891a5237242f49c18df31fc25e54ad89641234e35145ec95451a595e6e0b793dcaf335dc49dc87bf258d5e5e25b93bc9d6352d475857959bc658d46f257938fe24a92bc8cf4b23b5455e3e29156af1f26cc18589b300be0aa4912578d8eca4f9abc5c96328095e264d0977127721efc93b57879a9a561c69f5785990a5d7abc1cf75241d5a8684696a0af033a0cbbfd63f20d64dbab3ec9bf11f259f49fe577da07255b49aa577ba7d213149a2576190e21f2c8de51d1a3a240f4bb0908ca5eb4bd48285779a35e530abbbc81310715dd64d9856b0ae249dc7ad8ff124d53ac6a5e8eb0aee7294cb6150b19a8a42c2ab6d56d133d5dc695a8a412411564e4d3924d2b2640eab88d5f923b542eeba690bb2421573ea429290aad700e48ed5613a09e417e5918b252d9e15a481c4eeda28a4eba872c4e9224d435684092ed24de31f49789163235e530ca2990d5234e43745fa8c0f26ee3f8c63c9357234646d49898d371a9a4e4c86990db17e2302c8728eed18ea4e349c3905f2b9634cc6a48d652c2646c49bd905b217a4e0caaa956b2b9d) (ReplayFast.packedGroup 6 0x50944d88057254258f424f91ad2d2a061413980c50192560abe7c68b3056269cc0f89bd061a268425497cf084a265443894f322fa59d490f97c91362032c94957cf934260ac4d3868b1c8e5f3cc0f89bd0952269436f8caf190a1b9c60d89a92a2642047be8b3b1e5e43343748b672ea65eac607937718fe4bc48b18bd923164e4ca7a8bf318164d6463d9357234641949a3937b20b626cc1868df321163a04736812903ae3394636967b18ea34dc9c69361270e3cb4b1b89870e4e26fc960980d233e57a4221938f2b420f14a79916107d210449f986a10d3a47d410c982d01925584434930327aa267c39a80572fd65a541a0966b07b64f6aab0cd6b13664a1484696112bb2558481e90e520ae601c4cf582d9352110c18696bd24a25b06b6093baac6f31b467289a10d16607c4de84a9134a26cc186908b2f9253cc768916127e61a74b1b86fd280a45148ff982cac6f35ac4d286df195e1b9c60d89a92a2642047be8b3b13423cbc86686e916ce5d4cbd58c0f26ee31fc978916317b2462c9c994f517e6302c9ac8c7b26ae468c832967b1a6e31d49c693871e5a34cc6a7981f137a1a2c186972f304a34fc6a48d6525ea1a744d884a929e610841f4916113663b449a3937b20b64d849c18e81137e58dc9c5938925ee4dd48fa8f17228a5af4b0497e32afe543a8fac9a52e1a47d2c16d3091f1d58de7238d6b136637cc4df92c1233e4e3ca15908d2e364a146ab886927aa1da498f57c9a9de5f22be7c68b134a1b7c657982b190a1b9c60d89a92a2642044d38f7d1676268479790cd0dd22d9cba997ab181e4ddc63f92f122c62f648c5939329ea2fcc605935918f64d5c8d19065268e4dec82d8d6b136637ccc0f8e81137a03bc30686050c16447c6369285133e56841e28c7500ae603c723938d2d2a4e1c82b9063207a34dcaec9361284e5f3c73681d719ca3cb46998d4f1ac64bd475f877f29b226fc960919f2c6d5f3ec0f89bd061a10948c297b3019647fa75fce471be626c469f94a11a9234b46af8d452702356ca94935b1bf64d34abb908d233e4e3c9798ebea62f47fc98f582b827660aa8e2c9a50c1a181488f92ff238a11944df8213222160ae4d981d5137626d44ca868b10e25294c0f89bd061a26944d0908b027204a40e886e70dbe1ba44d4982b093e26fc97f88a1266a06140be814d02b2484c1e2921f136244647e493bb23be5f8404a927129054cd684193352502267c3a184e9262e195ac15c9a9303e26f44dd8871132a1a2c186982b22c253a4901921113625094bc5921f08ca5f3c1b6940123b6451406280c91e4a3c647a38f1724a205cca07578bb03e26f4186924b2bd253bcbc589beb057607c4de830d2dbe26ec4ca89a529e645f4a77844324260f1490f8f17280a26fc4d88963273e4fd48ea9425209a0d8ca0091db207603140648f4700a205cc7ac5829937621c4a79924b22c2487cbe7518590e22654345981f137a12a418689a529e6015c8be94ef2426487ca0297a513620db495086df29163c944d4946b2b564614928582793520694b0e582590ea59d2c11c9a9137e084c882970d24ae06948f9582183c2502ac0fc6eb1349607620192512fca03b40a281b9037e47ca9f4d2ad30364fa2a4ed5d328fd4b364d28057259a5272c0dc25b13614a06940899eab8b26843e495c4b033491476357e593521004bdc91192fc9604e9db89d73025605e4dd89a72d6e23e437e912ca83b50748ae4f7f9342491401e9370ab0f46c4657937b1352462ca29939321ae436c95b8c7d25e2458c82d9779217a434c5f88c1126ee31e49ab91a32cf6561c9485547a1fe4adc63e92f122c65de48d893672372303c9bb8c7926ae468cb3d8d3726c2514c94d90d717b22fc4605935918ea4e349c38f2d1a6658446a795a5296a4e2caa38f7eb02b032c10094c6a8ef420463e92f122c6436c607937718f24d5c8d1906523624dec82d967b1a6e4d848698bf118164d6463a938d270e3cb469996111a9e5694aec938b2c1e51dac09d3bb2b560bfca35580f934a2684845980d228a603abe1c1c3037a051407697c2afc7015cbf158119bc6379441088232255603e02b89a51342422ca12954305ca4ee42ec97e2affb52d4bfe8ec2b01b5094aa193b8b01741348ea5803934a268484593b9248a5514c0156f1ade204f2c04d0572231601e02b9694afd703acbf5580580be5644ae99706b00748b409e5801934a422caed954527715ffe07480f32075478e0be83c523c55ff64d094bd09ca4ad29ecc9b3099613849ec57fba53e57e498f57dfafbe2682a5fc0eb297d5cce5f48df3179e050ca7a803900865154bfb9732aff332bc8408c7d1352462ca29975317d2436c607937718f24da48b1977926ae468cb3d8d372726434c5f88c0b26b231d49c693871e5a34cc6a79347234a46e49b08df3179e050c948803900865fde6f194b91bc95fd602b97e128d55fce32892ff24415fc67cf97ef9abe37ec9c090e2afdb37cc69f8d491aca3514b208de31bca0cfcab594b89d6b26c406480c513525d748f99279015649c40ad814d02fa46b475a57eb936200f49508f4723b55f2ea1997caa96352c44dd52e58efe4b92bf4cef51dbb0da41b18efd1dba2702b5fc0432d7e270288bc9a5222e490c9dd570780be0614b83817caad31dfcab45539aa72)))) (q (q (ReplayFast.packedGroup 6 0x572c256849f294a26fc97f88a1266a3f24bf591952e9e4874a0289a72a4626c44b1921122d60f04a4357eb9142269497f86df13521ba4373981f137a26ec4ca868b061a26848a292cd27765fac8b591691e8606048f492151e823cec0f396ccafd7269436f89a9303e26f434586e7137626541e298252fd626c28bdc9a511ce475482694869f93117ca7784472f923d0c0c08f371ea207a48e255cb934a2684c15980f0dbe26a4c0f89bd137621c44ca868b061a422cb6f95cb1f9260a4a798f45228a032c8b09405242a48449f986bb258a47127e4c9a1301e26ccc1589a50dbe26a44dd8871132a1a2ca528fc922c245ec9084fc9934a268484589b30d16603c4dd8871132a607c4de86e70dbe26a4ac1830d2b9653bc90e89b1294a110c4df88a1266a45f41e297eb825a0e94b4a55cb934a1b7c4d486e90dce607c4de89bb10e22654345830d01de1ad4305911f242a480c4cf95a1078a57bc90f942500ae4bfc97197b52d2a26fc06594051e7a110c92395caab0726944d089b33056603c36f89a90dd21b9cc0f89bd137621c44ca868b061a422cac197eb095a127c4df94a511424cd47e48f8122d645a40be8181264a48549088f4d02b6269c4b193f3249a5014a2790a69f0360acc0789a5134226cc37386e90dbe26a4c0f89bd0d1626ec4ca95832fd621c4a52908b093e26fc45093351f9222b44578e6b1d0255dc2568ce51836544c840934716ce462ca299753195e35ac1868df32b420f141e098252f5e26c469f8f81232a5d3ca0289a7190e548c381896912c6459c9bd903b1bca45bcbd591b929421f1460790c318da4ddc63e8c7925e24d5c8b191a32ef259ec69a8d311a9a35249c18d6525ea3e7c6fd90e32702357c8a48eb128453e06c0f89bd0d1626ec4ca9825136221c4ad097af243e269484594a50dce1b7c4d49583093e26fc4509335115a12b4374830d228a175438d9241277649c41b592cd1f02448caf98f27273e1654bf191d5277a411c4cf52cd937621c4b6e91bd11ce16548934f81b03e26f43458995304a26c418693bb24e20254bf08871243e0f041e289a71f025b3488b924d237e3ccc78d812b23b53e060d181e72076061409594829f93607c4de89bb061a26944d0908b08be53bc0be8181243a03b488c814d02b207b49dd812b1f915faec0f89bd13422694345980f137626544d9982b0dce1b7c4d4958310e20c3484596df2fd645849f99215240648449629425294a5ed48bd98291e8a032c7c091c4a2f7607c4de911d088611944df978b12c2032c98a8248afd7607c4de89a1134a1a2cc0789bb132a26cc37386df1352560c3748871061a422ca79917d294a53bc22195a1304a487c4df97af114222bc456933525c6031406580c9280a4a344b1939f2f624754a1297eb133e13a48bd5583937621c44d2911f2b0657bac07d80f134a1b9c36f89a9303e26f4254830d2dbe268496683ad13614b364d2908b259a5d0298bc9a513524b14345929f303e26f4254830d2dbe5f3c8e2869d20365cbcc1283ad1361406ec0f89bd061a447422197c92932406c0659316af9f4514a7791ff1da24c7ac07c9b33056607c4de84a9061a269436f89a92dbe1ba434589a12116603cbe7899510e246148b083e907ce104c21193f3258a5ed48e2869d2c0a5cbcb1b8fe2ac0b2654345981f137a0c3488e84432f92526480d80cb23fe46328e2c9a720fe5b32bdad14529de5ed41b1518590e22654c0f89bd09521a2c18689a51342422ca79917d294a53bc22195a1243e60344df97af06c622bc45680cb280a4614946899f1ee213a47ce89c3277a12cc8ea57cf934a1b7c4d486e9303e26f4254830d1342422cbe7916107d20f9c9f992c52b2e47dc8e28987137e581422183f72aa54716c0f89bd095226944d0830d0dd21b9c36f89a921165f3c1f4959723ee45849f992c50d1647144d3869d261211947f191452c6f032ca0291f5a48e1bf48fa4fe3ab420c348ff982d1fc63e3a984c9a50dbe26a4c0f89bd09521a2c186972f20f657a4be49499203626fc06592ab23fe4c228e2d81f137a0f9c1f497b929de11948e25597934a26848459425301a0b941779597228a556abe7c9bd09522684a7997cf27fd47164d4840120fe3da488d580f934a26ccc1586e718361b7c4d4951321024d1c3748b672316514cba98caf303e26f42548b3b134203bc30686050c16447c6369285133e0f1463e8057301e4694b4a818520ae05340ac954d2bb247144d38c851e5e3df497893932f562f648b194f5181e416c5f99377181631e49ac935718ea468c9c69065270e418cb1b8995130e5c3c8fb5637b03e26f4ad084a90d1635ac4d9830d1d0260944d88d3f2942430ca138d351a9a34c46b192f52c6e21c4bd9921f23fe511495056379cda47dc75f83ff1e5a5f8c0658ce4a38b269488f95a10d16607c4de840123ee10f48e29342af9f53bcc06582b827626d44d286df13521b9cc1589a713662684c0f89bd0d165f3c4dd899510e25294ac19637093e46544df871b2dba46f435792a6ac6f26ec43889950d16269436f89a9134e607c4de830d211658dc065871f3052110c4df96dd2be241f2b1bc9bb10e2265434589bd2f9260a4a79914522c250149f986bb2421560e4dd8871061a269407786b50c16447c97f920329d2267c1e2921f137e) (q (ReplayFast.packedGroup 6 0x261c4df981f137a26941e495e92b294c6ec0f89bd09521a2cc07830d134a2684845931b0dbe1ba44d4969100be0f24b6f916107d24fcc9259597258a112498b918d01964eec0f294c6a31b2684a7783e707d25f24a02924723194c5e4d2908b303e26f4254969122c24fcc1e484e909ea42444cf89b1262e093cbc7518d934e482496a924d23121044a05509189d213d44cf89b10082424298bd81f137a0f9c20e840f262d4c6ec0f89bd09521a2cc07830d134a268484580ef0c12182c998899f2d22017c1e483e702fe492ca7786df0dd226a4224931b22ca07b40f481e123ce4eecad589b1047251acbef97c907fe269c047940b023647f2c07c9b5303e26f4c07819d13660c346f989a51342422c74086e70dbe1ba460d89a9195e2d9c8c59513231a26ec735899510e23bbca529335243a26c469f94d52c7a26fcabb88a1305208ec8ca974f19ca50144d38c872a4625a44b18de5273e484484988e922d631b47b483c507825482c14c9bb10e226540ce982929e608e48b093f9280958f64dd89951352607c4de819d061a2694845849f2bd260a4a79816d04724584a0293f3248e596aa6ac9bb10e226540ce86b50c1a181497f94d5242a480c4df95f9284a127cb1e92010472513299ad18d137626544d98871301e0674c0f89bd1dde529473589a50dbe26a4a89918b0dd22d9c65786e718360c346f989a121163a048a287293052339424f89bf2aee4bfc4509335259a4904bf093bb134e321c765982522d645a4a7492031e3a26c469f87c518da40dca9794bb2aba3da2c12c9a50dbe26a4c0f89bd061a1ba48a289a1211626ccc07819d231a26ec43889951dde5294c14849f137e4bfc45093352776026404992411d964b3464389a72fc239ac74095770e523394a89918b16ce1b9c60d8df302da0f141e09825243e459c4d88d3f24e204d48bd9211240625843e28de5033632bc63693f32cb63bc49448f68a2f726c445088a9134a239c8bd903d2906528a777d18d137621c44ca89a50dbe26a4c0f89bd301e06744d989a129de110c4df94a51dde5d1c8b0921112c65b0a777c9a51342422c4d9980f033a46344dd8871132a1b9c36f981f137a53bc4d48447243a4d0ca528443137e228499a88a91cd63a04abb8d3f1362544c8c586e916ce32bc60d830d1be608ec22f919519ca5014643896912c637949cf9211207a424c474904d18da3da4a50903b01da3fac0bf8eef03da4eec0628ec525113da6840934726f646e463e92f122c65de485e94532ea65eac607937718f24d5c8d1967b1a6e35349c18bd91ad626cc59d89a11a6235246b292f52c823e7c6a28dfb1a5a438c7969381270e357c9c694b518ea417c9ac9393181653d45f95747934a2684c0f89bd0dd21b7c4d494ef0892422c8c689bb243a26c44d9980f033a21c44ca84472686529422189bf11424cd4a5688a9061a45f41e2921f06c608e40628ec5280a5f249238963134e4e7c81e8137023e04d40998195209a500481d8f5d2066429404c81a5290656aaa56c9a5284a0b8c1749271220e40dca5695aaa687269436f89a9303e26f422189bf137621c44ca819d25fe52928c6c9a50dbe26a4374981f137a603c4d0908b09524634c06934322c20fa4ba38995130e1c744df95e9088605b40bc8f6927e64b14c1693dd015204cc09b94c29ed326fc4d286ab02663da489183fb0c864fba7b4c13723ed5d1ec0f89bd268645848c689a50dbe603c0ce830d1342422cba393f31ed25cbc0b6965b248e08aca024f69934a1b7c4d489a121164d0c8b0981f137a5d1c9f992c507ce463418684a92dbe603c0ce89b302663da420991c50d3a58127b4d80f134a1b7c8c693432e8e26844d9908b301a26a4c0f89bd07d204cc232916127e64b141f3830d09525b7c0ce8199134a1b7c4d4981f137a110c4df94052f92491c4d38f69253e47e479195d5295d3da64d39247134a1b7c373908b294a5b3445095d51ed24cd40bf5747b03e26f49a183e707d226944d0908b231a603436f89a9061a12a4b6f86e90dce603c0ce89b30d561834302860b133e4c6cb978ed102da6094ba39185137e4bfca6c95ef1f8a49f48ff91f9254208e47ae94052076491c7bc8f2b286d4616c0f89bd061a5cbc0b684a9230a19048fc912307f656b492393eea30b12a4768819d263e487c8ff836d0472495ca0292471dad5d1ec0f89bd07d212a44d4830d083a104478b940f2402494493e963b06d94c6e4d2860b133e015c30280ef303e26f41f383e91342422cc06819d061a4474221844908ca26fc7f5930d25fe3bbc88c815d03da07a40f090572b564eecaa6929928d608e40628ec527ce0ffca0297c90eb21d8ca40928d134e4c6c90492d52816044c7b089c1063e4f829a1c9a51342422c8c6980d303e26f436f89a9061a12a4b6f980f033a26cca79917d223a110cad083c5137e261cc1289b126864bfcba39185085e44841d084192f9240ec4d381a323895d1e4df981f137a0c340ce84a922fa261cc1289b10266594a9a1cfc5268649f49e6836d2e8e4aaa8c6d81f137a12a44d286df13521ba4c07819d13660c344d091450e4e53bc8ff972f29e63b44be7817907d2463494f93bb24a204ccbdf55d588025752c07c9b5301e26ec43889950d1660ac4d9981f137a0c344d289a121161b9c36f89a92b06) (ReplayFast.packedGroup 6 0x37cc59d96bf290e548c10881b125122c8c7b48d2d290a3514ab68d6129e243bab5fcdf3167626840a197f900722c94bfb8eb12c21445e4d8924d1352607c4de94ef0bb2451418692412776445c0c2969501260264a91814d074a48bcb5f8043054e4a52bfec9a128e221bc3e892e5190e5ff49fa938d12c24e1c6f28f34a4ff603c9269215195e306c5f494bb21fe4adc91e89a10bb22d9cba98bd917e230449bb8c7f1352544c605935918f64da48b1981f137a5a942568ce52ef256e44ca80ef228a53bc9d8927f1d0212a4735957720e64d1c8d2905b1be6269459d955129d252c44d88d3f217a3c3c4cf86170c0e4c9c8ea8f252b420f2493e8fc5136635acaec9427215a468cb3d8d371a9a358c97a8f9f00a201540bc81732d96050c636803918ea5fbc643938d25b64e1cbfb8f2d041e34cc75f952320755fbe0d981af24f13e7e69f89b10bb24514c0f89bd061a37cc92093bb1d96024c93880992d7e066c0ca92892ad634c47cf8d492fdd42b69b58c6d18e955ae4d8952f2fee3c6cab556bf813226c49388093030a5a540a1814d008600e481996bf215a43ea792c9a5167637ccc0f89bd061a603c5f494bb228a26842ec9215135232bc60d923d16ce5d4c5ec8bf12a26302c9ac90ff18224ddc63d96a5095a3394adc899501de53bc9d8927f1d0212a47359577256e31fc9b491632ef25544a749347234a416c69f90bd1e1e267c30b860723aa52c499389b122d23fac6368c7526d6468cb3d8d371a9a4e0cbf8819b032a50fc02f816b136635ac2568ce5095232bc60d830d1be64a64aec927d1f8a3c946f1836b25b6509496b8c869e4b26c425489a9061a0cec7928f1d1e324edc8ed90fb012600e4b0f4f25936226a485a83f1287242bc8ed90fb00723c0479289c104224a0aa1fd81f137a26842ec914524824eec78e8ecb216a5054a1f83f2afe33fac998911b02fa060c4d98d6b1e7a528402a814d2bb248bc6988d630072352497a97f72fe13c3e69f89b12a26462c5b38c1b00ae5f8cbf08c6d1e0e3c3caae95b518ea54bc69a939326d63534a7a91a327065154b3d92f71a625164aa493b4aaa31ad44d256a59342603c2ec95b9132a4854c0f80ef228a26f4a7793b113520c34a79924b2dbe458492696a529d226c439197d6a73353849dd92e3030a5a540498099055e3bf40a683a52529523e0ce922b007a5fee0a9922eafaf607c4de830d24960f244d995a113525b7ca798995134a3c9c4cf8f9d0c0e4754a6c927d299657d49718f1f1e2605ccbeb92829e4f538402b97e327764b8c7928f27299657e4bfd948f2d3d5a96c0f89bd079226cc92695a1132a03bc4d281d5083e47fca3f97452686067430392132d4949fe4d4981f137a53bc2ec9145061a127caf4821329e65b7cc13952322c2493481d84072f1653a44d894e1290e49fcb04832b091a0abc78e939924825544819817902e64e5abc5c3e92f154ec64d489bd061a26fc24f95e9042653cc7a296df2b420f24c13952313664d4c81d92e5080e26c48889647290e49fcb048eff07b20abc93e8f1d033a4ec494a52158dbe2692a34d5d9296a51a48b8548db03e26f402b946b248156e6c0f89bd29de17648a2830d137612a40ea972f29e63d14ad083c907820fa44d991ff2b7226a4bc589bf232a4d0e4c381d501de26949a1900f0c2e5f644cf933f300d46564dd89a5209a181cab1899f2f7e5f8abc5c9a909520c34109982728ca3c34bf08173250556e636f89a4a68753648ea819d280e4a7ca3f529385524a4ab09cf9f21c637ea91ecb3b1342514c91e90cd2302584a98dd2f328ba54a2b3cc77f2cf1603e4da980f303e26f418689a51342422c345931b1376265443893432b7212b424f805f079226fcbc5921d232a5d3ca02941b136226a4154948d22c2117490a921127e6258cb2d92c51ef252947b593ab244a3d2c09996cca91b603c4d289a121164c6c4dd93432b72017cc0f89bd0792127c4df978b243a26c415484ad283626a43458995280a5d3c8ca8871061a45a4a4697a5242a48444b18f79294a48949d5824d27e64b1409996ccaf4b26944d0868b263626ec4ca981f137a56e4256980f2686017c1e4849f137e5e2ca02948b211648744d882a90e061b9c8ca89a72f4a21c4ae0830d11ce52b491291e704a2092c4cf928109d2482432b92fd25aa3dcc7ba8f951f6a16148ea8587227e512c7c39418a95b26944d0908b263626ecc0793432b72017cc0f89bd0792127c4df978b243a12b4a0d89951352239c34597a513625014a4594ad291a21c4a5291d5209a53f4a439090a9fb41344d8868b0cae3ed4a4394fd27795e2e4dd8871132a1a2cc0f89bd061a269484591450bb253bc92093bb22d245ac78e86e7242a53a490196dd27e626c4a128595134e1b7c154836b0cae26a47998107258a502c8df813323d156e69a1931b137621c44ca868b301e607c4de830d134a268484583c92d22492c8bf94ef242a4844a74920327e626c4adc86df019626a4be4978b2dbe4b14a5292212f1e4eac7a5813323894d0e98d89bb10e22654345980f303e26f418689a51342422c305899f07924d0c24f89bf25fe52948f389b129d24874a77916aa687603cc0f89bd134a18241e4860b133e03bc998931b1376265418689a1249645fca7489b126864c0298dd80f2636))) (q (ReplayFast.packedGroup 6 0x26944d0908b16763a0491889a9195e462ca898443088e112460789bf249a4ddc4c3907318fe4694be28e6b1e4a06740cc96c303360654be4907f19ca55dc37486b5190e46e45b38c6d2db653a4a5892f12ea631e44d88d3f22c62f649ab94af2ef22fc48d1904f05d242f4605967b26b234dc63a8d4d271a4e0c9c38f2d1a6635246b293ad0c2e181c9938ee123aa56841e4845f02da05e493e89b31ad64b8c1b695d925ea4b6c0628d5f1d7e37949c0903b10420ca49b681a3281a515c82f8dfb2eba53249ad92892f6e54a2770c9a5303e26f491889a9088626fc4c389a12f8a603cadc8f250d6a52c4077844929d226c459d8df317d2306ca5d95130dd22d9c636819919ca5b0c0ce97c9190e39ac74095771a7e52bc9d693270c0e32bc87f8c0f26ee31e49ab91a32cf64adc9a38c7f234a46e497891632ef242f491e975317b22fc40ca819b20e6111c88e830d1fd63b8422e8eab2f1a55ae4d9824b2f1d5e367f58d3f1a6e35340cc8ce518da306ca898c0b26b231d49c693871e5a34cc6a48d65270626c4174819503360674926918b297637cca5292992bb24a7c93e8d5f21e65e3402f816b1ad63afc96d903b2fee068ca0680391d5f3abca00578d93620ba4785904f1a7e2d9ca898c1b02fe07b488c815d2b565284bc68f1b2ad60a547b453ad9e0e267c02b803d28d64eb2755c2e9209e26944508969264e37944cf976f04aa466a770c9b105d2261c077981f137a0c344d2917d1e3a3c64bc78ee10c2e181c94c91d529b23f1493e95f506da43ec8ed80c51e023aaa770c99f00ae3b82792d81f137a48c44d484432f8a39ac740980f223a111c4dd89a5134203bc4df8987249a4cc44d995d513623c94a60948f133e185c8ea95771a7e32bc60d8be9297643fc95b93472a26303c9bb8c7f234a5b2c0e88ce5237231b463c936922c65de485e91ed190e4d5c8d1967b1a6e35349c18d6b20e6462c6f98b3b297a52c4bea95d91ac64bd4924924324be2d9c7bd8bf118164b6c9ac8de318ea2084197938d270e3cb46998d491d7e357c81d91192d2a4e040d1805100aa4db46fd935b2a52356c6a296491a5a4e2c9449389041e4e5c97b94571e0a515482794f520be4e4a924c7191e4952f635a89a4a7cf03bca47899f0d1e1a1c4d2924d2982607c4de9331136626840c2969502a6057482b922f2faa5a8c9f3875d297a4922ad8c9a92a2632bc60d8b3b134246bcad894a1012a515c81d4f25934a2684c0795b9303e26f491889a9088626fc22389872f8a03bcaea8d3f195e306c5f494bb21fe4adc9a39513181e4ddc63f91a513625b2c0e88ce5237231b463c936922c65de485e8e6b089237cc74094052f921ad4a408c8729624d5c8d1967b1a6e35349c18f2508be55dc0be97f129353c96c0f89bd01de4cc46b589a51342603cadc89bf249a261c4d995d51a7e26c4b6581d119ca32bc60d8be9297643fc95b89a92a26303c9bb8c7f18da31e49b491632ef24d5c8d1967b1a6e353459d918b0dd22d9c7bd8bf118164d6463a938d270e3cb46998d491aca4bd49a391a5237242f49c194c10d6a52c494c907f280a39ac4dd9073061a37cc8458e812aee52bc82782e92a821e0cafa96691e7a3afc9178eb124ff51b49045669935240ecb4a80ab28ad5506bce94d8a95f32bc87f92b7181e4ddc63f8c7926d2458cbbc9357234659ec69b8d4d268e46948dc90bd137656d49488de52f2a259c3e290fcabab26944d086b529d15f16c0f89bd246226a422189bf130e603c223924d089256e418689a51342422c25481d52f8a06740cc96c32f9241fc91995d5295e26c41d6974528da491401e92091256267c96a86170c0e55048a054af937a5f7c909914125a957560ea981f137a12a44d4830d134a268484593431362453cb2995d5080606ec1f494aea6875f7c9a192d4a4670754a6b92332cd14d0e0ea89bd0952450417583e92b42537486857c583aa607c4de8443137e111c07793312f8a5b2c4d9913d2ac626c43bf95a1209a4d0a918c6df13495a960659602a42b26ec4d087bb275e3c547f793f4ab73306cc078be9297643fc95b9347247a03bcc0f89bd061a37cc4d289a116763a048a285d929de2d9cba98e4717b22fc4608937718fe56e44ca9215135232bc8c59513234a302c9ac8c7b26d2458c82d93b12d4a41547a283c5095212b424f8c6d22d245ac7f58e6b19ca3ae463a8f4107da3d2ca7494b12aee4e3cbbc936b136234fc8d1978f217a59ec7878d37133e3534303938321be4e1c7968d33246202549289733aa5e4ed2918ccaf18362fa4a5d90ff247a2d9cba98bd917e230449bb89a92a26302c9ac8c7b18ea4dac8d1967b2316437c9c38f2d1a664adc63f936922c65de46f98b3b13424eec02f80551ad647446f18de52f2a54bc194831d065e1f140d2961d246256d496b93dd041e4e4c643816b2e65437e59d89a1271a516464392f71e5e437ca2a56a5b03e603c0779145134217644de94ef2b72265490a93b113520c344d296a5095249fc82c83c102b645ac0bf9551a962526e02b949aa4ff1c8c93f4f35a09e54bab5fcd6b195e306c5f494bb21fe4adc91e975317b22fc4608937718fe26a4a898c0b26b231ec9b491632ef231d49b591a32cf634dc6a6938d270e3cb46998d491aca4bd49a391a520b64d849c189b32316) (q (ReplayFast.packedGroup 6 0x52846968d451ac243cc82b9487249a607c0cd819526a61bf46439073268e46948dc9361270606744de80ef061a37cc8458b3b1d0253cc92583c902da26cc6b5940f24f2024c04c809b24e240cc96a89bb1cd65f5c75f95d9264e267c9d6803d254252bc9288141068255dc20481ad27c14b5692686fd248e075491983e92e8a4b5493f528b934a2684b61981f03360654bb9924726a61bf44d489bd061a422cbef94e909525cbca7996df02da0fa4919940f011e49429a9d523304e26a40ce89bd061a26fc24f95e929e65b7cad0816d20764d4c932940f25163f14afc80930132026c4d89033292649c478c90faafd3607c4de92312b72306cc078be9297643fc95b9347247a03bc1868df3134a26848458b3b1d024cc44d98d6b2fd23d141e284a9095a127c636916902fa060c4dd8e6b19ca26fcabb8c7d22c23d041f6805700a20154a0d94e929623b1c4cf89a9195e26c469f924500724c9c8c59513029a46943e297f72bb2303c8dc8fe126ee4e4c63c90d726d22f648b18bf12ef2302c85e935918ea4dac8d1967b2c223cb49c390df0dd22d9abf4c0ef303e26f4bf489a92f8a3cecb6257c5934a2684c0795b9303e26f4077933113665f1491897e9267e4f9cbbd849f095a26ec4d4908b249a530475494b12532575464396dd25ae1bf494f88650f8a5014b7691d50d0e1a3ca4788d124124ff4b09d775133d57564d289a12f8a607cc0780ef246256e4bf4933f1d5252c44de933113664f9c63696cb249a5304aea8d3f1cd63a04bbd849f2aee12b4672908b242a26ec65789a91ad652ec5f48df31676584c79e95230346054cb4a974f041e06c49ee805700a2015492186870d1e5f54591809516ce5764b5f8f352af5584e0778c6d2a26462c60d8df3134a26848459613209e3c249d696472bb24c9a754c6b513494f9eaea89b0aef7607cc0780ef246256e4be297e9267e26ec4d489bd266226cc18689a51342422ca79924b1da25b7c8b0924d29d252c44d894c12d960744bbd8c872dba4b5c37e929f10ca1f14a0296ed207a47549f39208aef7607c4de9231301e03bcadc97c52fd24cfc7358e812ef655dc4d4830d2dbe26844d294f322c253a44d896cb03a2339469f8c6d2962493484592152a26462c65793311ad626cc60d8df31d52413c78493ad264e5764b238f3d2a465a5483f820f00ae014402a92430d0e1a3c888cb672d7d591eb6581d119ca2fa4a5d90ff256e303c9bb8c7f18f24da48b1977926ae468cb3d8d371a9a358c97a9347234a416c85e93831676268481d922f294200f46988d491abe4e049b68dfb21c64d6c6f18de52a522084bdbd05f2f6d3aa6c0f89bd2462603c07795b92f8a5fa499f8e6b1d025decabb89a9061a5b7c4d089a529e64584a7489b12d960744672924d298234fc63694b11376544c65793311ad626cca5d8c1b17d237cc8458b3b2c26548c0d1815320fe06c49ee92432faa2c8c04a8b672bb254bcabd5613ad96074467294bb17d22cec4d0903b245e528492287c5235d5dee4d089a5303e603c07792312b725f14bf4933f137a0c34a79916129d234fc6578c1b17d252ec87f92b7268e26a4a898c0f26ee31fc8d28c6d18f24da48b1905b2dbe26c4b6581d119ca5de485e924d298252c499889b31da2492c84592151cd626ec8c590731ad6391c91e8df31d02467c1099523207648bca50946d248a00f469a92090f8a267c6a68617264e4e0c8ea95d91ac64bd49f38c8726ae5dec8d1906b2cf64dbc6988e831a9243dc6af938f2702584c84653e781de5b2c0e889a913421bf4bf792770ad650140b9894127cd5dee6b58d3f21fe4adc607937718fe31e49b491632ef226c4a508d351a9a26ccaec8d6325ea4d1c8d2905b217a4e0c4cf8df3167626849ab91a32cf634c46a48ebf1abe3cb49c0938721c64e346fd8c752bee4d646fb8c0b25e62fc4a948bd91ef65edc86b8b6720be4a6c28a875d0fe65dea99fc9a9137a0c3425481d5267e53ccb6f903b22325a54926947f2a46068ca0693dd00a201540a3841b041e3aa40558edcafd31b7c4d257c5a46203bcc07981f137a0c344d089bf093e53cc925916107825f14a7489b12fd226a41099523207648bc20380430072591c88883d707b227040288ee182b20612bf4c6df13495f164d2981f137a26fc24f83fb07d21b7cc115231ab72603ca5d8c1b01de2fa4c0f89bd061a37cc4d289a116763a0491883c52f8a261c7928e6b2fd206740cc96c32ee65f24672948b13521ba435a8c872a26110c5b38c6d29d255dc4d88d3f07564314a5757e9b03e26f41869231078a3c9473589bb2f8a261c82a911d2b72306cc078be9297643fc95b9347247a03bc4d289a121162cec740933102fa26cc6b5805700a201544cf860723aa51d41d590c51d8e491401c94250f8a1f447f08d3f2fd23394a0d89a9195e462ca8984432726303c8f690d726ee321c5ec8c7f25e24dec5f891632372302cbbc9359217a31ec9ab91a32cf63b8422e9577232609e46918c6d235d3b866439795134a015c4cf86071cd626ec4de830d1be63a048bf94b118da40f463a95d9271a4e1c79696112aed5fa618684ad0196074412497e902893c964de84a907ce45f2be2d81f137a26944df84430dbe26a2918d5b91836603c5f494bb21fe4adc9a3923d01de607c4de830d1be6) (ReplayFast.packedGroup 6 0x4752a46c6df1349588e4d38567137623e437e89bd29de1644a79915d093e23a48979622ad772cec4d09231134e3cbc8668c851836603c5f4981f137a0c346f989a51d0226fc960849f233e5aeca4689a9195e462ca8984432dbe4e4c84094f32a62435c9a38e4722c243fc5ec937b18da303c5f88c7d26ee302c9788c7926b2458c9ab8c7520b6468c9c69065270e418c69b936126a639aca74938f1a7e35348d692470402490c67295b9280946b64d0981f137a0c344df849f291a26a422194f322c24d4ca748d3f13623a049608e6b271e26ec9188c85134e46b4c0355b996ce4a44adc51ad995e306c4d4951321022694c0f89bd061a127c2218c6d18fa4bc48b1980f17d25b7ca9890ff181e4ddc63c93572346419459d89a11e5e43348c5939321ae2f645f88c0b26b231d49c6938720c634dc6a6934726f6416c9b095e9079235ac4d98e47233e37cc0cc819b032a05b467286e9281e2d9c04992712e7246b47ce92eab00f26844d2981f137a0c344df849f291a26a422194f322c24d4ca748d3f13623a049608e6b271e48c44d39539137632bc6428c1b2a2642046368c7d25e2458cc078be92dbe54c487f8c0f26ee31e49ab91a320ca4d1c9bd905b16763cbc866918b2726435c5ec8bf118164d6463a938d270e418c69b93612bd20f246b589b31c8e467c07798070196538419583270dd22d9cb0c94f52bfe4dfac03ccaf183626a4a899081134a607c4de8c6d18fa4bc48b1980f17d243fc607937718f24d5c8d190651676268479790cd23164e4c86b8bd917e2302c9ac8c75271a4e1c8318d371a9a4d1c9bd905b26c257a41e489b31c8e467c6f98ce50dd22d9c9489739211a3e7471e8e3b133e0f6cc035353a91a32bc9188c85183626a4a899081134a607c4de830d137e127c22194f318da31f49789163301e2fa4b6f953121fe303c9bb8c7926ae468c832934726f6416c59d89a1134e3cbc866918b2726435c5ec8bf118164d6463a938d270e418c69b93612bd20f246b589b31c8e5aec8cf92c101de37cc8458e81302a33947968d331a9e5c34923940524861aac343868f16ce53d4a2a92f727124e2c83093532ebe352c6b292f52fd234fcadc938f1cda1094aa2947327722474b4b55b99352544c60d89a52e72423430b95b92a555fa63478687233e37cc4d289a12116607c74097df0ad615c476197e8a6a71a3c3438d371a66353c8cf8df3134a2684845981f1d0226c469e97df1a9215ac2b88d6525ea3b0c96c97e9ae364e3c73684250fa26002b86d81f137a0c344df849f1352110ca7983e9134a57a4ad6970d220a503c8f986e924ae05cc76795aaa91b1b7c4d256bb937e467cc0f89bd093e4b0459d89a12462269c79790cd190a306cc078be9061a269474091450bb253bc5b394f324965d4c723916107920f0486d8c6d136635aca9892b7236231f45ec92f117e24d9c608937718f24d5c9b1905b0dbe26a4657918b2a26468c9c98c0b20ca53d49ac945518ea4bdc86f9389270e418c9bf8d3726c25aec73594e92a724e3c4d894e106420cac193831b2c3252340bc943eac3303bc6f989a52732015c028805525ba267ca6086172c324c9ab5dc9a51342607c4de830d137e127ca7794f30dbe26a492585d9228a0fa4b5d82ef2c125af4c168ecf2a1d5aeec0f89bd137e127c18689a129de492c1e489b329e645149608e811a7a5aec9c78e6d084651d4ae496bd291a267ab5dd81f137a127c18689a129de492c1e48d6b233e48c46428c1b301e2fa459d89a71e5e43342ec8b672ea6436c95b89a518da31f497883c12a622f645f88c1126ee31e49ab93630dbe32bc8d1906523624d9c82d89a92316544c605935918ea437c9c390631a6e4d849c994f528aa4bdc9c4937f1a66353c9c18df3302a33949c5942b1366391cb9c908d201e185ca9597cf2b73267c0a9922aa463607c4de830d134a48c4adc974d2d76261ca7989bb137e0fa41fd86df304556e6c0f89bd246256e460d980f17d252ec87f92b7268e48f41868df3134a26848458b3b1d025fa40cc96c32ee6339492389a9195e1ba435a98272316544c5b38c6d181e5d4c63e937717b2469463c8bf123724da4605916326b25de463a936b21be468c9c3967b1e5a34dc69993611a9e4e0c9a98f45078a12a424f9169137639aca7489bf2aee3d041f68d3f0dfa54bc6439291276a2c8c7f0932f035a06dc3e2928ba48a5d129a9c9a52b725fa435a977313525b0c9238195033648c4c0f89bd061a4d4c94590592dbe0f040ad84a92aa25ab2945d80f2fd2066467289a5134256e4bb98caf18362fa4a5d90ff256e31b463e89a92a26303c9bb8c7926d2458cbbc923d0dd22d9cba98bd917e2302c9ac8c7526d6468cb3d8d372316437c9c38f2d1a66353c91886b5251634fc6a48d651362607c0cd81952d86491c9a99347234a46e49b093832a46609c4de8df321162cec740903b294234b46a28d6121e649e4254849f1cd65b6cabb964121de378c6f2952f20ba0d144108325209e4e2cbf1977da0be5df293cd80f2fd2066467289a5134256e4bb98caf18362fa4a5d90ff256e31b463e89a92a26303c9bb8c7926d2458cbbc923d0dd22d9cba98bd917e2302c9ac8c7526d6468cb3d8d372316437c9c38f2d1a66353c91886b5251634fc6a48d6513625b0c92395232076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f497891631352544c607937718f24d5c8d19065247a1ba45b3975317b22fc4605935918ea4e349c390631a6e3cb46998d4f238612a41f3830d2dbe5e2c4da8987268e469482d9361249a45849f992c523160fa473681d51be62cec740846508861124abb95b5272653d4a2a92f727124e2cad297952a5e0254ac9924720fe0784b6191f1030606047df899f2ba6420c4d98741074653e49595593934e0754ac9578b934a2684845923123764584c0f89bd27e61b7c4d492c52a261ba45b38c6d07ce0fa4736980f134e07542548c1b2976321c5f4830d1be62cec740914529de1ca492597b919ca26d472396c12f16453c04a809b2a3226c469e952f2b6a561a8ddd1c3134e0754c0f89bd09520c344d289a1211645b48be91bb2ca653bc1e283c1136a26c44c386df13521124955907f2686032ca6352ab934a1b7c4d4981f137a0c3425489b5130e0754b2989b122fa0f044d0916d29de4474918908b033a1c64c00942525a24ca4ab197412556413484180571e4247529a1c987134e50149a1907f2465470e4d3981f137a12a418689a5137e4afc8b684430dbe26a295fc9bf07f6607c4de84a9134a0fa436f89a90886608a8ddc9a707f607544de84a922da45f48dd92bf23864ca4a7783c52ac65094175910d249a3bdc0d496d0a463269437389b51836603c5f4981f137a37cc4d289a116763a0491889a7190a3cbc86696bb2e9a26544c389bb1cda26fc960919f26a64e3c1e483c50782391c6b5953121fe4adc9a386df18da26a46578c7d2316544cc0a937b25e24e4c6078ce522c6435c9bb91b90dd25de45ec8c7916ce2fc49ab94f51816468ca2a93592cf64bdc63a8d3728b24e249b0938726fe4e2c699964920c2353c6a595a51aca358484692f527025d8ca9590e30c2e37ecb8b90ab29e24d72b5dd231134e607c4de830d134a2684b5d9055078a3c944dd9353137e1bf447c8fad23aa47b4897911d22d6605a9a9d81f134a57a436f89a8ad7748c44d380ef303e26f418689a513425aec37e9353137623e49cf8fad23aa588cb619331291a127c89786b5302d5236c0f89bd134e1bf4a4689a9137626944d088f91f5a4e7c8ea96811366603c18696232d8603bc84596df2e123b44a7980cb22c2501435592d7302e5b74a9c86870d1e2344a6896970f8a4a7c81e814312823dfcb099274ad034474b405623934e1bf44dd88f91f5a4e7c8ea89bd228a53bcb84849f225e605c8b086b12c465342b84c9a7137623e49cf91d528e226c437e94e129e64d048b098172a725c229a9d2312d7652344d49513231632bc4d386fd183603bcc07981f137a0c346f989a51342422c74084a92dbe4d4cb619331136635ac80c94f31da231b499591950d0e1a3c3928c8521022fa459d89a1134e3cbc866939321ae436c607937718fe4bc48b1953117b22fc4605935918f64d5c8d19065268e4dec82d8c75271a4e1c8318d3726c203bc67292431e5a1aac5b38d332f9e5c54a7a8d4f0ad651549c18ec325ee358c9c492f5271659248308d4b1ac24e04b1792af2aed46564d289a70dfa5b0cc0f89bd095203bc18694050196075c37486ab23fe559498f9265028a403c8ea925523294cae91896bb291a32bc6428c1b1352544c840980f17d22cec4d089a71e5e43348c5939321ae436c607937718fe4bc48b1981f137a0c3425496df2a622f645f88c0b26b231ec9ab91a320ca269480c94f318da31d49c6938720c634dc72380ef0dfa4d4cb6193311ad626cc8398df321163a048cf981519ca50149218f2d0d561a1c3478b671a665f3cbaf94f51a9e4234a2a92f727124e2c8308d4b1aca4bd4b8a856b1d8658fc835934921ee3a0c9b792af9cda107c21288f92d2e0512b8ad20927e251b4b8a5019b03e26f407789a5134248c44d396bb0dfa4d4cb619331136612a4a4689a9061a422c88e844320324abc06581d7298e47fcaa281e1277248240c181852456509499585672b42420c4cf83691fe6185c303874123aa533493352af9342603c91889a72d7652344d489a50dfa4d4cb6190190d1e1a1cc0f89bd0886447407793311ad626cc6578c851836544c8408be916763cbc866918b2726435c86d8c0f26ee31fc9789163061a12a4b6f953117b22fc4605935918f64d5c8d19065268e4dec82d8df321163a0467292432cf61aac5b38d3718da53d49b08c7528aa4e3497b938727123cb49c58d332c9241846a78d4b270635946b092f527025f3cb1795771cda23e4957969711522284a3c93271efe267ab17cc85134e5d7c9b68de31bca37ec413935b1d8658babe7c9a7134215c49048f6f27e14066c0f89bd01de4cc44d984a9061a2694be480cb298e47fc0f08183030a568402b9265263e267c80c88a1264d4d4e91896bb291a32bc60d89a92a26603c5f489a12316607c4de830d09525b7ca988df3134a3a04a77924b2b420f2463689b31ad64d4c3918c8521022cec4d089a71e5e43349c990d721b6303c9bb8c7f25e2458c5ec8bf118164d6463d9357234641949a3937b20b631d42ec8b6729ea515497b9459270e418c69b936127124dfc6998d4f270645148ff86fd2f9e49948079019114247549938faf1f5a4e4448d8961236639b46f2942b2aed4d4ec0f89bd09520c34a77924b079226ccad08723228a47fc4d386fd2f9e499480789651f5a) (ReplayFast.packedGroup 6 0x4d94b3d8d311a9e4e0c36f89a9195e5f8493893872ffa520c7968d3f067e34b46a48de328615ec6c0f89bd2d6612b46728c87301e2fa44d394bb21fe306c95b923d134217645b3975317b22fc4608937718fe4bc46368c7926ae4d8cbbc934726ce46e418694ef22d20f141e489b30baa17948a289b5237639ac740849f2aee26fcba689bb246237cc4d2908b16765ec44d48caf2a26468c605967b26b234dc63a93612ffa26c469f91171e1e05cc4cf8f9d23364a7ca43904d23aa1c8caf7519b933e014484189a92a26269c636924d183652ec6438be9134a26848458b3b1d8e51b48db92b30e82466c0d8820f16465fe28cdc9a9281e026c93880ad233656c2bfec3c91ad626ccad089b513762684a74921311d21a1cbfe57b18dbe2692b59d1bb1cd626ecc078be9134e52ec87f8c1b256e4d1cc0f89bd247a321c918830d1be626944d0908b16763a048b6917d2d2253bcad083c5078226d44d98d6b249a2654b5986df0dd226a46578b672a26110c224937b2ea6303cabb8bd926ee2fc463f8c0b25e24d648b18c7b20b64d5c8d190652f620674b6189fb033241fc9098ce5136234fcb3d90bd1a6e35348c88c6d1fae5b3cad891c3275a05047ce980b9f8a602ca435191934a607c4de830d22da45f4b4889b31ad656841e283c12d661b7c6578c87301e2fa44d394bb21fe306c95b89a92a26303c9bb8c7f25e2458c91e86e916ce5d4c5ec8bf118164d6463d9357234641949a3937b20b646ec4dd89b5132a5ec40ce92131a7e42f40cc8ce52cf634dc6a6938313622684a7796c30e061c04885907f02f205b40ca89fb03363a0473584431d724e3cabb8449231641cc92692311be6422c59d812f026231b463a938d270e3cb46998d491aca4bd4b6795b1275a0ba47ce91911ee23abc81d94a11d7e3da4aec8ec3290a40f427397969d5f26d44ca910b1352391c6f9904d03465034aa091d12eba57e475797f6a3230ba47858f07137a0c34a358255232256aab67c9bb134a413c47494ae9faf2cec4d08fd71f9e5b3cae757b1934a607c4de830d22da45f4b4889b31ad60f141e096b30dbe32bc643980f17d2269ca5d90ff18364adc4d49513181e4ddc63f92f122c648f43748b672ea62f645f88c0b26b231ec9ab91a320ca4d1c9bd905b237639ac74084432aee26d44d094ef137648c46f9908b2f625db407595d318da267c63a9475271a542c1d294a1270e4914c0c8d3520c61eec9b091c32d4a3392bb6c99507820f14b65919d242626c2bd8c9a5303e26f4186916d22fa5a444d98d6b07825acc36f8caf190e603c5f489a7297643fc60d92b71352544c607937718fe4bc48b1923d0dd22d9cba98bd917e2302c9ac8c7b26ae468c832934726f6416c8dd8e6b1d02110cabb918b136a41cc4d094ef137637cc84581d118da339463a967b271a34dc9c393611e5a34cc6a793832f6203acae98127133e415cc0c8f9d28ea34fca508d491a5a35946a292f51ac23afc87795d920ba40f4bb6938aaf632694c0f89bd061a45b48be9691136635acad083c507825acc36f8caf190e603c5f489a7297643fc60d92b71352544c607937718fe4bc48b1923d0dd22d9cba98bd917e2302c9ac8c7b26ae468c832934726f6416c0e88ce52cf634dc9b08c6d18ea4e349c38f2d1a66353c9c18e81237639ac2218eb9271e55dc8c589bb136a26549268e47134253bc88e92311be6422c59d92152cd21c64343868f23a64a7cbd889b11a7e523c1d294871a92267c7b891192d2a41340d1940d1aca3e74841939525ea475480595d9280e497c8e88d5f0ef6378c9c08821104e4db44e18dfb096a4d6c9a293d32a521d046ad905f23665922bd8c9b513762684a7487d12fbe4b9447497b11d6225846f29610a3a7321c4d3981923863b1ab34c9a51342422cc0789b52376269c4dd8995242a32bc6438be9297643fc60d92b71352544c607937718fe4bc48b18c0b26b231ec9ab91a320ca4d1c9bd905b03a23394b3d8d3726c2607c4de83c1078a5684918830d1be641fc90989b123863b1c917929f074a515c98f966924e257d28e1c9a128da3dfc9229209277a1f147ca9485207252d496d54fba3aa53ec81e57b7a6da37ec871935b1bc63794a94882110465eda8ced24d233a2682b59d81f137a26944df84430dbe26a28ced6cb233a5acc4d8581993421f44aed9818a377607c4de89a72462603c18689a51342422c25481d52376470c8b083e9083e0f9c211841327e61b7c37489a92dbe4b1492691d32e8a51b4799924524121f149634f33937a4514a77836924963cccb6051c3a38646ec4c1980f134e0754c0f89bd095248c418689a51342422c8b6917d2d2253bcad083c5078226d44d9924d0dbe26a4bdc89b105de0eb4bc5843d2e8a0674b6189fb02da1004a36803d248a41fc381923320764ef44cf8f71125606eca0684b524425ebc90757b9b03e26f44d087d13002484abc5c1d505de0eb4b65843d0802574a8ddd1c3303e26f425489a7246226944d0908b237645841f483e727e61b7c4d492c52f1626d44c397b92b0e339406581992c0d5ee64d289a12116269cc0f89bd09520c344d496df136a49340ea924b2f7254448a791bf20fe26c4bef98010f864b1aac3c9a51342607c4de9231211646ec36f8caf190e603c5f489a7297643fc60d92b718da)) (q (ReplayFast.packedGroup 6 0x12b467289a51342127ca0d8caf190e603c5f489a7297643fc60d92b71352544c607937718fe4bc48b197791a6a3534636934726f646e485e91bb1cd63a04abb89bb246237cc8458b3b235e413c47493f30dd24b14b2d8b6727ba06c404a8b232a5e4a428d7cd3f303e26f42568ce5134a268424f89bf283632bc643980f17d2269ca5d90ff18364adc4d49513181e4ddc63f92f122c65de469a8d4d18f24d5c8d1967b1a6235246b292f5268e4dec8dc90bd231646ec7358e812aee48f46f98b3b235e5edc78593811abe52d482f935ea42b5ec4c0f89bd2d6626d424f89bf237626ec4d389a51342485447487c51e2a452a90ac9a51342603c4d3981f137a46ec4dd97b12d6612b424f89bf2e9a506c4d48df31cd63a04abb96cb136246dc1e297fb18da422c4da976d249a0f244d9845f2b4234fc6728c87242a4a7c1d294872f5e5a54a91805100aa5d3c10792430d0e444290ac9a51342603c4d3981f137a46ec4dd97b12d6612b424f89bf2e9a506c4d48df31cd63a04abb96cb236e0f146728caf190e306c5f494bb21fe544c607937718da31e49ab91a32cf6422c4da976d242a0f246b589b3256e31fc97891632ef24d1c9bd91b91a7e42f48c592311676474c5f88f7b24862d9abfdc9a51342422c02b8f7f2ff606128dbd81f137a0c348b489a5134237ccc0791bb2d665d34256849f137e39ac74095772f625b2c69f89b1283626a4a89918b195e26d467289bb1836269ca5d8c8724622fa48458b3b18da46dc07680eb2ba6267ca50915d2a1649341d294f9248a5a8ca1287bb0f8a46bcab58f951ad60aa47df824b21f607a40f08f5d21493e5687f8c0f26ee31e49ab91a32cf634c46a493bd2f6e3e549c094b720714576c0f89bd134a26846f9980f23765d34256849f137e39ac74095772d9626c4ae994a101d603b46368d3f283626a4a898caf19ca306c4d394bb190e2fa459d89fd024a049c8ae91af296626cc6b59192a96726c417482a90496476a8c9c9a51a7e607c4de84ad19ca127c4df941b195e321cc078be9134e52ec87f8c1b256e26a4a898c0f26ee31fc97891632ef231e49ab91a32cf634dc6a68d311a92359422489b5237639ac740957725ea464c343868f2965457669f981f137a12b467289a51342127cba6941b195e321cc078be9134e52ec87f8c1b256e26a4a898c0f26ee31fc97891632ef231b463c9357234659ec69b8d4d08924d1c9bd91b9217a26c48dd8e6b1d0255dc4dd92311be6422c59d904f11d21f14ada8ef727e6457437492c522462d9ca059291041e08440f08de303020cfc19d805100aa5472a59cce5195e321cc078be9134e52ec87f92b7181e4ddc63f92f122c65de463c9357234659ec69b8d4d1a6235246b292f5268e4dec8dc90bd1352462c91e8df3167626844d291af1e165edc9c08d5f1aae35548a4875b29664d7e9c9924321ae2d9c5ec935f2ef95ede87f92b7181e4ddc63f92f122c65de463c9357234659ec69b8d4d1a6235246b292f5268e4dec8dc90bd27062cecbdb89a0a32734fcc0f89bd095a33944d289a1093e26fcba6941b195e321c60d980f17d2269ca5d90ff1352544c607937718f24d5c8d1967b1a62352495b8c7f25e2458cbbc8d371a9a4d1c9bd91b9217a26c48c589b5237639ac74095771be62cec83f94050dd22d9c7bd96cf17e256c46058f0b26b25df28dbd513231626ec60d8c87134e26944d0908b242a4cc40be8183136635ac02b8153133e521c763946d248a5a8c9de91b70f8a3e548c99039296a591ab65c9a5283626a4a89918b195e26d467289bb1836269ca5d8c871342422ca7487d110de606447495db219249149fa9331133e26cc02b817d030a56841e2815322324b949178f5318da25849218d3d1a4637945b38f68af63607c4de96b3136a46ec7358e81093e55dc4df84ad19ca5d344dd980f17d2269ca5d90ff18364adc9a3923d190e0c346f989a513422cec8a285d929de2d9c8b4975307922f646b58bf118224ddc63f92f126ce46e4bd8819d033606540b681792426300492093bb136234fc6058ecb26b231ec9ab93632ef242f436f89a9195e024c04c8f0f2512468c69a967b1a9a34c46a48d6525ea31b4bbecd65270626a48c58caf1676268463a8fd7271a4e1c7968d2d1a8a59046b090ef1bc63794a97905d1042413cbbe938aaf63607c4de96b3095a3394c078be9134e52ec87f8c1b256e48f44d085d916ce5d4c5ec8bf118224ddc63f9347190e4bc49b391b9061a53bc8b483c9136617542f29145136a46ec7358e81093e55dc4df974d137637cc4d2908b2f625b2c0b8817b01d6574c6368c0124824eec4cf8c7918163b2ca3a935726b25284a8583a526c631d401c80432ef24e3469a936526c259ec69886df1a9e26a465793830126026493893872ffa3cb469f8d2d1a9235146b296411bc65fdca97833f041e3c6c7ac90faad97269cc0f89bd078a26d4ba689bb2d9626c43919212af63607c4de96b3095a3394c078be9134e52ec87f8c1b256e48f44d085d916ce5d4c5ec8bf118224ddc63f9347190e4bc49b391b9061a53bc8b483c9136617542f29145136a46ec7358e81093e55dc4df974d137637cc4d2908b18da31e49ab93632ef25ec40b8817b01d6574c0928127180249049dd899f18163b2ca3a9359294231d469a938d26c2) (q (ReplayFast.packedGroup 6 0xcf41a094daad473b6c4d2981f137a5acc91889a12116458436f8caf190e603c5f489a7297643fc60d92b718da31f497891631352544c607937718f24d5c8d19065268e4dec82d923d0dd22d9cba98bd917e2302c9ac8c75271a4e1c8318d3726c24fcc96291bb1376463c7358df31d024cc44d98d6b2d460f1423289b5249a53a4b6d976d136234fc0e897fb19ca4ec475a95772cd2470c8e986870d1e48bc92983a52a46054ca0687c52d2a083c9ee8ebb00aa5afa75ac9b1078a26944d492c5061a084c81490a902e63ad49cc53b1934a26a496289bd061a26fc9d8821321523ad2b51c9bd266226cc4dd830d134a268484595e9136a41ec0be8183137e53a4b6d805702a60574a5889b1133e521c7ce8ec728da4914b5193bd0f8a3e5c7dd9039253253ea76dc9a5303e26f4b5992311342422c8b086df195e321cc078be9134e52ec87f8c1b256e31b463e92f122c626a4a898c0f26ee31e49ab91a320ca4d1c9bd905b247a1ba45b3975317b22fc4605935918ea4e349c390631a6e4d849f992c5061a46ec4dd918f1cd637cc59d8e81228a53bc3948ce5136a3cb4a748d33136234fc6a793831db6066c4fd81952762407424f846f2aee3fac7878f4d287e49040bf97e127760fb476581df2e66527a7a6ccaf21fe4adc63e92f122c626a4a898c0f26ee31e49ab91a320ca31d49c6938720c634dc7968d331a9e35246b2934726f6416c9b0805f02d635ac9ee92f501260254793d2892ef940764d089a5303e26f418689bb22c21b7c4d4918f29de26d4a7489b10e464514374901d24963d144d995a102f24934793943e9db72694c0f89bd2d6648c44d0908b22c21b7c6578c87301e2fa44d394bb21fe306c95b8c6d18fa4bc48b189a92a26303c9bb8c7926ae468c832923d0dd22d9cba98bd917e2302c9ac8c75271a4e1c8318d370e5233947968d331a9e46ec18689bb231e53bc4da94e91a7e35246b289b11c8e45149a3937b20b64d849f992c51cd637cc59d8e811db6127c23789bf1d7255dca58938f1e1e3bf47a695d3287e528402f816f1ad64f7497a80952ef93bf64cf89a526623fac0be8183136635ac02a814d02a63e74a438ec728da00e49de97f71f76474276dc9a1134a607c4de830d137648c484591610dbe26a48c794ef136a53a44d88723228a4fcc96286e9301e492c7a294e12b425b0476d94cb013249c4bda8363253e3bf415797b102f603aca1f57b1937a0c347a2924d249626d44d493b127324a544588173041e4e5ab59d81f137a0c344d296b3095a5ec41e09169088e5ababd8d81f137a5acc4da91bb1cd63a0424f9577137e12b4672974d1376603c5f489a7297643fc60d92b7268e48f464392311be626944d0908b16765ec4a0d89a9195e462ca89937b181e46e49bb8c7f25e2458cbbc91b7033a5b0c0cd89fb032a41fc3748b672ea62f645f88c0b26b231ec9ab91a32cf634dc9b092152f6e34fc6a6976f07920f1422f816d136635aca91940f290e40ec0498099013649c463694a120665b3c7eb8f692386378c19f9400aedf607c4de96b3095a33944d2849f137e5d34bd8941b190e603c5f489a7297646dc37491bb033a5b0c6f98e6b1d0255dc4da89fb242a0c348b4981f137a12b44d289a1093e26fcba6941b1352112484591bb033a603cb6197b71a7e1ba45b389a720fe06544fd819b2a2626d47358e812aee33944dd8c1b2976321c9188be9061a37cc59d8c6d2d9e5dbc9438f0b2ad656c47ca83ab21893e566578c8717d2269ca5d90ff18364adc4d49513181e4ddc63f92f122c65de491e975317b22fc4605935918f64d5c8d1967b1a6e34fc6a68c6d18ea4e349c38f2d1a6635246b28feb268e4dec8dc93611f2a35ac02f957322ca357ca5090f32ef93e564d3924d195e321c5f494bb21fe4adc4d49513181e4ddc63f92f122c65de491e975317b22fc4605935918f64d5c8d1967b1a6e34fc6a68c6d18ea4e349c38f2d1a6635246b2934726f646e49b08fd7134a268484592f523865df4ba292891f2a521aad8cdf3301e2fa44d38c872976306cc0f89bd095a339424f89bf237639ac7409577134a2684ba6941b1352544c3748b6721160674b6197b71a7e2cec4da96cf250e55ac4fd8feb20fe06540cd812f02624314ad85287995e43fc95b8c0f26ee31fc97891632ef248f4ba98bd917e2302c9ac8c7b26ae468cb3d8d371a9a4d1c9bd91b926c22cec94389a0ab6334fcc0f89bd095a269424f89bf283626a48dd8e6b1d0255dc672980f134e52ec6438be92b6252cc6b591af26bf5284944903b1f2b024ca2b576f9a7e32bc87f8c1b256e26a4a898c0f26ee31fc97891632ef24d1c9bd91b9247a2d9cba98bd917e2302c9ac8c7b26ae468cb3d8d3726c22cec4d080571e1e05fc1a281ed03d2378cbb79372af6f26d44dd89a10fa221bc9dc93f50e9e258c89f521596ce26a4a8989bb137a306c18689a1134a26c469e94e90fa221bc90988e921924fd48b48c6d133e259c02b8de502fe5dbc0f695aaa36f607c4de96b3095a26944d0849f137e5d34bd8941b1352544c8c58caf237639ac740957719ca26ec60d980f134e52ec643923117d237cc84596cb136234fc8db83c9078a117c4d98d6b249a48540b880eb2ba631b44cf94a1074a5edca8594f9248a5a8c3dd87c51f295ede69f981f137a) (ReplayFast.packedGroup 6 0x544c840980f17d22cec4d091bb1e5e43343748b672ea6436c607937718fe462c9c990d317e2302c9ac8c7b26d2458cc0f89bd18da31d49b590df26ca41941f39161246237cc74089bf25824afc8cf938f190a5d7c8468e3d2ec654ac4628153228648ac4cf55a9934a1b7c65786e7183626a4a899081301e2fa459d89a123763cbc86686e916ce5d4c86d8c0f26ee31fc8c5939321a62fc4605935918f64da48b1981f137a4aac6368c7526d6422c918830d2dbe26ec1f3953121be4d948329347234a416c9c390631a6e4d846728f2d1a66353c9c194f528aa4bdc8b093f30d3e0fa4a328e6d1be63a0488e949908ca110cbe496c3137e538c1d189b52aee47c4343868f2b5252846968d4b1aca5e0c69f8d451ac243cc877905d27164e2464281d52f86453abc1c99f137e2684bef90c909d615ac2b886bf0e964a5c959978325f956a64cf89a11e5e2cec4d88d3d2fbe43242b587c3290a56a2a71d5d322354aaea3289bb134a1b7c4d486e91342422c91891bb303e26f4186916d22fa5a44adb89b5088656844d989bf130e5b0c95580cb0e4a4c3c0eb824923fe26c40f29565276e4eeca7197f52106472a955c9a50dbe1b9c4d489a12376607c4de830d2dbe45f41e2953128ca26d48b68443137e261c7368e812aee5a446b589b313763394be492ab18da269436f8caf0dce306c4d495132102603c5f48b3b134246ec79790cd0dd22d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b4916329ea515497b8c7726d6468c8329347234a416cb3d8d3726c232149c693871e5a34cc6a793830d1e1a1cc0f89bd088626fc224908b24620c346f9975f2712378c6f2938b064a59248308d4b1aca358497a93812c5e3dc402b922b28d6511aa32ce6d137626944d0908b246246ec36f89a9303e26f418686e72dbe32bc60d95132102603c5f48b3b1e5e43343748b672ea6436c607937718fe462c9c990d317e2302c9ac8c7b26d2458c6f98e81228a1794a7787270e521c8c8b6924b1e8a33948b083e92b420f24a9889b52ef24fcc63689b31ad647fc35092652aca5b0404a809b24a254bca3297bf137e55dc0ea88af2f0946ee4d286e7301e2fa44d394bb21fe48f46439231303e26f41868df3134a26848458b3b1d02306c95b9347237626ec73596b322c231b49f986df0dd231f44d48caf16ce4bc4a89918f258a4decba99163181e2f6482d937717e231e4605935726b2468c63a9065271a4e1c8318d3726c23b6c79d96df0782111c0ad84ad093e4f74b2d8ce5137e55dc4da8093012a0264923820f29d226c469f8f272d86066c4fd914502fe3c3c7a64f27995e321c4d394bb21fe306c95b8c7d25e2458c4d49513181e4ddc63c93572346419491e975317b22fc4605935918ea4e349c390631a6e3cb46998d4f1a9235949a3937b20b64d84c029259030235ac02a92f51e4d3b6e4d2981f137a5acc91889a12116458436f8caf190e603c5f489a7297643fc60d92b718da31f497891631352544c607937718f24d5c8d19065268e4dec82d923d0dd22d9cba98bd917e2302c9ac8c75271a4e1c8318d3726c24fcc96291bb1376463c7358df316763a0476d96a3033a5b0c0cd89fb032a066483f89b519ca5d74a748f2d136234fc6998d4d27064dccaf48f0b137e55dc22e91f32a46024c04d9271290e4a24a578d2d1e325fb29b9c46502da596a785ccaf21fe306c95b89bd18da31f497891631352544c607937718f24d5c8d19065247a2d9cba98bd917e2302c9ac8c75271a4e1c8318d371a9a3cb46998d491aca5d744da934726f6416c9b091611cd60c3459d89a11d02492caf48449137e55dca578f0b1e3a4dcc0f6809302fe4a2402b805f2efa35ac97a56a39db62694c0f89bd2d6648c44d0908b22c21b7c6578c87301e2fa44d394bb21fe306c95b8c6d18fa4bc48b189a92a26303c9bb8c7926ae468c832934726f6416c91e86e916ce5d4c5ec8bf118164d6463a938d270e418c69b936127e64b1418691bb1376463c7358df31d025a8c256849f08de117467289bf1d7255dc4da8e471e5a52c49c796cb1a6626c469f8d4f1a924e0c6b28efd01d6574ca508d2d1a8a59046b08de321e60d14bbe961d012a5e6c8f44efd82fa015c77e56a3934a268484592312d664584c0f89bd27e61b7c4d492c5237626ec8c795130dd22d9c6368e6b1836603c4d394bb190e2fa474096a301d6574cb528ce52b560f242328171136a391c4d98d6b20524f74a8c89bf013656d2ad5c9a5303e26f4b5989a122c21b7c6578c87301e2fa44d394bb21fe306c95b8c6d18fa4bc48b189a92a26303c9bb8c7926ae468c832923d0dd22d9cba98bd917e2302c9ac8c75271a4e1c8318d372d4a33947968d331a9e5a8cae980eb268e4dec82d9361061a46ec4dd918f1cd637cc59d8e81249657a44da8449137e53a4abb95ab00be26cc6b595b5995e43fc95b8c7d25e2458c607937718f24d5c8d19065247a5d4c5ec8bf118164d6463a938d270e418c69b89a129d234fc6a689b1294234c46a48d6525ea4d1c9bd905b26c24e0c83989a9231639ac4dd8df316763cb4bbe8d2d1d7e412c7858d4528d256d46b090ef2aaa53c2ad5c9b1074a34fc4d4951316ce306c4d394bb190e06040ac814d03da56ac9dd8f1d018a032c06495b5206633949488de32fee)))) (q (q (ReplayFast.packedGroup 6 0x4dac8d1906519ca59ec69b908b24620c34b6f96a51e8a54c486f93871e5a34cc6a7924b079235ac4d98e47136a4d1c8d2905b26c245849f9869f0d3a4aac8c78df31d0226fc960919f257e39aca34938f1ac6584484692f52ec654acb8d8f9d2e2e525295fc9bf233e4b0495591bb134a268484592312b6e4584c0f89bd27e61a7435086df195e1b9c60d89a92a264204c078be916763cbc86686e916ce5d4c86d8c0f26ee31fc8c5939321a62fc4605935918f64da48b18c6d18ea4dac8d1906519ca59ec9a391a520b634dc9b096a5061a5b7c7a2953121be4e1c79697b520ce34cc6a794f528aa4bdc92583c91ad626cc72389b50d3e463c6f98e81084a0fa495f97b923ea32144d88d3f2d8650149c494bf1a921a1c347938b133e3dc46b28f9d25ea4a14b9c934920d658fca5a8ec3207215ac3e293aeaf6b2694c0f89bd061a492c1e48d6b1366391c4da95a10dbe26a48c786e91be63a048a287232d82484c04a89b1299649c4afa97b52d3e5e7442e89bf25824a1481e97e7233e57641f496112d415a968dd89a51342422c91895b722c2607c4de93f30d3a1b7c4d492ab231e526423284432f925a044da89bf23e2231445f88a123aa23e44cf94eb22864f544d894e593665e3e128978eab6f2694c0f89bd061a1b7c4d492ab231e1ba44d0908b246246ec8b6917d2d2256dc4da911d29de110c22489b32d865a0483389bf11f24554a7280cb0e4a5a9490989b129c20c9441095fd2256267c4748f9d26164752a72c9a50dbe32bc3738c1b1352544c840980f17d22cec4d091bb1e5e43343748b672ea6436c607937718fe462c9c990d317e2302c9ac8c7b26d2458cc0f89bd061a5b7c8be83c52a6253d4a2a92f718ee4dac8d1906522da110cadb911d2556463c4df88f922aa26d48399681114222bcb488d6b136656847239347234a416c6f98e8119ca5f24b3d868f1196231469b936129ca39ac84a947122764e7ca8c8fdf136234fca9d8d4d18da41349c190df20764e1ca508f2d1a6234b46a48d451aca4bd4b208ebf1bc652148a48eb1104e3be2a72d81f137a46ec4d286df13520c34955918f1342422c8b695b72d0226d446288cb0d1e110c88e89bf11f2455445088af301e53bcb619691136645f41e295a12dbe53944d882ef075a5e2cacc8937225a3fe47f8882124d65b1c1b6899f018a032415380eb1efe4864915559991f2268435788e711d2249ca6895992eea49144cf80eb028553968dd88f9301e26944d0918f2d8656844da923121165ee43e894e5085e0754aed9245126e54ec0a186af24a94aae4d289a1211648c48dd86df1352607c4de830d0dce5b7c37489bb255645841f493f30d425194065872b0e4a075c0cc824903fa07fc9db924b2d8256841e489b524a226cc8ff95652f7d4ede4dd83e907ce0c344d2908b08ca11240f081e529c647a492c8fbf276e0e8c841805100aa26ccbdf91cb206e26c47648ecd05de453c8198edd1ebe00e4a095465934a1b7c65786e7183626a4a899081301e2fa459d89a123763cbc86686e916ce5d4c86d8c0f26ee31fc8c5939321a62fc4605935918f64da48b1981f137a4aac6368c7526d6422c918830d2dbe26ec1f3953121be4d948329347234a416c9c390631a6e4d84a7a945525ee45849f9869f0d420fa47368df31d0233947968d331a9e5194ad4924b2b420f244da8e47136635ac4c389bf25824afc8cf938f190a4e249c590612b4a352c8468d651c7a5d8ca9592f51182054cb8d93a127ba52d4aac55a9a8ca269436f89a9303e26f422189bf130e26d2a32c9a50dbe32bcc078be90dce306c4d0908b246246ec4d4981f137a0c34b6f89bb25560f9ca9886e916ce462ca898b3b1e5e4334ba9939321a62fc4605935918da31d486f938719ca3cb484090db181e4ddc63f8c7b26d2458c9b5936520ca45849f986a107d251947368df31d0256a492583c9136a391c4d98d6b23ea5b0ca0286870d1e5e0c96c95772ad226c41d6981d190a5d7c6f18de52a5e0cbc194809527ba5b040b88159029a032494a581d93760eb44d481d5303a453aab4c9a50dce607c4de89b50d1e1a1cc0789a12d860f246b589b32b421b7c6578c1b1352544c8408be9167646ec79790cd0dd22d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b4916318da31d49b583e72a62437c9b29065268e469482d938720c634dc9b0908b246245849f986a10d3a0fa41868df32fbe55a4360856b0ae21afcb0898111bc63794a9787c3065e209419480952bb6600492289c32d8210740a1904101924b7296cc9bd136a41cc186924b079235ac4d98e472b4232bc4d4951321022cec4d08f2f219a2d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b4916318ea4dac86f936520ca4e1c8318d371e5a34cc6a79347234a416c9b094f528aa4bdc4d286a10d3a39b44dd8df321163a048cf92d905de0eb4c1690d9018a032464293892ebe4e2c846964920c24e3c6a590f71aca358474192f527024dbc871906b1bf658fcafb8df725e654a4ab48d3f28ce5174928932f20ba4f7410b978182b24a22ab4d5d9136a2684bef95691d62219c9d052d99a6e34cc6a789a1136234f4bef8d490d8215ac2b88d65190a3b0c96c92f5271242349c59780af071a3c34389a50dbe32bc3738c1b1352) (q (ReplayFast.packedGroup 6 0xf14a9894f528aa4bdc63b936b234659ec69b936125160eb45019800a51726fc4d289a121164a2c642938d270e3cb46998d4f2706408ca3087bf0f6a4f3489197512255408e6b589b32a6e26944d0908b2ed24ee49d78f6d1d86358c97a8c6d27124e2cb24906120464df2b54c9a505de0b941ac89b12fc65aa2945d24d25155596c0f95a2a1a3603c4d0981f137a41fc4da92d5933a1a2cbe4507f936a269c4dd89a1301e179c4d2908b303e26f44ce86df1352111c83f95a108ca0f241e289b30f024b540ea924d21a24a2c1d6980193621f24c00528b9376075494592d0a1a326ec0ea90d12aca4a2ea30928aa5ab26744dd89a10bce1a2cb55929f301a4b4283fd81f137a269436f89a9088e2684c079767134e26ec2f3908b25560f9c83f819d0d16075492694e30746100409f9233a1ce491283fc9bb303e26f44d389a50dbe26a42238443137e4aac1f38449301e26744d085e72116501483f923325aa0754926840f2e76558a919d81f137a26944d089a7301e179c4d4899d20fe26ec2238443137e4aac1f483e70892422cae289b103aa48cc1d6902d1da606ec9289592a557607cad151bbb03e568ac07c9a51342422c59d981f137a0c34c078be9246246ec79790cd0dce1b7c3748c1b135232bc5b3918b2a265d4c9c9908121b6434c9a38c0f17e24ddc6058c7f26b2469463d936922c6416c955974d095212b424f89bb1cd633944df89b52ef21bf447c9471273e34fc85e94ef22760f141e0953129ea515497b8c7726d6468cb3d951928664b5c3e2910b2137426c4df510b934a422c9f95519937a0f246b589b307820f144d889bf11f21bf47408e47136a546467286df195e37cc35788e92d2e31b4a2c93871e5a442c39197ef1fb246d2bf7c9a120ce06744d49277225648248e883a52ba64464bf7919ca3a351b4b76974502e25fba885c9bd079235ac69f8d371a9a34cc6a48d6525ea26fc37e83c5078223e44d0969711d24e0c4d989b520e63a04a0285e50baa442c826903b1d7e52d493b86d50c5a18ac761510bab4226fc88589bd079235ac69f8d371a9a34cc6a48d6525ea23a49c189b307820f144da907311f23a0475c938f1c8e26a46f989a123aa40f48e895ef1f8a44bcaec9811124a49dc75f92b52ba64464a3697ef028144ee4dd89bf11f24e7c8b5943325ae4fcc3e2909b8d3a1a7c8ea909aa9df269436f8caf0dce306c4d495132102603c5f48b3b134246ec79790cd0dd22d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b49163303e26f495584ad19ca5de49a391a520b612a44da849f137e51c469f90bd13625d344dd88f9273e1bf47408e471cd654646f9911d29de117c22397c92d0247c489d88a123aa267c474960f209a5554636948726a24d5463a90d528b24e149bf938b26d632149b290631a66592469b8d4f1a9235849c195a51aca43cc877948520ba5ef4a5095d32dd94aae4d286df13521ba44d0908b246246ecc0f89bd061a4aac8c795b722c24fcc34e86a120ca032c392929324965b04ad083c9136a02544d99213136249c4a6595f52d3e5e744df97bb2cde5af478e817324154a4e832871f0e4a032c8dd89a51342422c91895b722c2607c4de93f30d3a0c3436f89a92556463c2219681136a26fc45091d511f253ac9cf886513624a4c80d89b2a0cb269436f8caf0dce306c4d495132102603c5f48b3b134246ec79790cd0dd22d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b49163303e26f4adb8c6d18ea4dac8d19065211648c48b093f30d3e1a8434e830d2556463cb6f9347234a416c7408ce52cf634dc9b096a524963d14ad083c92a6226d44d98d6b21be4e1c7968d331a9e4e0cbda9067257e1bf447c90732d865014a3f8e6b28e25b7496b94692a724e7c46288d10f8a358c81e903925ea1d744a08ebf24ea574c7f892732d2951fe4d289a1211648c48dd92ab2b6e4584c0f89bd27e61a7435086df195e1b9c60d89a92a264204c078be916763cbc86686e916ce5d4c86d8c0f26ee31fc8c5939321a62fc4605935918f64da48b18c6d18ea4dac8d1906519ca59ec9a391a520b634dc9b096a5061a5b7c7a2953121be4e1c79697b5231e4afc37e94052d8623e4833924b079226cc4da869f084a107c21197b9136252fc4cf8f9d23aa51fc89790390f8a4ee4922954529f2574c0b8810102123d849ee940101260264ac4547f934a1b9cc0f89bd061a2684845923123765a9492583c91ad61b7c6578c1b1352544c840980f17d22cec79790cd0dd22d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b491632b6e31b463a936b23464194672967b1a6e5b7c7a2953121be4e1c7968d331a9e26d4955916127e61a743509347234a416c9b097b5231e1094bdc8d3f1a92359497a89b3257e1bf4b6189b1297e267c7ce841f280a41cc47c94f528aa4bdc7238df31d02467ca3f8c8527125ce49c596491ac24e04a55963f1ab641aca94934925e643dc6fb8e83258641a49778df521da516c82e94f129424304ae9903b1dce51caa55d5d9296a40f489694aaa8ff51fc0b89028a57f269436f8caf0dce306c4d495132102603c5f48b3b134246ec79790cd0dd22d9cba990db181e4ddc63f918b2726434c5f88c0b26b231ec9b49163303e26f4adb8c6d18ea) (ReplayFast.packedGroup 6 0x582c9f9869f226a45540eb96feac17017c4d280ef0c16447c7f59165133e067c0cb960aa20f603c4d289a10bce1b9c883899f00ae42227d0c605261549464da8f2325561bf4c078989134a607c4de868b24a256848f783c9253e21a44d98781260e3e8434e91c528c24b4484393cca38b603c4d289a10bce422c32a93b8a4a357a4c0f91eaa55757a439289a5303e26f44d0908b255626ec1f483e72bd2269c0e9980f0bce57144d88f2313121b7c4d48447089207ec928840f074240ec0d191c4a4a326a44d389bb134a422c8169251206e515c0d2903b0802439cb5a52ab936a269c4dd980f134a268484585e72b8a26c4af481d32b7a3c8c4c4981f137a1a2c36f89a9088e1124955910d25da47ba886c9a7135207ec20081d3301e26944d0908b0bce57144d8981f137a518488682ed012a069477b941123123b8c1e2903a9e4726fcaf489bb134a607c4de86df1352080479183e72e193c8e4df89a5303e26f4c11830d22d9608e2219594a5ab26f4186916cabd326d4af489bb303e26f496a83e907ce26948b089a1301e179cc1189891e461bf4a02819d2626506c374907f19ca3a04343868f2c9656841e483c1195e306c4d4951321022cec4d08f2f219a2d9cba9918b2726434c86e8c0f26ee31fc6368c7926d2458cbbc9347234a46e45f48bf118164d6463a936b234659ec69b93612a62437c9c38f2d1a66353c9c194f528aa4bdc4d987811c8e35ac83995371cda26ec4d296a928c21f243df87b5106226c469f981d1a9232146b2938925ea4e2cb248d612702438cbe7869f21ee40e4abb94b5269a356cb9e8dfcaf9f26944d0908b27e603bcbe750f79aca4bd46b0938121c626a44d286a10d3e40e4a5a97051ab64234a94938f25e643dc6fe8e8326de41acafb8df921da516c82e94a12aba554abe7c9b1075a26cc3c089a51342422cbe797150ad649dc7ad95e524e64f5c4cf969504b600f48ba8f6128f15aa64d989a51342422c88993af248a56ecb548577133e5d9402b80eb10725d04b4a9479226a3d84ae8939b303645d2b25c9bb303e26f483f830d2e5d57a64d0980f0bce608c4c48f230dfa501434589b4a5ab41fcc0f89bd061a45b2c11c9b5137e41fc4dd89a1301e179c4d2981f137a2674b1889a930464b541f383e92bd20f04b25841107f2103c1fb95ad24a2446481d95d3248e4f74b6197a8ae3752d4b8d564bb03e26f44d289a12116603c2f3907f2ece3c8cb1889bf30464b548b089bb07ce57a4b2594610f9226c4b4e933b033a0f246b58ce5195e43446428c1b1352544c8408b3b1e5e43348c5939321ae2fa486d8c0f26ee31fc97891632ef231b463c9357234659ec69b83c12a622f645f88c0b26b231d49c693871e5a34cc6a78d3f1a92359497a83ad07d21efc8ad934726f646e49b0938313661e0472384732b423a0473692c1271e5c3441882170432490c5b394f528aa4bdc9c4938b2c9235849c08ecf27b64c6c79e80e702a65a54915908300a201544cf939d252a1d141538f0321f54c6e871952b20764234a50934d20ba4c6c6fe4ecf93520d2419092572a1e494476796c0a6770f244d987812b4226744df96ab24ca3c5c99d904d2152480480793f2ac97603c4d089a5303e26f4af483c913661e04ad089bb20fe26fc791899d30464b541f391610bce422c88993af248a56ec2bb899f2eca03ac41c832d2c964f6ca0296c324563d9ca3c55e9b03e26fc4d296312bd226a296ad81f137a0c348b65823934a603c4d0899d2c6241fc4dd85e7303e26f43459405248e608c1f3970cb04726f4186916ca1a32694b1889bf20fe26ecc0f89bd21a20fec1f498229e4726d4c078f23131226944d085e7283626a44d389bb25aa0754c0f89bd21a20fa41f3907f21160c3492596df2b424934bf291bf2f3251b4ba283a3245a574caa257e59352100c92897e49e47269c4dd89bf07f6607c4de90d107d241fcc1186df13494b5696a89b4a8b3596c9f952d5934a607c4de89a12116269c868980f0bce26ec1f4916120fe267434586df280a26a492392d528b20f24b5589b3260e4a7c30293f3258a4cbc0ea8f22a8b326f4186972ea5ab26fc1fd9822a1a341fcc0f89bd061a45b283fcce51cda26ec4d0980f0bce26948458b3b303e26f483f8f2f219a43448b086df07ce119c2328c6d135232bc8d8918b0886111c9c989bf21ae2624be49243262606745b38c1b21a6544c86e9081181e31f49bb91a518f246e49b491632ef24b545f4953129c62fc4a7a8c0b28aa4d6497b8c7528b24dac9b293872cf63cb469b8d3326c2353c9198c8527124e2c4da90611a963594b248d6121e64e0cc0f89bd088e0674a719057301e110c4df9537131244744d085e7134a422c74086870d1e47c44cf95772ade1f2441689b124ce22fc46288a1264e4fcc34e91d527aa450ca72556f874626944d0908b2ed2491493790c92d524df44d8805f2ade3efcab3814d03da51149dd5233874626840ea840124665d0aab2c0ef27e54b56c0f89bd134241fcc0792d5136943464da90d117d22cec4d0907f1e5e4334c0f89bd293244746728e6d1376603c2f389a51d025d9c4ce8c1b2c625f2492189a9195e1a1c3478b672316544c22184472ea64e4c84090db21a64d1c6078bf126ee302c63f9359234a31ec8dc936922c65de4abb95650792))) (q (ReplayFast.packedGroup 6 0xf14926964d28da049c86b8443137e47544b0904d107248bcbb294750ad2267c91581e93041435e4d286df135148f6c0f89bd079235ac4d989a51342603c79189a7078a4934ad08be9297643fc4da976718364adc9a38ce5247a321c845964d28da179c3e593af1eda266459d8e8130325d1476389b11a7e03acae9817118da267ca508c0118fa139ca828c0f25e24ddc9b38c7923724d5c86193632ef234d46a693830dbe26a4657918b0886468c4df95772cf654dc6988d491aca4bd486b93a3280a2d9c3438f7b1d622fc46af8c0b27024d648718c75269a4e346fe938725e63cb4ac59528a1af35ac87f92b718fa4bc4607937718f24d5c9b197791a6a35348d1967b1a6235246b292f5268e4d9c8dc90c3270626cc94694811d86357c9be8d451a5a3cb49c3938d18ea4d646058bf117b23dec86b8b6727261fecaf2905ea4bf608c5f489a713422694c0789b52ece607c4de92ab0bce266418697b91cd63c8c845964d28da1f2c9d78e812b4645fca10924f29d25b6c9d996d921fa497c0ce819b032a5dccb6189fb1352491c946948129163fac22194512aee54dc4b18efb2f1e47eca6b91fd2e6e4fcc1f68f4b03d240dcb569177294e49f2bc7c9a51342603c2f389992d86491cbb989a918da269c84589fd2f1e502c96293f29df7022c77b808d1e263c6477d578f934e27f469f8ce5190e52ec87f8c1b256e31f497889a51342603c2f389992ee632bc8b197791352544c607937718f24d5c8d1967b1a6e353491e86e916ce5d4c5ec8bf118164d6463a938d270e3cb46998d491aca4d1c9b391b9217a4e0c8c5981f137a5b0ca459481251a491c0ce89b121165934a3687cb275e3db4bc7899f09ce13049a2929b29ea515497b9389271659246b090f31e2e4df40f4805f2d595e3e4fd89a7099a015c9d696ad1dee07a4a05525f99ca2fa44d394bb21fe26844d2980f136a5d9c60d92b7303e26f46368c7d268e321c97893672372219469f89b113321f2ca108f2321165934a36911d0bce4ebc7b68b3b1d025d0c76389fd01de03b407595d327e655e44cf94a10dbe1ba47cb8c0f09ce430c4d48caf16ce4ddc8c5844308924b148b18f7b18f226fcabb977917e24d5ca9b8d351816468c6a693592cf64e0c63a8d31271a35249c38d651e5a34b46a28d6121e63c5c3438719118a497c4158fa9226a4df4a82978f27353c5e4d394051e2e4a34a40940b26fa52cc77b57b9934a607c4de8f23134e608ca9ac1d5134a2684c07908b25565934a3689990bce607c4de89b52a6a568cbdc83c5136249341d69744aa6b075420f83e7249a5d12791c4470dbe26a2c11c9b5134a2684c0792ab0f962664c0f89bd061a1a2c43898231e46480c8f7917eb04744744d087cb1332179ca4c9823222626fc47c96712a693c8e4d0981f137a4aacc0785e7061a26943e5908b134e3c8c8bf95a32282109420997590dbe26a422481fb1dee5ad4903930caeb3269c34589a51342603c2f3981f137a1f2c4cc908b280a5d64923948b13523bdcb5a91fb261b07a498693f29e474aac438868b301e607c4de899923dd4aae4da92ab301e3c8caf489bb13422694c0f89bd205a075c96a83e707d2494437e86df13520664b5494610f921efc3da89b1075a5a74a5f96ff2fca267c8958fd910260c3492595a1079226cc3c0976524d660547ff93faad5340b4af4980f1e4626244d085e7134a49443738199303e26f495592d50dbe26a44dd83e722c20c3492596df2b420f244d987810dd25aa2928c9bb303e26f44d0980f0bce57a4955902d25aa0f9c4d281d72116269c186924b03320f0492892330f92574cb725251b03e4aac4de902d061a492cad083c124a140b6955980f1e4626244dd89a1134a422cc0f89bd0d1640b44d3982722c23e84ade83c92eb556f64de830d2e5d609e4de830d22d940b6c07902d28c226944d08f230d161b7c4d4908b0bce57144d892ab131257a44dd981f137a074c0fd98272b7a45841f383e92fca439c8fc83a123de44649869458ab7b26ec0e989bd22da56f48d583132cad40b64d289a1301e3c8c34586df1352422c2f395c513624aac4c495e91376607c4de93b9061a45b4925916107d20f248f789b3253e193498393f31f424b144d381d3205a07ec99752ab936a26ecaf492ab03ae607c4de911d301e3c8c4d089a5220e1bf40cc91bb28c242cc3e487bf0f6a1b7c1f489b113520eb4b4e84432f865bfc895881327f546ee95595e9301e26842f389a50dce06644dd81d7303e26f4845924523761b7c1f384651352111ca7183a3027a5d14aed8f5f229e26c28ddc9a1301e179c79189892bd206644dd81d723765684c0195db261e26c2883c9bb2bd24aac0eb980f13422694c0f89bd134e441c1f395cd28c21f244d883ad2d3a10044de81992de6111ca4e56f38dbe26a2ae6d2ab1342603c2f389a521164914c0f89bd220e119c4dd83e7134e57a40eb81992b2a0eb44d895db0dbe51e4ae689a8ab2b0664ba196df2b29441e4d395e92556603c4d090b3237656847b19251937657a40eb980f1e4626244d085e7134a422c0cc92332ba6600a955c9b5134a268484592ab24a24584c0f89bd0dbe26a4221846708ca26ec1f3980f1e461b9c37e85e72b8a26c488e89892bd21a2c374910728c21efc1d689a51f424c1c4d9805f2de6) (q (ReplayFast.packedGroup 6 0x111c91396ed137e4474a4c92a2addb4aac92f981f137a5d344d289a1146226fcc0785e7283626a4223908b2f725934a9a96ed2ba651b422f91f1133e13ac1ae8357280226c4136819d244e39ac740957706c2528469f8ce5195e544cbb38c1b21024d1c6368c7d234a46e48618be9297643fc607937718f24da48b197791a6a35349c197430d0e3e243e593af1eda462ca9b84611676321c9ab91a32cf634c46a48d6527462d9c7bd8bf118164d6463a938d270e3cb46968d451ac243ccaad89b326fa1e042b68fa90ac65d9441c555b80be52ccaad5535a5565d344d289a1303e26f451889bf301e179ca0d89a92ece497cbdc94052f9254d47358ce5195e321ca898c1b21022fa44d394bb21fe303c9bb8c7f25e2458cbbc934726f646e48c594530dd22d9cba98bd917e2302c9ac8c7b26ae468cb3d8d3726c25204946974f211659343e593af1eda51b422484472a6e117c22e8b3b1d020d5c1ae834706c255dca4489b11a7e50046a693831fd627ecae980eb2a160414a50826d1eba267c6368d3109ce31d46a4938d1aca4e1c7968d2d1a8a3584879937d1e2e017ca5981a52a9d3fae6578c871352544c60d908117d2269ca5d90ff181e4ddc63f92f122c65de49a3937b2372462ca298b672ea62f645f88c0b26b231ec9ab91a32cf634dc9b08d3f1a9a4e0ca36940123b626c44d2908b1fd63b1c0cd81952bfa267c273935f2b4e43144d98d6b2c863bdc76193931ac653d497a945525ee31dc9c693871e5a34cc6a48d5f26fa3514696928920ea4f8a9afc9a71d8e06540cd89a91fd632bc6439513183642045f494bb21fe303c9bb8c7f25e2458cbbc934726f646e48c5945316ce5d4c5ec8bf118164d6463d9357234659ec69b93611a7e35349c189b1249a31b463a938d270e3cb46998d491aca4d7c6968d452a123584879937caa1350044d895092e263d74a549482a6bf4d7c4d455fd80ae0964afe96ad04da4462a44c78710de522489f5535a556607c25489bcaf734aacc0f89bd095226ea913c1d52e85497e955981f137a28c44df845f08c25d344d0980f0bce269484595c50d1626c4a02925f2c9a1f2c43884e9133e489c89f896309524fd292fd81f137a4aac25489baaa13017ca849164a5572684c07981f255626643e5925f2f725084a9a57b9936a269437389a5303e26f44d0908b301e179c955899924be54d4bdc830d24963d148f7964d28da56544d386df13521f2c88990672b4245840cc83c913661e04bb295bb1072267c02b80eb2db556560e89594af73497cc0789a125561f2c4cc981f2f725084a9a57b9af7226d2b18d1612dd15ee6c0f89bd301e4aac4cc89a513425ee44d396311352179c3e591132116419c92f93af2c9a0c34bb3953524963d148b095a1079247bc4d987812eca51b4add8839133e015c07596db2d86491c37e86c52e1a4cf2b6dd161030a04f40a19695084a3d7c7b395bf137e0cb49ed57b9a4be603c4d092ab0f962664c0f97b9284254d64de830d22d95ee64da89a51342603c84592ab2c9a5ee4a36925f0bce1f2c9d78999303e26f4186916d24963d148b095a107820f2492695352db626ccba290fd249e1e047cb96ed1d8e5014932977312c64cea7cbd161133203bc075817127e61b7c4cf8f9720525414bb289bf2eee40e2bdcc9b523df603c955899924be607c4de830d0d1621c48f7924aa4bf26d492f8f63303e26f4bdc89a51342603c2f392ab0f963c8c889908b20ce5934c11946d13321b9c0cc83c5079226cc3c09765107240fc474950527365a9c4cf89b100ae03ac12d818525c2488c7759486a44704f40a192231ece075c11496170686493ca04503fa26a40fc4df525f936a497cc0f89bd2f723c8ca4c89a51342603c84592ab2c9a608ca3687cb13320c34ad1917f28421b7c4d4819908865a044df88f92c2e24dc09f88c5118622f4432913129b1497ec1197b903a2607c4de89a51342603c84592ab2c9a51b43e58999061a568ca109594af7326944d0980f0bce4aac3e58f232226607c4de9499223a2664b1894051352110cb4089bf11f2455489a88e9126e23144da4f239e46608c4d397b903a226944d0980f21164aacb26946d24be06647b189a71e7e49344d087cb0bce5ae40a3525fa8da3d8c0e881991e9304f409f8f4924993c8ec1189a72f720744c0f89bd134a2684c07908b25565934a3687cb13320c34ad194212b295ee6bdc8e6b134a607c4de89a1301e4aac7918ce530462fa44d394bb21fe321c845964d28da1f2c4cc85e716763a044da976718364adc9a3925f2b420f141e4924d136635ac3c0923d033a05dc0b697732d865f64b3c92652f3a45cc60086e9135232bc4d88d3f181e2d9c8c5844326f631b49bb8f7b137e55dc8dc8c7d18f22fc4a9b896312d2475497893571816451c41c904d22c6468c9ac88e90fde40ecbbc967b18ea417ca5090bd1a6e4e349c98d311a9a4e1ca7a8d4927063cb4a2a8d651a5a4bdc97a8d45271235849c5938120ba438ca2e9428a47b607c4de925f078a26d4bdc8e6b134a2684c0792ab1e46269c845964d304651b43e589990bce48f494f91ef21ae4674b5cd5db2d71435e95589a5301e26843e597b91332608c735925f247a4a7c90188e72116179c9d793f51fde448c4da981f137a0f244d987812b42501c8f78f23134e) (ReplayFast.packedGroup 6 0x31d49c693652cf65e1c6998ef51aca4bd48d89367237242f49c1956d218e2d2c8d094f12c923584a2e4ef59a963524b498d2ca16f5cd4a78964928b954cea99924a9e63467cbca89bead13461c88e894f22d9426eb089576a45356844da83a3075240ec826922903325ceab01d6512bbd47ae8f5970aaca31454b2857d1937623fc3db93c6ae6b26a465795132e6943d64d982a921e9431e866975321b6303c9bb8c7926ae468cb3d8bd917e2302c9ac8c75271a4e1c7968d331a92420463e92f122c65de48d8937b237234dc9b09787270655b42d38b4d218d586e2a0961aa3af0c248eb50f593660c248f2564f9c8e42341e2952aaa6f3f44a5a97952c2143bea9e8b4aa8bb4e04a2e90ef2a5237cc9ad95372c9d52ee2b385772da5583eb0794bb134d56fe6f990eeaf0f34dcbc353b393761f2c9d94fad937e3eb4895547b937e26944dd8e6b286651c4a3d897f11f25b744d889a9195e56fc96b939f2a261f14a1290f51346567c4d98d6b2fa143d687a89ab21ea4b244d2854d137626fc4bf92d70f8a23e49cf947b135250ccb0192fb21364fbc89693f31f565a2287ac6e913495f466f989a32fa25c2e95589aaafa3268c8c58b6710e22fa4b0197d0ad17426cb4557d1990a514cba989a5211626fc47c897f1e5e31b459d92ab2726339c96497d125f63a0484d98112aee5ba48f0cc1b28ed51ee4dd89bf134a25fc47c939f25ae1a6cb1587071346422c36f93f313564f140e8912d1f5b3eb4b445053a33e2cec86697532556339c6f98cad1352122c1908e3b1c8e4234a3b93932b3a413c8375441937625fc96b848f2d8d447e186820b040a26944d480ef223e182c30483c9078a267c4d98057030a2684845962b23be4eec971807d00fe3af4afc960913625c9427a916d256a4e9485a86c70e660fcca86944120a616d405251a9934e26944d4869b095a0c348b6911d136a47ac1e283c12d224bec4dd80ef019646a4b2f947b137e121c1b786b50412082c4dd87cb2cbe269484580cb23c24284b7496d92e1626c494f82af054e4a5402890f4a8f726ec4d388f909123eb49cf947aa35326a44da916d25f626ec4d3836906c646a42438f31216e26fc77a94c112fe23e4824939f23a93ab68dc8eac9fcb3f947f693aea557607c4de92ab095a607c4de92ab2e9a2684c0785e7134a422cbe487cb275e50148f895a107820f141e489b513661e04b5b89a729124a7cb6c93f5280e239c7f787cb253e57cc3c0974d134a127c1ab834706c226fca0d896123aa26a441c904d27465d94a43903b0ad251d47a9899f27c25f8ab5bc9a10f965d342f390672226127cbb289bf10725adc4749134a91333944d2981f137a2684845980f255652240ce97c90bce1f2c9d7964d0ca651b48f883c9136626d436f8caf17d20f141e0953121fe5d9c60d92b7268e26a4a898c0f26ee31fc8d291b923161a1c6b595a1280a39ac7c497b916763d247639819249a03acae989b11a7e4744636899f2942321c63c950521864bc49ab8eb1284e458c8d197792cf634d46988d4d1a92358c6af92f5270234fc4da89b30f0235ac74089bd093e0d5c1ae83472aee476c6f1874521c64d346fe92f32a52356c6a28d2d1e5a4e1c9c68c7526b2302c5f88f7b16ce14543fd939ca3e326d4a0289a51342603c84597c92c9a5224329946d0f960674bdc981f137a4aacba685e7061a5d9c8f8916922d6267ca10920329d24ecc46688d10dbe1ba4add89a71d8e03b44d4835706ba0d84a9191db23d23c6402f90b5246a42baaddc9a51342422cadd941d2aca4cc2a02d81f137a12a495557c9b03e26f495584a913755226c0f89bd255612b4bdc981f137a4aacba689a1301e52243e597c9253e5084b55830d22d15f26be489a51342603c2f392ab2e9a501484594890f964ebc7d3964d1eda51b436f89a90dd25d3cbdc981f137a26d4a1c95a107820f141e49213136626c43c092651f96556c4b19541115a451c82686b520760d5c1ae8361280209b4bf1899f09ce4ccc907850b2751556e24f89bea87326844de974d136a0c344d2908b0f964ebca36916922d65c2ca7490fd27661b144d39523aa4626c44d489a506ae0d741b091db28023d2c78c90b507e250e4aad826d223240ecb2d940f20b24fcc049809901de4c9c763929d133d556ebf1955b215d5f264d289a1301e422ca44964d28da179c955974d0dbe5014ba797b9303e26f4215849d08525f244df9745061a1bf4813972f134e0f041e294c4a9134aacc0f89bd095226eabe4c9bd2e9a26d418688712d565cbabdcd81f137a4aac25689b5303e26f495589a51342603ca0d89a9088e117c84597672f725f244dd964d291206748f8899f09d626c41d583a529c55226be489a513424aacba697b9253e603c4dd87cb27ea5d9cc0f89bd146226fc2f3941b1352117ca02948912c626c47e294a51366017c9d589fb07560e948b257c9af722694bb3981f137a4aaca0d89a9088e117cbe4819d2e770e8c1d494e2af934aac2138415303e26f4ba689a51342603c2f3941b1352111cba797c9134e558c07c973aaf734aacc0f89bd146226fc88e974d1342603c2f389a52f721f2ca9a925f134e526447c91ed22264554462913511d224da92fc9a1134a603c84597b92c9a4aacc0f89bd2a6a06743e5925f28da5d34518941b1352))))) (q (q (q (ReplayFast.packedGroup 6 0x4f149e1925d2c565242a0dc0ef28360664998541b948e2692acfc9a501de4d2cb1289b11366567c52f941b2d6e423e309899f075a423aa0dc6b524053d467a889a0a7b3131c9ec57f3afe626d2a60d4c113754b16c0f89bcafa71b7c4d251819fa246029d6c99f136200f427c53dfb03e26f27a8cf5127bd4f6627393d8a8d351a44dd57f38c965fcac09d813134553064c094c0a3af475c4de4fa19f422692784cf0927595b76b6e89baa5cb4b944da526fa4de268296bd2d71375529ea5389a4a6174c2c4d254c78dbe2692947d28f13795cb6866972ca3033f548c055f3abe626f2b64d4252c4a26ccb6489a0ad6f06649985625861a5892a44c4ad303e26f28f2c9a9136a269452c88c3119e26c48f294892abf1b7c4d55489a01e269c4d2869b291228344dd90852abe12847d5954b137d522607786510332269494f900f027a00f44cf86072abe12bc4dd555fb03e21744de903d09425daa8f2d2ab1356032c4d389a9255626844da91e52abd41268b089ab136a607c4de88cf118657e43c097ab13760c3487c836722da412489bc487252b280496451e59356607c4de8a5913624a7cafc80ef134a1b8435a86e323ca28040eb92c9266251ec10489b304161e0418692e324ba0d9c028805507820f141939294a3cb29644d895f9134a182c438899f13765eac8f289b2af570c348ff555f935606649e25021a042557aac2d0db2b0a5eaa985d08b26154216c0f89bca24b44949e75181a3025d244d1545f8ae215aca2f508b8a9a422a76aced52c11422e84589a2b03f607c4d59085019644dca4489a9134a607c4d591252d6e531cbe956b7a26e26d44c5981f19ce522465796b7183626a4a899081268e31b463e91a523724b1479d8f37283642144d286f116ce462ca299753149e26ac2158e6b27462fa40e8953121b6269c64289a116762f6460792f129d23cbc5f8937722c626c469f9393181631e4bbc94a1217a53d49ac93571a6a5cd463a91a31a9a41749c6967b27064e1c6988f2d1a9259246b28d6121e612b42538e7f137e55dcb0b95bea74744dca0d89b5303e269452789ab10e24e8a858cf2d21614e8e21590bb03a2269a962d41b303e26ac0eb9085303e26ac06589b52836607c4d592c503a2269a962d085134a293c96293a313425adcbe9974d283653a469f89b11676607c4d582311cd6339ca448caf183626a4a899081268e31b463e91a52372415489b86f116ce462ca2997531e5e42eca9c943327264a7c43890d317d243745f881d1300a03b46078c0b190a26cc6b5933726ee4d649788c7918ea458c9ab938d2ef2468c9c390bd2cf63cb4bc38d331dea4e0c6b292f5095a129c73f89bf2aee585c47c92d72f2637cca1287c528ee5f2c81c97951bc64fcc9f68f0704a60cfc7d597e323b640f4ab681212bb24d3c5e78d5f216d4b1684289a5211626829d1d48913525adca0d9085134a607c4d591370de2293c06593a32e9a08c421584ad094e26d44df92c5242e4c44b83931d300a26ca98ec9a5149e506c9f9981f1356226cbc9931d0ffe5f2e0e889a72f962682b83d21701de5a54b83911b22be015cbd083d107a650bca1a90b91e123c3478894152a1d4b1684289a5149e52244d496b722324b149d1974d226e506c215981f135626d425389bf296239ac2568e7f2aee08c46f98c6d224a1bc45b3918b28a65d4ca898caf1836339cb2d940f13424fcc04c809329d258e407789b126725a54b83911b00ae01544d98d6b133e455c7ce97930c16181c99391d520722fa482c89392ada074481d97a12536269c642902707a251dc85d926720f2378c94f832907c24e5c94a53a3b03e26ac84280cb291226a44d29137224a5cc4be952c5a836607c4d592c5045e08c40eb97d2a58b52244d496b722324b149d1899f226e2634a0d9085134a607c4d59125149e5a54b83911b136656843fc931d2cb6503c9f980ab0c2e181c964842b08e2268495293b3207a26d4818878124e54c76a0d89a5149e52244d4981f13564c7490b846325494b1689b941b291226a44d2981f1356449452780ef27e6596c98e8463046208cc9628f632ba54b16842948913522694c0f89ab226e449496294112cb6485c4c68a4f2d6e518c7df80ad136648ec952889b13694e8ea0d948913522694c0f89ab226e449452796b7274603bcbff93f32cb64c747b1823124b14e8eb5b908500ae607c4d581990309506e842981f1356032ca4489a9134a607c4d59137224a06649e851379376607c4d581d71376607c4d584af134a066489b51e5862a4792842c9a30de22692bc4c9a12f1242143da961aabe7268c37889a4ae3726cc6b5971aa3cb26cc1e491e4acdb267c3a0966caf4f268409e92372f4d3fbe4d18fed225e4efc284850f241e26d2770c04f1dc1522637289a4ad6f1bbc4d251f19dea5694858938b27124bdca2a8c031802057c0a89288a80b3f447e789a12c364ee2aa6c6df134959feb3f954caf93156c4d2557da8da4a7c32a813ca3434e2c8d0957d195d603e18d82fd06cd496e4d092ab24b544e689c89a69fdb3ff48019154a1df43bc5a654c191d21ef496b545dadee420c289817cae932d34a928b4aa6cb468c9b28cad271a544cba450b19a6a34b46a690b0a18f43fc866975317b22fc4608944318fa4bc460590e918f24d5c9b1977926b2) (q (ReplayFast.packedGroup 6 0x59d6b3a9088a6975c2c4de934b2c8a26eab46c6f32d19591695580cb23b14bfe3279684a69726c4b8589bd136a26a4077934b0332010c01c92ab01964bfcba6897f13264b244df8209061a5384b228051030a3af4af093baa5ff26f4b8589b126964bfc95589a7134a4fc4a3680cb23b200f44cf86070c2e03bc0cc93310072010c5f48e81291226d44d48f6500a25414ad09539294d47660cc81d723b154e6a9c916123d554164d389a501964aac4da84ad2592408481e9505061a5384bb582092c895dae4df91d52ed53d964d380cb2556339c6428cad183626a459d89a11e5e5cb4ac292b7268e4dec8dc8199266234fc0c2817d1eca0f14a98957917b2303c5f89377181631fc9ac92f118f6458c9ab9779234642f4b3d9787270612b4ad089b5250a4aac6738d6b1366066469f89b1134a32b44d48c85134e5c8496493c51de6075c6368e6b18ea4e349c38f2d1a6635246b292f5204240f4aec95051d7e0c3495c94e102aa5914a5c967caa0b26cc4d097712a0a15dc2b392772eca4142810c9b510ba4084a0352ffae1626f4a4489a51352182c97f899f137e015c25089a1019651acb2f87cb283551ae4cf830d29c20c6c190946b2c56477a9a5c9b12e1626f4a4489a5136a26a4077934b0c16267c02b96bd25fe26fc250941b2202264cae4830d05d2285c1719609301e433aa0dc9a52912183430289b510e2506c81286b5126d506eb8580cb134a52244de89b510e21a2c0ce89a925fe26fc25093c52836075c90152ff936a21c44d3869b2a964bfc4bf863f227d5af64d2860b133e015c4da89a70d3603bca1280cb2d7a59fca67830d095a5384ae489bf25fe23e44bf89432681533e3e589a0ad7b032c4d38707137e12840cc9720ab93267cae4830d2d7a51aca67534bae1626f44d489a70332032c9a58707241a5c829a5d34b01de5c2c4d881992d0a269c4d289a90d3626d47f389bf11f225fca68939f1fd226843e28fac9fcf5c2c9a580cb284a26f407789b103325a1473589a7134a3a044d4869b136a12847f393ef259e3fa44d092ab1e5e1f2c96491a9061a4584a2095e125823c249c74fe7937a128406589b103325a1473593311ad626cc5f489a71a7e3a0460d8e47136a32b44d48c851fce23e4960938f13422cec9558f2f0f961f14b968ce7259237ccace95852bc231b4186919f27264adc5b38f09236231f4a7090d317a254349bd92f109162fc4a7a94b522c638ec608942d211a4ddc9ac8ead18f231d49b5534b937a5c2c9f88199134e26c44da89a9269623e44df84a1211e5f4a9f8c9a521162682be9d70b136a26c44d3941b134a52244d4869b2fa64fc44d08fab134e3bb459289bd03324d2c47e96c91d0203bcb428e6b11f24b049c789bf094223fc99889a9256a5784784965f2db25da48b8929f0286043431891e327b24532784cb67137a4aac63692c9266235ac4d98be91836269464289a7061a5384190848724963d141e092bb0286521c80f90531f3a267c78480571daa604abe9c9bd2e1606640779331136626d44d8934b134e23f474096851cd623e4960938f137e128447f8d6b17d2269469f8c1b1c8e32b44d48c850d8e2f4487f92b7268e4decbe99101132a264c9648ce71be631b48dc830d233e268463e8b3b29c23cbc2b392f12e5a0c8418d84870916458c5ec924b1e8a38ecbbc8bf10782423485e8c1126ee31e49ab91a32cf64b6ca5a95d920724c9c827899f2c12015c86757d3990a32b460d8be9134e26d4b8589b126961b1c5e890ff256e4d1c9bd89bd033203bc99889b311fa506c74096851cd623e4960938f137e23fc6b589a51a7e391c4d49203201e541c63697d313422cecaf08c0f18fa339c79785672e5a2d9c9bb92f123722f6463c916317e24d5cbbc8c0b234642f49ac967b18ea5e1c9c69383270e3cb46998d491aca4bd48ff8b4d1696567404b809f209e40dcaba955d1a5a35146b0938128d241347d786072722267c759805729ea4224a2a83c1078a4bdcac0931aa8d3391c4da928528d248c28ffc0ef03324cc46b58c1b17d243fc95b8c7d25e2458cbbc8c0f26ee31e49ab91a32cf65e1c69f8d331a92359497a934726f646e485e89b31c8e26d49c994f528aa4bdc9c4938b2c9235848ff900d2bb24a14918d705211947fe0778199266235ac9c08c1b17d24e4ca7a945525ee4e249c58d3f21fe4adc9a3937b237231f497891632ef242f4607937718f24d5c8d1967b2f0e4e0c4d889a51c8e40f4993904d133e015c84483c1078a467c98d541b8d6a2692847c6c51dda5c82b64c0ef2b42529c0be534b81de0664b4290fd0d6a2692b42c1d72d094796a438142a9135c2ca44981f1379522606589b5061a5224afc89a501de4794a12934b2c4a0d8c4d889b32d9226ec8478199266147964d389a9136a4794a4495f9134a1a6ca0d89b30f0247fc1b3981f134248c484591bd137e4974acf9631226e45b2acfc9a7135257e4a4489b5283626cc3c091ff303e4794acf877f1362268491891bd137e49747408e6b25824e3c6738f1f05d241bc7978b3b27265cb41b38d6b292253cc2438a012591433ea3590cea923306c4da878123fe47944d391bd137e467c4d289bb1be657e47238cad135232148b08c6d240643f4b1588c711fa2d9c9718e3d00ae42344cf86170c16541c5f49476a4bb) (ReplayFast.packedGroup 6 0x5f34a6353e9a4c64fa4b8853bb8d3e5832b8ec9a70c3a5c72c04d5a12532602492c5307936a26cc4c293070d1a1a1452487fb1342176c3c0908b134e3e3c88a88ad27765e24bb8856b0ae2517cb8c53bb8ff626842ed908b134e138c32293bb2c1a4ebc9fb869f0f7e1ed4416895b2072545c82293eaa777422c2b3859310724bdc89a4ed79dae441287ac9b3079243d2874c9b31ad652d4b088f2d270e4e3463a93592a26302a815d02b21d1445688a89b4a5cf26ac10084a1279d500e47189a4a27b26cc4d093af222649142bb9159027a5bc4b42913d210626c4ad090e1277d549e4d187fb2a4d3d5609e8f55028d3b06760819b2de145fec0f89bca3432fc45f98be91efa53d297bc73f25ed4e2637689a2a5ef23c49cd5731a1162692aa6d54d1352075c4d289bf04021294ad780cb134651563749720ae574aacb95554d937e1294aa694552d1a5cc2a2ac9a30dc62692aa1d4252a865802878d19f1be643c297fc0ef2fbe482497f89b09d673acca7a945525ee4e248d051a78a96469aad7c19904915c864d58199279d537e4d0906729bd495e6f98f689daf3b5c92b52ffa8da4bfa9e1d68d2785557e8a293b8af9b1a8cbe6547da23a51f2a37c8f928dd47268e489bcad1b08141009674a10b4214b85509991ce4262998c3ab074a049c098911aa10b12b484254c7a2c24fcab3ad6751352553406589aaaceb607c4de9675137626a4a6391d9135559d64d289a713521a6cb3a93311342422c9f9533193525534c0f89bd061a2684c0f89bd134e26a499889b52d1a45844d5955f2e424b244d295af13661b8c474869b22fe43e48b695a128064b9c9dd8057133e4d2c7fe90011fee49acafc96252f561e041b39425090e5d5a9a5cce7195a32144d289a72cea607c4de9331136a5a348b089a92b5e26cc636934b1836300c59d89a11e5e5cb4ac28c0f26ee31e49ab91a32cf645fc1e083c52a622f643718b670d3623a44d5955f2e4243e4a0192e716964e4ca7a8bf318164d6463a938d270e3cb477a93bb00ae1adc84191cb1a7e26c44cf805100aa391cad0908118fa4bc48b19779268e4dec8dc8d3726c25e1c9648d6b11ce49dc7e692cf29a216bc7cc8911121e24544df92c1277a3e34a0382092ec6082cb2c84e709c24c7c7e09289211a3b0caab52e78b6a4b9aaafc9a52abe26a29a5c9a90dc22692b46c9a7134a59d44d4869b2d1a583c9f9568d934e26a4998981f137a5a344da934b18da269434d8cad190a458447495af136635ac8ee8be92a9652244bf89951326248c48792c119ce37cc8f5965922724b3c4d08b3b233e0f1494292771e5e391cabc908d230241dcb9693930dc22d9c8f0568d8de65a344d55489935226944d3869b136a4d2c474954b23ba2fa4c0f933122c256bc6b589b3291226f46428cad18da46c49bd93ef11fe23f447c8911122a56748a9950725825964a298c1b210231f4978916320b6553483b8ce725922d9c4d08b3b2ef23e34ba98f2f2b0a4e4c60790d326ee2fc463c8c0b26ae4d648d18c752cf64e3469b9787270e4d847968ef51ee645fcad083c51c8e501cbaa97631f6253d4846950d28aa52d497b970527124e2cb244f73b03e0c344de53efa696269c4d289a90d364fbc7d892cf2272607c4de89a12556159c2bb8f73061a26944d489a7303e26f44d591d9266226d49a5948925924f1434d954b22c256bc4d9917f22da568424392e52d8e26c49fa94e110ba4124bb2926d10713dcec0f89bd255626ac8ec89a713524cc44da934b29124b249e289a50d364b3c47489a124ee159c9f78f731f623f0c89c954b22c256bc4d98ff91fe24a5c8bf916d2b42121c97296c713624fd4a70885d209240f493292630cca3e14aeb5297b03e0c344de554b934e26fc4bf870711f2552c7d886db252d4776c0f933122c256bc4d9934b136a26944d389a90d3647744df897f0e0e23e4af8976b225156bead789bca3bb607c4de830d23ba26a4c0f9331269652244de89a522fe56841e2910f20424aac9645021936a21c44d49675303e4cc49a59489134a3e3481097b3280e4c7c8a993c5205e194c094903d134206147dc908b00ae4ef28eec9b510e245844d389a9303e4cc49a59489137a26944ca89931242243c96491dd061a18747d886490c8e45b4a6993a69f1b26f4afc830d2c4a5eac3c08367284a121c7c69202a9132694aafc1992abd4d2e4d3967513522694473869b27e6422c4d0533193524cc4aa689aaa663607c25689bcac1f422c4d05675acea607c4de84ad2e1559d64d2981f148e59d2b46d68d14025c82806d009201a583a77acd331de959d6b8580cb135226943718b6718da1ad4aa689bd01de5c2cb3a8199266235ac4d98be926963a0460d9489136a32144d3962723b24b24b9289bb1cd6268443787d11e5e50cca38947b2cc243f49609123271e0c347a294f32496477c02b8173133e300430b947520a653828efc9b3030a477c9dd92e31e3a3b2cb0490b524ae53b41f893db133e50eca1e8eff1ece5e7c01d81431e9e505ab3ac9a12e1626f495580cb23b226d4b85934b255659d44d2908b09ea032c4d3959b137651c43e88993137e0664b13934b136a21d44d2970b137a26a44d3972125921ad488f90fcaceb4d2c4d2860b133e015c4da88752e1626f40659675033a4f140eb86b52bf5))) (q (ReplayFast.packedGroup 6 0x48e44d887c52d3a448c1f383ad1fba413c7e7803d297e46640a495a1078211cc7af96971fe6446435597cd2bf2460c1b654ffad1a3f447e9900f134248e44d8942509561f1497c89a507ce0eb40eb969d223a0664a7f968d2106607c37191d7135226ccb398515030a267c88c803d20773d7c0a450718f7e26828ccd68d20f64664b3981491ebe446a8ccd5671eba538cac8828b051a476a80ad68d03ae03bc4d280eb133e156c25590111f2642ec8019277134140469e486bf298d4026807972103f6269c93b89a0a1774fec4da5371a01e4f3a994d425087a4ca41d69370a7975a34b7b96510a32267c01e96f0ac07580cb46523783ae48da794cf292d194876845921caf4f21c44da56b1ad1a04f4a3696b1297e26c47bf93b92f4e50949e5500fad1a1ba44d25745937a110c24f93c09daf3b5c4df5479a8f25d141d195d2a28f451c4d890550332403c0eb90bb201245848089015134a23b447889bd0956466407395d32ac641c409f5199ad1a26f44d4819903ae26947aa9199223240ec95d924d1dca59bc4df941f0dd24762a0fd68d134e075c0cc89b5027a26f42559145283e420c37686af28aa5cec7de960d247e53744d0913d2c5a159c7f9541fad1a45140cc96f1030e0f24a6e89b30a324e743f989a124ee507cbef5009ad1a42ec80781d71352451c4d89055134a4024ae99119207646647729229137e4014c0f89bd0dd2476289ed0852d1a583c89e5229acde607c4de5005b03e5a3485d8e6d135241544d89147201e402488c81d72ba6466481d8ee5137a59bc0cc8e812aee03e464289a7200a04f4914929f01f603dc07e8c6d134a54c45f490072a2632bc37686e918365bc4b9d8fbd1d82339c84194dd136635ac39a93d5273a4c9c35587fb0fe620042de899f2e2e58346f98b4d1dc249dcbfb8b3d2a8d4026842968d134a075c0cc8f55074604fc7af95f30dd212ac9e291f7228a5094aed50bba01e075c0cc9147136221ac85d900907465d0c4d3954d136a23e44bf9615126d40264d49147201e075c85d89b120aa401c80495d3223240ec8cc80f91dca26d44d393df2cde26fc47c897f29d6268285dc8e71349403eb4689b1137621ac4d48199228e2694473900f03a226844d387d121765f448a593c72e4a26fc10095e725be0cac19390c90dd23eda864d68d134a268484587d111ce066482a914501a20ce4aed93af2192444c35f899f303e4fccb7489bd2496475c80b90131dc253744d992dd22b2050c9ce8f4f21065a52807d68d134a26ec4d48199201e5d344d087d1229626fc37491cea01f26ec90187d11341451e8a389b3201e268484289b121fe12a4af951d9a3b226aa87fd68d134a5ac44d490ff26d226ac0eb93cf258a0f24c0f86ed23ae57b40f093211e414da6b4686e9134943feb4681990dd226aa790c18121063c82807d147136626a44d889bb201e43fc47389a4a1ff5d344dd886b24061f444d0500f937621ac80790ff0fa2268287fd085229626fcc0f95f30886475a807c9bb11ce26928a3d46d136226a439a9147201e43fc9b49205137621ac9d2877f136948164d5819924094da64d5819926d25d349a393d12a3607ec4df89a7240a26ec52d970b264548de91b89a0a6d326ac9e293479342075c91bc7d1137543feb46908528da47344d581990e6a41548a290ff13424ee4bef87d10f7226ec0eb89f7279e07ec4d3856722b226949c492372232446c0c28fbd2b42420c9ce94dd2be548de3e889bb074605147af9236a1ff5a34b5889a4a01f26c439a946d201e43fc9d2877f13693ede4d592c9240a08047db50ffad1a5dc407789a9228e26ac0cc8ce71a7a26c4a8990552a622fa487f97ad268e303c8029007195e269463693270c2a31f44cf8c1b1dc2469401d803526ee46e44d08b3b18f21f443e487c30f724da44dd8e6d1be65d248b181d7095e514cbbc91cf279e5d4c85e81fb03fa2f644d38c852fee2fc4797935718164e4c8d1935929ea59ec63a97352f0e437c9c38f2d1a665694c0f8e812aed451eb4686e913494736b4680eb133e5f248e6570b91ce26929e5ca2f27955dc68428b64ad1b268c842d085303e26f4b4689bb2ee25c2ab46d68d137e451c4bf89b4a28f451cb8580cb303e26f40cc92ab278a48144d095af25f60c34b1389a72cea5a344df972b278643e494a8fb3136a49dc9f494e113614f0eb8580cb2556066490289a12d1a589c4d3947b13694a56b8595af25f6607c4de830d2d1a26fcb1389a711f259d44d2916111ce53cca3e89b4a28f5a344df89812c4e269c47c89a5303e26f495589ab03325dc4a6089a1228e032c96492fb252a4f0cb935627a55626ac0e880cb2c4d4a56b4689bf252a2692b95c9bb2d1a26fc4d288e90f8a4b5aad7d81f137a56bc500972aa787607c18689bca7d3607c4de97712d1a26fc0e889a728e2268295bd2b7268e31f4978937b22c646e4bbc9377217a31e49ab904321d15f1ea1285932f8d4ab695693e8a52b205c409912aad1b5c2cc0f89bd09424aac065968d252a4f0aad7c4ad019656baa70c0cb2e5653844109314aee3032cbb853c9a24623e49e45719a8da559abb8d2ab23b15d86bb089baac772934a63518393524f74b6a91832c7659b2bc4c15b24b143ae4d0908b134e378c6f2948510421a7c2b390eb27d945061829140ae23) (q (ReplayFast.packedGroup 6 0x4a840a48f012069557e4d882ef201e476406889a12116075c25597211db245140cc955f22125a1ca008149133e3c040279034adeb42144d089a7137e422c25593ff22da25fc8339187277e3fb4895912d2ce244f2a80d4e303060f9ca804f2587920c2479296df29c557ae4df81d7201e12acb9092fb23b20d64af596f5105e5bfc4d993fb223a475aac6d68d0dc61bb4ac64f3ba10a5a3479d83a303ae403c255972125f647648a2819913425cc47aa942526524ffc89183f70802585449487c5137e269c4da947913623fb489788ad115e5a249df981f21065a44b7d89b32176580c288850d28be207c9e5926927ed5a26b448ff121753d560eb8f3b13425cc41d1900f23b245142558199134a3d54075899f1ea259dc21e4f5587463d547af91c89eab0e8c21e9245301a3d5279dd68d07463cec79b81d7201e12acb9092fb23b245140cc89a51efe267c2ad956313524b9c0fd95b3137e269ca2e92bb1ebe3d844da89a12f8e4ee49d791a724de49142bb856b2fb64044842968d13625a1c4df855b229e0bbc4bf97191fde59cc89557c7ad1a42144d389a1137e156ca1297c72dfe47dc904912d125215c42b58feea8bb5a340cc900f23b245147bf899f134a156cab189a92b66075c255972103f6269cc0f903b25ce26fc1d192fb134253e490493b9284a5bfca2e901521065944b7b89b3030207848eb5015a10a03bc4df81d7201e12acb9092fb23b245149df92b31fba4052a2ed68d210a267c2ad945d028a4efc30592811fba49dc7c99070a0771bb4b465563ad1a1b8c4d24f7f934a3dfc4d486e32d193dfe4d28f7f211626827bfd0852d1a075c0cc83a3134a403c255972103f6269c64292e7137e56cca8980eb18da0fa48ec91451efe558c81d89b32dce578c657981f0dda3a0460d92592fe645d4ae283ff2c4140ee47c912301d645d44d24f7f83ae403c255972103f6269c0cc92e7137e03ac4d283a32ac63dfc89188f922e9558eb4689a50dda5a727bfd0852d1a26940eb900f09565c840cc80eb2b660e8c97d91d9228a26cc7bf91751ebe0524a36803d248a268490489b10f86558c9df903b2bbd3dfeb469085136626940eb900f09565c840fd89a71e76066407592e7137e56cc8b083a31e6e4bec8ec91450846104c7bf97f32d620524b01910321464aec4da9697277e60249fb897f10e21aac95695632e3e4e6c9d09570a0775a340ba8c1b03ae403c255972103c632bc0ef8b4b03c226cc6368199134a07ec64289a725ce26fca89945d133e40ec23a8e812b8a23e4bf955c5aee226fc80791d9228a339c79b8f3b2a620e8c0cc81d71cda55dc8ba8f5f1eba05240a28d2328da00f492289a1241226c469e85670f865714a429256a2eb403c8ec9145095606640eb96b1301a47dabf9d161136a56840eb900f09565c8497d91d9228a0e8c0cc897f0846104c7bf96b10292440c43897f31ec224dcb0a917525425774afc9701222940eeb46819928ba267c0eb900f095647648a283a3303e45b41a593ff087a3dfc81d56e7ad1a420c28c8184ab67269425595b313660f240eb900f2e4207ec97d819923b245141d196e71fea59547e78fdb03c25d0407589a12772267ca3694f909d63d844d882ef2acd3fd6b4681d7074612ac80791d903324b9c4df95b313660f24b7391872e4207ec4d392fb228a1fd47fa8ff1249642ec0f091232dfe23e4ba0914f284a268407590971361595697389bf23b24514a3c5741ad1a1bb40c156e7adce5a32ad9d68d03ae403c255972103f64bec0cc92e7137e47648a288010fe626844d2908b28f3269c4d0927707463cec79b969b241251b4be38649257651e2ab1d00f03ae066497384ab1f264024838d00321755beeb4689a5223a403c8ec81d709560664b7d907125ce26fcab195b307920f141e089b3303e45b41a597410dda0612ba0d68d136a45140ba91192e825f0421e897f1ebe3d740a4814528da3dfcb2a97f32cce267c3a2834d21f556ceb4690712ac606644d286ed02f9558e25589a527364474ab1981f2b65558e842968d01d6267c07381d7201e12acb9081fb134e066497389bf25f647648a283c12dee05c4ab195e3277e607c9e4901522da4b3cbe683052da941c6b4689a50dc626a29cdd81f273547269228148a7375a349cd89a90dc626929cdd0852d1a12ac88e8fcf273626d480791c92ce645b483891d9228a075cb90819925ce07ec4d289bf134e4e244d0834b227a427cb3896ea9f9f5a347e78fd3230e200c8ac9532a7374584838900f23b245149cd92f92ba2267c26493b8aba35a348b090712736269480791d9228a1bb4371969d135226ccae892f7136252fea5f93b8a5f34214b46916120e24e6c4d28fd11f9e3f4c88e900f23b245140eb84ab0332578c4d4981f0dda26849dc92f9133e5a744d992f7297e5b4c4d854bfad3a26cc0cc81d701d655f4a36900f09565c840fd89a725ce26fc1f3916123b245141d6874d297e096c7d08653136a6024c0691d52cd6476ab4ec3c92bd94be6b46968723ae59ca838d0852d1a3f447e9911d03ae403c255972125f647648a28199284a3f6c7ee9071134248e43e289b125f25a741f389a529fe578c9df981f23ae26ccb399199133e5a1cb3386ab0c2e182cb4c95c2a3335a3488e981f23ae59cc4d989a50dda26a4a128fd11fa6) (ReplayFast.packedGroup 6 0x607c11389a5134e26849ce87cb211657844d48201137e51eca6091612d365a447ea89b2acc74ae4b31506da0da26d44c981992be626843e59095135208049e796ef137d4256b4289a4a0db41b44d29685135141b64d087cb136a219494f819920da4bec4c995f304024f3c98c89bf134e4254be480eb27722694833899f29f25304b4553cf83a24f3a96fc1d1279e4b7a84ac9bb1302268484a957d2dfa4ee28b6cb4b21de0794182916cadf357844d45663acc626f2922d425211649129b1d3632ef157ce80795f313554b7e96f89a8a92f440ca4b50fb933e500487d946d2df15a4e8078ce6a38f471c5009197a32e26aa96fd685134951beaf081d1044e26a44d3946f25bd452e8a593b8a60b5784b0b9304a26b44d480789aaa26b45fc4d284ad03a206649e7968513514f3e80781fb279d5e261e097889e733ce49df4fd1ad0a26a290ed21d13413f564bf8fd51fb245647e88781226a1f2c41c5263933e498c3a18611256554ae25589baa9c74514a7193c4abd74bec845931903f644b4af5514baafa452a84dc9bf136a25fc4be89851cda3a046f9909aa4b7509492d952b1e265a4c4da501fa592281c9e24f13ad0a3c4c4df901f137a12b492d952b284a26a44dd89b512fe4fd498c88f9134e06640e89370a10b421460d4f13a03e26f425689a924b654ac8078f1322c20804a79834b03324b22789c9a9137a12b44dd942522964f1c4df91232632110c8828337067a45e4a7992c902da3c4c76b501fa01e26aaa95d25b137621c44da525ba4b657cc4d556939376238c4c59202a24b26acaf98199224a26ea85ed08b13494d869b090bd2d2634d28f8cdf3272653d48f8908d2a56407cb8b977129e2592487855ddabba5a0a92dd25b2c1d50163e29404accb2684b3292772c02586a81dc9a120761f149dc56018f765802befd08b2fbd52168cf9485137d4d6ea92940eb01b5f34b6a54f38886127ca795529ac9254a27c1c49f1f05583eb07980caa53356ca94935b1bf64d34846938f1d724de48cf977ea23b447497489bca41f26fc456920f1f463e948aa4fa39f463f1c4e1568daa8626928c1d1832d195dc6bb88eb32d194c1e983968cabc35784b4651a7a34e5a328d0d771234142168429388aa4f4214a935405a80a5a32b36d66d2d1943be877968caa4b5494b4654bba9765a32b0dd61b2d195946b28968cae535ca4b4650c7aee2431cb465749ae925a32a3bd77128ed3da6bb88f68a9eb5dc4a7a50d3aee2434aba9d7712ea54356bb890d49eef5dc47bb5723ae465a32b15d62b2d195bf6b7e968cadab5b54b465673ace65a32b00d6012d195886b10968cac5358a4b46553daa7a5a32a7bd08529ed540e8429502a9e35dc4a7850a3a1465a32836d06d2d194026400968ca2b34564b4654bf8fe65a32800c7fb2d19498e28a968ca1434284b4656658a9e5a32b42c6e32d194e762ed968ca9c71764b464f39947e5a32aa1c6ed2d1947662de968ca77f42149df55918b425a3281dc9a124ee4822be4d68d01d65f244cf55f3a10a3cecaf94f25ad1a420c0ad8f252ca226944d9903b2b213c9684181872dce0f0c4d94f3b93425cc479d89b4abd75a6c4d34f3bad1a3cec2558199303e57ac4d989a50dc61bb479289a8abd75a34c0f8f3b09560664af589a50dc61bb479289a8abd75a34af589a11e76403c8ec914503ae12acb9081992a860f9c4d286e30dda26a497381fb223226fc4d38f392ba6538cb7395a108ca4e7440087f324ee4824bef946d2afa26c4b4286532cc94e76842968d134a075c80784ab13523cec1f3911907d245848ec914503324efc9ce9263200252fc80496d525fe5f349f954bfa01e47648a287330e823f7439f89b1297e267aaa1cf3b201e47648a281d709565c840cc954327825974b9f53c1a10a5a34c0f96032782578c4d489a5088e1bb4ae99500ae7f5a3484289a72a8657ac4d08f3b201e47648a284ab0332075cad083c50782574c4d286e30dda26a488c96e7273a4efc931900125ce5cfc4df87331fba26c489e96712ca55cfe79d83c12ba6269c4d081d7201e12acb9092fb23b245140cc92772e7e0eb4bef89b0aa875a34c0f89a11e76075c80784ab2e424bec8ec91450332461c40087f322fa0f04ae9965d134e49dcb9f83ad2fbe26c2b9fd68d1342269c93b81d72e7e4ffca1295432a2a4ee2b9fc9a1134e5a6c48e912d13495976b4681fb2cba2692af5c9a52d1a57e479d81d7201e12acb908199303e1b8c37689a925ce07ec4d395eb1e4a26cc3bf89b1075a5a340cc84ab201e3cec4d0908b03ae5c8437189a903f6269c79c89b105de4b9c4df96ff2e7d3ce6842968d303e1bb437189a91e4a26cc8ec91451e720f04223815b2282580cac693c11e5203bcb3993bf298e5f34b6a573fad1a42144d882ef033212ac79d981f0dda1b8c4d48f25136626840eb900f2e4207ec973908b25f647648a295d32a020f1495c91192e7e5b9c76c911d08ca11ac9fd93ff06da53dc896955e9db34214b4681991e76574c255981f0dda1b8c4d48f251366075c80797212a020f1488c96e72e7e4ae44d882ef134207ec4d392e723b2034484592fb1db24514b7a83e908e60db4aaf8f01133e5a1cbde92091fd245649df9711028a5a5c77286ab2daa3f74b335711ad1a422c305971123053c064d8804f007a)))) (q (q (ReplayFast.packedGroup 6 0x664807944313424f148a2972125f657cc4da89a5214226fc4bf914b25be269c89588f92c0644b47f68f38a807500c89a89a6a8070664807944328064b9c4d496851349580e4d090832c064f2cb7889b128da486aa01d06d22c2403c0cc9443278a4514a0196911d022fa459d89a11e5e4334ba990db2e625c846f995f31cd626d44df957728e234fc4d288f91676268479790cd2ea6419c63692fb03325a4c47496852e9226a46579393279e544caf590d323423214c088c0f210a4adaa21d06d1be6066480796932be639ac4da81d1303e26944d389a116763a047979443228a4b4ca3d916111d25a444d98d6b26f626fcabb96f922da4e4ca3b9629195d51de4d389a511ce31b45f48b3b13423cbc86697532a26321497d88e911f26044a3b968d18354dee807819928864b4c10096291351510e4d289a1211607444d389b5303e41b40cc900f2be6510cb1589a928f6089c9bd904f280a1f14a3693af21fa448ca3788f90d7e0ce419e8341137e4fcc2218f8322f203bc8eb8fcf1dae26cc95e81730996577485f537b934207444d394432c5626a4a898caf134a422c8338f2f136a607c7408b3b190a31b48368df32d2657cc7358be92e924dec6b68d6b22560c241e491d7183657b48bc911d22a25c944cf89bf2aee26c469f8f9d25ae43541549331284a4754933836ca6f75a4c0e88c8518da46c44d089a7288658ac657937b23722fa459d8f2f219a5d4c86d89a92a265eb463e92f122c65de49b08c0f134a422c83397492726434c8d0902b18f24d5c8d1967b2f0e4e0c605906d136a57cc807819928f60344063981f1d0237cc7358e472196415443296dd137e4b04221919f271e475c4d9912b1f3a306c4cf93592f1231d48a39531271a53d49c397351e5a59246998ef51ac250ac6b290f323e25c6cbee8d3ea19707444d389a51342422c8339749288658ac4d49513195e3cbc4da981f1d022cec6428c6d20da37ccb4995f31cd62fa486589b306120f248eb9179223a4544b9289bf2aee26c469f96dd25ae43d4154929f284a267c1b69543183643548ea9267a4ce58d4a6694b328da5ef2865c9a103a2269c7978b3b134a422c8339749272626d4af9900f0332510ca3d962b1352544c65790cd2ea6607c7408c8518da41b46f996931cd62fa48958c1b219626fcabb897f11f25b74a3892d728ee4a7c4d894251bc63794a428f310682208434f856727da4fcc90480ef28da050c8ed82532a59432eb4989a103a2269ca21962b195e32146368be916763cbc866975321b626a4a8997ad18fa4bc48b19779181e269484590672e924e4c86991a1205631e49ab91a32cf65e1c605912b18364d6463a938d270e3cb477a8d6525ea34cc8d8937b23724d849c189b52be6403c0cc947b303e3a048368df31cd6391c221919f23ae51dc8659039296a3f646af93812a524b049c7908d2e364a14b9a900d29e954a6b158e8118da57cc7358e47136a2fa4839897f2dba51c496b9529253e5094b9a94f5179e5d540908f451e960d348ed50cba33e26840e889a72c5626a422189b5201e0664a3d80d1018e32bc4d2908b1e5e607c7408b3b190a31b4b498e6b22261a7c2b39425246e4fcc90489b11a7e03bca3690cb271e4b04b6e960d253e050ca9683c51e8a0d34bc89744a197391c4da8be9211a38f471d928507be0f74806860721963dda895d543134951eeb1589a9232e51eaa21c1d1134e26944d0908b20ce2cec79790cd2ea6607c7408c8518da41b46f98199201e5a4caf98e6b17d2458447488e72d225d244d98d6b27265a144d48caf2a26510c8cb92c9137e55dc97d931930224214a3b5443ad2626944d0908b03a2269c83388e920da607c8b0969113665a146578c8518da2cec79790cd2ea65d249c990d323422fa486d8c11135240ac63c9357234659eca218c7d23624bc49b391b922c65de49b09513181635ac4738df32be639acaa18c1b26b231d49c693871e5a3f64895969a9fb35e1c77a8d6525ea34cc9c189a91d025a4c72389b517d23f64a5a94852c22357cabb9381251e0f14baa976329ea5cd4a94512ba46e26c44908913124a5094836981f22c25a446b5969303a232146368be9167626844d38f2f219a5d4c86d89a52116419c47497492726434c8d08c11288631f497889b32d0a32bc8b19779135240ac63c9357234659ecbc395131816550c60d935918ea4e349c38f2d1dea359497a8d330d5e1ad411391b126ce46e49b0938311ce3a046f98199201e57cc73594df225649dc9f6904b24123f1ca3692cb2a063c9479c95251f3256447b7974524f655dc182952f28ed3dbe7b7946d13525a4c4da8be92b420f041e297552a5a53d4b9a96491ac24e04a43814301d605c44cf93a9281e139cafc911d0886483ca0354879352391c4da9487209a3ba494284432a5226fc76191151f22602a792c1991e4a580cb2896e7078a054ca9691e4a5973dbc69f8c1b2a2645847409693136a2fa48c392cb23b253ccad083c527ca26fcabb97551f6a44548ea90c71f16488426193ad2f46512434b506d8332403c836972125922694b0b97231fa1585e4d089b5132657ccb0b9305249e0d248825723a01e41b4b9081d1134e26940cc89a121161f2c4da981f25925c8c8b088e92d365a441a889b329e63f544df506d936a0664af9906d03a2) (q (ReplayFast.packedGroup 6 0x4844a1292612a56407c8fb96532b8e458489289a1211626d40cc93cf134e538cb9090bd2fbe15dc804818302fa446c0f0908320ae3d7c8eb924b028a26cc8c38fa12532525a804d00f1e76500cb9892112a5606649e789a713424984a7197df0aee42f46428c6d1836544c59d8f2f219a5614607937718f24d5cb2991612d4e32bc82195c723724b9c8928e812aee420463e91b125e24d9c9b19361137e0f241e089b31ad654c480494bb22b22f6479890ef296a4e4c8d0974b1e5a54dc84d8df310264e7280fd4032422594cae389a1211626d4a958199279e269c93094e3203e5d4c88c911b13623ef40c295a1217a5f7c4d990830aee4aa2b29d00f28064844930952b224a26848459425136a06649e789a729c6594c9ff97c12d2226c48bf9663223226cc85e97df22365b9c2bb95a125534564a4b5425a806403c4da89a1242254ac0cc93cf134e4984a7193c5284a4aa41a589b12bb6469c4cf969d13662694845925b248a449488997df027a5bc42bb903b210645648be93bf2b424382a4bd0e1277d598e807921124c254ac89280e72cc6574a87dc9a70c4e048cb7f951ea5434a8487d5211a422525c4d25211a8064844a218201137e25fc4da5443a01e3cecb989403095a510c4d090a3183606649e789a72c5632bc4d2908b24b64844b2f8df32f4e3df4642951318da5c8496492d3027604a409c80c701a25c0c83389b11a7e26d4c0f897f1d0226fc960938f233e110c8eb89b322464f1c3e297491e26503c0a997811ed2593c8bc834d0672476c7ab8f4b2231503e4d289a12116419cb15940f2cb65b9ca9293f31e72193ca5f9664a247500c4d0908b095a448c48b909d27724ebc32786bf298d484680794032f4e12b4a218199279e269c908953f2be6480c4df9123263250949738443238e4414af0813b025204e491b80c701a20ce41a089b123b65004851981f1e8e427492581731e323b5a908d4971349597ebd3965f2422525c4d257a7a80612b4bd39442a423480c3e589a0abe757cc9085203abe6480a9e3d5f3278d57061ff89baa03f0e8c4dd517f875226ea930d26128055d4e1d689baa3730fa44dd55c787ce26eaa95d52b280540ee20d89baaccb599481d539da73a571ab53d68513495f7ebef89a0a39b03bc8e651a7a34e2682804d0092d4d4d9eb989367237143368669752a6c75cc49b15043ae62410a85ec9a10ace5f7aa4bd5432806238cb4289bd095a26a4a4b819d279e500c79d973111d242f44da88e3137a57cc8bf84ad288621c44bf901f13425704ba494532ea6451463691b12d0a32bc4d495131836420463e91a523722cec8b0968f1be6525c74089a7190a23e47be8f2f2b0a4bc48758bd92726303c8b191a126ee5de463c936126ae4d94b3d927721d255dc9fa8f12a4ef269c4d0908b207640e493b86452775407e807940311c626f4b4289a9136a42f44bf9497033a23a4af984ad203e510c8cb92c9134e539c95892fb27fa191c7fd568fa80626f41e484ad2d1d42f6a0189bf217a0804b4289a8a17b500c80788e3137a26fc2509497033a23a48b092c9228a5a444d990bd2d0a0f144d4844329e6461c18283391eae4ae488c8ee91dbe54f4b738f38ae075c0ca015497a8065a144d488e3137a12b4a4b89a703324f3aa4bd54311c65a148b088e911ce500c4de95f3095a510c4da887113525a444d98199279e525c4d08f13137e5b8cb709133237a449c8ea85932e393c4ea0189a9137a12b4a218f13251e53cc8c3846b2439525ea0189b50402525cb7089bea92f500c97d82012632525a90ed00f280606644d0908b135212b4a21972125924b4c094813b02720344063834d243a419c8ed940113623d1c841817326b64efaa9fd5f32a7d3ceeaf98e6aa38f403c8e39402a2ff500c4dd917f1e7612b4a214f3b936a26ec79d87cb13414fd6a0182012d0a26a279dd00f280626ecb2f887122fe3cec4df84a127ea480c8e0912322c20664b4289a9232e4c64221909c9e77500c8bf84ad137621c4b2f917f1e7656841e496ab136640043c08f8f29ce45144d087cb27ea258441c54e7a01e500c0ce89bb29ce407c97d89a72be223e484c4f3b937621c4b2f8f3b22c25b5c4d05781829a5e02958d40313764bec0fd93192562440c84cd09923a93cee4d090bd1e7626d44df9761226a269a79dd4031e7645fa85ed403303e5a1494789a8ae63403c6735403a01e26aaba5c9a9195e544cba55443abe626d4807819928865c8497d89a128065cc44d990bd01de5f24b9489a52d22475cb1d90a1135226fc9e7931912fe269c9cf930b28f942f60cc90bd25be269a85ec9b5217a26fc4bf973113660f24836830928060664807944313424f148a2972125f657ccb6e947111f255f44d890fd280a43d41549425133e0db4bde94cd20f6455285ec199201e510c973962b13515cc60cc900f28864f14b9091452e6242f48a5912b134942f685e89a0ae635cc4a018199201e510c9e291452e424becaf989b501de5f24b2889a52d0a44aca6389a921423ce47cd93cf263226fc4d390fd12fe3fb4a6f57318332403ca2189a1278a4514b9092fb136a5cc4b289729134a5a14b48912b135259cc8508f39263257ac8018ffd27f55cc60cc900f28862684b9893c5228a5c848a589a522574024a5f89a12bd65a144d4514ba806) (ReplayFast.packedGroup 4 0x4334ac28c0f26ee31e49ab936326c2594c8b096a7195e410cbc393832b8e46e493092e7224a3a04abb9425278a03444df972103fa07fc97d901f23ee42f44d88d3f22365684232847307920f044d9953117b25e040c2907325725b9c4d989b1134e5bfc4d0908b2d4e538c826813d2b864424a36803d25765a5c77292092a3e4f742bb86ab22b24acc9df8fdd2a7941368079403209a26cc4d889a72dfe268484596a7278a0344a7193072cda052431390fb2d2e3b9407d93f727ba15dc75b91590d5627049df82a723060db2b36c9a121165a9ca36803d2412267c2bb85670c1645649f9966d301a4efa839d4032e623cec6b589b31a7e26c44d389a121165a9c4da90731e5e32140cc8c6d1676498482b8f5f2b8252840a281492c4234c47d0930728da00f49c98d4924c646846b2903d2e964bd4aec8f2d1d7d5e06a019731190a31b4a8989a71676268479790cd2b0a303c9bb8c7926ae422cb538caf2086420463e91b125e24d9c9b1936103fa07fc97d819903be056488c978116963d7c6989393028a05246a491a11f424c1c01c974b1be65fdc858511ba01e500c85e9211284a4984a95901f23ee594cae391251342422cb9081fd03324f140c1817d223607840ac90831eba3d7c8eb924b028a26cc1a6958f265a4a8285ed403201e))) (q (ReplayFast.packedGroup 3 0x420cb1956ffa806403c79d921124c2066497389bf2a564f3c4d3942513625d4cb7f914f1342422cb299161210203bc9f9869f2f9a5a9cae391b9136a5c8497d94e3278a26ccb3996511fca4fec88e907b1e520d3488c8f5d25413f967f294f720713ca679496d5277d3cee79d9403201e5cc469f89b113424844a958199279e422cb299161210203bc9f997cd01d6267c07396a7195e571c8dc926125ce44947409577190a538ca898c1b18da11941e483c102e24ae44d996732a62528479890ef2daa3da4a938df2a103403c79d940318da544c60d908118fa46c4908952b03324f3c64292f126ce269c59d89a11e5e) (q (ReplayFast.packedGroup 2 0x4f3c4d392612e424beca7192e721164494b299161210203bc07593f3133e1a7ca1295db2fbe402427592390f861afc8e689b30612475c83d81e127f606047c98ff121064efaa12d403201e4204077921124c254ac89289a121165094b90819913625d4c8a78f3b2dfe0c248eb82a92dbe0784ae981811eba) (ReplayFast.packedGroup 1 0xb42981f13795a16b42940313515a16b4289a4a807500caa189a4a8072694a01900f136a2684908952b0332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x210000000000000000010002000000001010220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x210000000000000000010002000000001010220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x210000000000000000010002000000001010220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 60, 97, 112, 184, 189] 0x210000000000000000010002000000001010220001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
