import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x6a0940a805)) (leaf 0x1021fc3c871)) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf6de625a)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x120810)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12a64d498)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb0559232)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe214426849) (leaf 0x10e615266)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xdf5b736c)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1546a1540)) (leaf 0x1fa3ec768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b634c2d853)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1025fd260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd4da2342)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x13866927e)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbbd702de)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e635270)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x17e6f52a6)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,(up h 64 [63, 60, 56] (by decide))⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 46 7 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 58 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x620b414825)) (leaf 0x18a29446885)) (.fork (.fork (leaf 0x1021041e821) (leaf 0xfbdf025c)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x122814)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x130e5a27a)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb6d662ca)) (leaf 0x13225c43817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1368bc)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe55c3250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1696cb29a)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f23a45c8a9)) (leaf 0x15e23c4380f)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10960b414)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xdb5af24a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x144858)) (leaf 0x1f23d4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11e88c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x125643274)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf1ddc256)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x2b5)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,(up h 66 [70, 82, 98] (by decide))⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 1 7 (by decide))⟩,(up h 75 [76, 67, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 71 [67, 87, 7] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(start h 2 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x19e23c2780f)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf8dea3d2)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x121812)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d6534a4)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11a884)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13583a)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12789e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14b866)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1722a44c889)) (leaf 0x15a23445885)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x106605262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd7da8248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x142854)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbe57523a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12163b272)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12b826)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x188f0a2ac)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 70 [69, 66, 86] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xa213424845)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd259d338)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13466127c)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb956b2d4)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11a62d26e)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1298a2)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x173ee02a0)) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c237c6e8db)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1338b6)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdd5b324a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x14685c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc4581300)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13b8c6)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf45e1258)) (leaf 0x1ca33462885)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 2 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xba1340e80d)) (leaf 0x1021f43c871)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf7de83ce)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xca58d240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12c6514a0)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb255d2b8)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x110619268)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x15b6af55c)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xf21d434865)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xb214424809) (leaf 0x131832)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd65a5348)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f280)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f63746c)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xed5d3254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15587a)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,(up h 64 [62, 60, 56] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 48 7 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 31 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x7a0ec1682b)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfcdf225c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd159b244)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13e84c)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb7d68236)) (leaf 0x32c3585b09e12e24843016)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11862926c)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xe6dc6250)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14f86e)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1c2364688c9)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10a60d418)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdc5b124a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x14585a)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc357f2fc)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x126645488)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12c8a8)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2bd)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 2 2 (by decide))⟩,(low h 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 33 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(start h 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x7a0ec0e81b)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xcdd94242)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13d8ca)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xb4d622c2)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11462126a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14c8e8)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1722dc4c897)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x132834)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd9dac248)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x143856)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc057923a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x12363f272)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf05d93b0)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x158880)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 1 3 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 4 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19a32c2684b)) (leaf 0x19226444887)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1005f925e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x123896)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13f84e)) (leaf 0x1e23a468871)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x11c888)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11c63126e)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xea5cd252)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1528f4)) (leaf 0x2023fc788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc788ef)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10d613266)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xde5b524c)) (leaf 0x16628c49833)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x14785e)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc6d8630a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12964b276)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf5de4258)) (leaf 0x19e32463847)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 68 [67, 76, 100] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [81, 73, 25] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd212414809)) (leaf 0x1021fc38841)) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xf75e73cc)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc958b240)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13c8c8)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb155b2b4)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x134838)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdfdb836e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1576a7290)) (leaf 0x2023f47a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce38c33863)) (leaf 0x19226448889)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1035ff260)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd5da4346)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1408d0)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbc5712e0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ee3646a)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xecdd2254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1548f8)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,(up h 64 [63, 56, 32] (by decide))⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 47 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 68 [72, 76, 100] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 31 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15229c14827)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfc5f125c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xd0599244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13165b27a)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11b886)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11762726c)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe5dc4386)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14e8ec)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1822fc5c8b7)) (leaf 0x1a22c44888f)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x109e0c416)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xdbdb024a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14968b288)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc257d23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x125e44486)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf25dd3b8)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x2b9)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 72 [71, 88, 104] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 33 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(start h 4 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x7a0d40e815)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0x10ca17) (leaf 0xf95eb3d4)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xccd92242)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12de544a6)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb4561234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11361f26a)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe25bd24e)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1626bd296)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3344e88d)) (leaf 0x15a24446885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x107607262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd8daa248)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x14267d284)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbf57723a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12263d272)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xefdd8256)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1578fe)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(prev h 20 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 50 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 70 [72, 66, 86] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xe21a428849)) (leaf 0x14e25c47887)) (.fork (.fork (leaf 0x9a12422805) (leaf 0xff5f725e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd2d9e33a)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x134e6227c)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0xba56d2d8)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11b62f26e)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe95cb252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1776e72a2)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x2023fc708df)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12266)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12681c)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc5d84306)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xea19431825) (leaf 0x128e4a276)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf55e3258)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 67 [71, 75, 83] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 7 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(prev h 2 7 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 56 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 19 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x13e23c0f80f)) (leaf 0x1021f438841)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf85e93d0)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xcb58f240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12ce524a2)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xb355f2bc)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11161b268)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xe0dba372)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14a8e4)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19231444885)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x105603262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x124898)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11d80a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11fe3846e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee5d5254)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1857032aa)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 64 [62, 56, 32] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe21b41882d)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f82e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd1d9c336)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x133e6027c)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb85692d0)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x105159) (leaf 0x13783e)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe7dc8250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1706d929e)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fa3b46e8cd)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10ae0e41a)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdcdb224a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14ce9228a)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc3d802fe)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126e4648a)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf3de0258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x63e)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 2 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(bitC h 43 0 2 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 54 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 33 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(finish h)⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x820f41081d)) (leaf 0x11a22442883)) (.fork (.fork (leaf 0x1021041f821) (leaf 0xfb5ef25c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xced96242)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13065927a)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb5d642c6)) (leaf 0x13e2644b817)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x114e2226a)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe45c124e)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x108175) (leaf 0x14d86a)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1722d4548a5)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x108e0a264)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12589a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x145e84286)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13a8c4)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf15db256)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x18ff182b0)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,(up h 66 [65, 68, 70] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 1 5 (by decide))⟩,(up h 75 [76, 79, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 63 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1aa34c2a853)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xca13422805) (leaf 0x1308b0)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xd45a1246)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13766727e)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xbb56f238)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1388c0)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xeb5cf252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x153876)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x119802)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10de14266)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xdedb636a)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x153ea028e)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc7d8830e)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x129e4c276)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12d82a)) (leaf 0x1ce32463847)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 46 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11e21c07807)) (leaf 0x1021fc3c841)) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf75e725a)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x120890)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13c848)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb0d5a2b2)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xe214426811) (leaf 0x10e615428)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x148860)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c32863)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x107145) (leaf 0x102dfe260)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd55a3344)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x140850)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbc571238)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11ee36270)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xec5d1254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x154878)) (leaf 0x2023f47c881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,(up h 64 [63, 60, 32] (by decide))⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 128 [126, 124, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x7a0d416825)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x18210418821) (leaf 0xfbdf03de)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x122894)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x130e5a4b2)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11b806)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x116e2626c)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe5dc4250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14e86c)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc5a8b3)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x109e0c264)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdb5af35c)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1448d8)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xc1d7c23c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x125e44274)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf1ddc3b6)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x2b7)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(start h 3 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1a624c29813)) (leaf 0x12621c42883)) (.fork (.fork (leaf 0x10613f) (leaf 0xf95eb25a)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x121892)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12de54278)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xb3d60234)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1358ba)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe1dbc24e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14b8e6)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232454889)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x106e06262)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1428d4)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xbed7623a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x121e3c272)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12b8a6)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15787e)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 65 [66, 67, 73] (by decide))⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 4 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x19231c24847)) (leaf 0x12e23c43883)) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd2d9e244)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1346614c0)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb9d6c2d6)) (leaf 0x1b22e44c895)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11ae2e26e)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe8dca252)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x105177) (leaf 0x151872)) (leaf 0x2023fc7e8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023f4708dd)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10c611266)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdd5b3364)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x1468dc)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc4d82302)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x128649276)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf4de2258)) (leaf 0x19a31442845)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 67 [65, 71, 75] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 2 6 (by decide))⟩,(up h 76 [74, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12223c0880f)) (leaf 0x1021f43c841)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf85e925a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xcad8e240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12ce52278)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xb2d5e2ba)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0x107151) (leaf 0x110e1a268)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe0dba24c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14a864)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1021fc3886f)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x19216428849) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x124818)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x13be704de)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbdd742e6)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11fe38270)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeddd4254)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1558fa)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 64 [62, 60, 32] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x15a2ac1682b)) (leaf 0x3104a08c11021441004)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfcdf23e2)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xd1d9c244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13e8cc)) (leaf 0x1e23bc74871)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xb8569236)) (leaf 0x110197)) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x118e2a26c)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe75c7250)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14f8ee)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c2374688cd)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e264)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdc5b1360)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1458da)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc3d8023c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x126e46274)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf35df258)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x2bf)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(start h 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x13a26c0e81b)) (leaf 0x14624c42883)) (.fork (.fork (leaf 0x820fc18821) (leaf 0xfadee3da)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xce595242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xb55632c4)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x114621440)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x165ec4298)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23645c899)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1328b4)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12581a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1438d6)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc0d7a2f2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a844)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x158900)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 21 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 1 4 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 51 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 63 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xe21b42884d)) (leaf 0x13224444885)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x130830)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd3da0246)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13f8ce)) (leaf 0x1e234458871)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xbad6e238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x138840)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xeadce252)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x17aeee2a4)) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x2023f47c8f5)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10d613424)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xdedb624c)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1478de)) (leaf 0x2023f47d87d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xc758730c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12964b494)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf5de43c6)) (leaf 0x1ae32463847)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 68 [66, 72, 76] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 10 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 57 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11e22c0780b)) (leaf 0x2022043f871)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc9d8c240)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12c651278)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb1d5c2b6)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe05b924c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x157ea8290)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d638c35863)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xb212422809) (leaf 0x103e00260)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd65a5246)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e280)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbcd722e2)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11f637270)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x181efc2a8)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,(up h 64 [63, 56, 128] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xe21a418829)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfc5f13e0)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xd0d9a244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x13165b4b4)) (leaf 0x1e23bc76871)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb7567236)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x117e2826c)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe65c5250)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x16ced229c)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc5c8b7)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xda14426845) (leaf 0x10a60d264)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xdbdb035e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x149e8c288)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc2d7e23c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x126645274)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12c828)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x2bb)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 2 1 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 53 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(start h 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13a2540e815)) (leaf 0x12622c42883)) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcd593242)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13d84a)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb45612c0)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0xea15429815) (leaf 0x113e2026a)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14c868)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722d44c895)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10760740c)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd95ab248)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x142e7e284)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbfd7823a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x122e3e272)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf05d9256)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x18c7112ae)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 65 [66, 69, 73] (by decide))⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 1 2 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 4 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xf21a42c849)) (leaf 0x13222443885)) (.fork (.fork (leaf 0x18a13424845) (leaf 0xffdf825e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x123816)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x134e624c2)) (leaf 0x1e23b458871)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x11c808)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11be3026e)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe9dcc252)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x10c177) (leaf 0x152874)) (leaf 0x2023fc7c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023f4788ed)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x10ce12422)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x12689c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x150e9a28c)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc6585308)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x128e4a492)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf55e33c4)) (leaf 0x10f1c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 68 [67, 66, 76] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 45 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x15e23c1780f)) (leaf 0x1021e438841)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf8dea25a)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xcbd90240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d653278)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11a804)) (leaf 0x13225442815)) (.fork (.fork (leaf 0xb215429845) (leaf 0x111e1c268)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x12781e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x15eeb6294)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x13a25446885)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0x19216424809) (leaf 0x105e04262)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd75a7248)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11d88a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x139842)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeedd63aa)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15687c)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 64 [60, 56, 32] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1021c420831)) (leaf 0x3105209411822042882)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12f8ae)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd259d244)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x133e604be)) (leaf 0x1e23bc68871)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb8d6a2d2)) (leaf 0x1722644b895)) (.fork (.fork (leaf 0x108159) (leaf 0x1378be)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x129822)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1508f0)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023c4708d1)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x133836)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdcdb2362)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x14d69328a)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc458123c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13b846)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf3de03be)) (leaf 0x1aa33462885)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 98] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 2 4 (by decide))⟩,(up h 76 [75, 74, 92] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c628c31823)) (leaf 0x14a23444885)) (.fork (.fork (leaf 0x1821041f821) (leaf 0xfb5ef3dc)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcf597242)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1306594b0)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb65652c8)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11562326a)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1288a0)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14d8ea)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1822e4588a9)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10960b264)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdadae24a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x146685286)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11e80c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x124e42274)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf15db3b4)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x2b3)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 66 [68, 70, 82] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 1 6 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(start h 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae34c2b853)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x101dfc260)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd4da2246)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x137e6827e)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xbbd70238)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11de34270)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12a824)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x1538f6)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x119882)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10de14426)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xdf5b724c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1546a128e)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xc8589310)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x129e4c496)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12d8aa)) (leaf 0x19231c43847)) (.fork (leaf 0x1021fc3e841) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 46 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc3ea4d7d83ee06ca6bdc1130fa135e63f287e90e860e6a6bbc5a30fd135d62cb87e89ae71f640f282289ae3142c28b8d209adf1a6c3c84d6d8e821d0c0cb4d6b8eda1e526b4c7070e12359e06a8d6582b604fa6afc36706da347a5fbcb391a5a2cea695ca2d1a5628ba6adcd5712de356c5fb4d579aa6355c6af4d5b9aae356c4a24d539ac6354c4944d579aa6355c4964d639242248c6b0cd610f9e122c3e64d6180da1f2c24787cc9abf250c4a589549aa7354c5fd89189aa7354c69389089aa7353c6a988f89a9f35646a788e69ab3237c4708d5580aa1f3c22d80510f9535766a88d5d137935464d78d31136135766ae899f135935766508d5d133932864c78d29132135766ae8d571ab6262c4c6897512ee3284495894517ee25b46a6c95b103625725fbc94b12ad32864bb89751242205c4914d5b9aae356c4984d579aae2fec48d4d579aae349c4854d579aa6355c47d4d5d9a9e35726a9cd4f1aa623a26a7cd4f1a4a23526a7cd4f1a46352c45f88c1116e22e44548895111e1ff44484d5d9aba354c6ab8d5b17f6349c4b9894b12ae25c44ae895b11d223ec485891b12622514495892d1242248c48c890911f2239c46f88e1012a132c3e74d5b9ab62fec48e4d5b9ab6349c4864d5b9aae356c47e4d579aa6355c4764d539aa6349446b4d539a9e354c4624d4f9a46353c4554d239146348c4524d5d9aba252c4ac4d5d9aba355c6ad8bfb1a4e34946a78947129224dc49c8ca111ae23b447e890d123a24bc49889231236242c47d88e911aa2fdc45588bf117212b43e64bf791462fdc4524ca19aa6353c46188c5117222ac65088a49abb35745fd8d271ab6355c6928d531a9e352c49989351242247448688fd11d623b446f88d71186231445b88ad0022223c44a4d579a4a355c46c4d25919a34944674d5d97f6357448f4bfb922234bc4894d5d9a4e35744874d279202349c4814d5d9ab6357447f4d5b9ab6355c47788f111be23644668bfb119d35766ae8d5b11e535766ae8d4d11b935766ae8d51119535766ae8d55116935766ae8d59114135765f58be91119356e6a68d5711b535366a88d4d119135466aa8d51116535566ac8d55113d35665f48be71115355e6a68d53118d35366a88d4d116135466aa8d51113935565f38be51111354e6a68d4f115d35366a88d4d113535465f28be3110d353e6a68d4b113135365f18be11109352e5f08bdf110535265da87e5176534fe69f8ad89a8f34fc56b4d459a7e2b526a1cd3f15a535065688d3f8fb62b3a69ec009108e002a69dc009108a002a69cc0091086002a69bc0051082001a69ac005107e001a699c005107a001a698c009103e002a697c0051026001a696c0011022000a695c001101e000a694c001101a000a693c0011016000a692c001100e000a691c0011006000a690c7e70fba1fda68fc7e50fb61fd268ec7dd0fce1fca68dc7db0fca1fc268cc6fd0015345e37d800a9a2b1b9c0054d138dca002a688c6e30015343e370800a9a1b1b7c0054d0b8dba002a684c6d90015341e36b800a9a0b1b540054d038da6002a680c685000d33fe341800699fb1a040034cfb8cfe001a67cc67d000d33de33d800699eb195c0034cf38caa001a678c653000d33be328800699db193c0034ceb8c9a001a674c649000d339e323800699cb19140034ce38c86001a670c641000d337e003863f00093376003863d0009336e003863b0009336600386390009335e00386370009335600386350009334e30e800299a3186c0014ccf8ab2000a666c5570005332e2aa8002999313a40054cc789ce002a662c4e50015330e271800a998313840054cbf88ee001a65ec475000d32ee2398006997311c40034cb788de001a65ac46d000d32ce2358006996311a40034caf88ce001a656c465000532ae23180029953000c2308000994f11340014ca5886a000a651c433000532862188002993f0cfc0044c9d867a002264dc33b0011326619c8008992f0cdc0044c95866a0022649c333001132461988008991f0cbc0044c8d86160022645c309001132261838008990f0c140044c8586060022641c3010011320617f800898ff0bf40044c7d85f6002263dc2f7001131e617a800898ef0bcc0044c7585e20022639c2ef001131c6176800898df0bac0044c6d85d20022635c00905ce002a634c00905ca002a633c00905c6002a632c00905c2002a631c00905be002a630c00905ba002a62fc2bd0009317615d800498b70ae40024c59856e001262bc2b500093156159800498a70ac40024c5185460012627c2a10009313614f800498970a740024c4985360012623c2990009311614b800498870a540024c418526001261fc291000930f61478004987700141468006987309e40004c3784ee000261ac275000130ce0ab8000986305540004c2f82a60002616c151000130ae0a78000985305340004c2781920022612c0c70011308e06280089843030c0044c1f8182002260ec0bf0011306e05e8008983302ec0044c17815e000260ac0ad0001304e0558000982302a40004c0f80ca0012606c0630009302e03080049813017c0024c0780ba0012602c05b0009300e02c80009803015c0004bff807a00025fec03b00012fee01c800097f300dc0004bf7805200025fac02700012fce012800097e3008c0004bef8042) (ReplayFast.packedGroup 6 0x3d4e5778af10bfe17e43f74f518226042c18c8efa9e9f168c3e64f4d9a6e34727a5c3cb074635627a4c56902f21f527a3cbbd074a2efa7a2c7cb1e8703440758e569e832f545eb4f3f87460f2a79ecbbd1be62efa79dc6a50f293ce63f483a9078d3cde0e687d69e6b03c407e8d1e9e670d6c68f4f3182ba03540a34f239e461faa797c937094a24e2796c37f18fa0dea795c9d10a26274a794c50f0fdd3c9e19283290fd21be43ef4f2588461f2a791c74f1e4135663f58ecd1e4138b63798e2d0fd134966928d589e431eac3f54e1f8bde387a78fc43d08453c763e981691af13c6e3e980d51e013c6656d85f315b93c5e0b48d869e2b12642518d1c9e27050441681489e231eb43f54e2382c6388c3ec4f0f8f4e1faa779c06b0f953bde77b8ef29e1b0e541c687969e1718a43624f098fc209b43ff82729e0f172c2e787d71e0b05a43ea4f038faa21642c44f0183321f4a77fc6b10d913bf603c80811a353bee07b80ef1a3d3be63e9816903313bde10685cd0fad3bd6103820f0fb23bce2e887d49de3014c04e4eef8fd616d429585ad0f561d2c6904eed8cc219a468e4eeb8cf219dc1e24ee98f8e1c1c3c84ee7810e391c68d4ee58fc61b2467586c49af3076c06a8d869b1f1f7c3e585ed1886363c6bc824306ea0e725fcc7e104d22fe41394ee381e603d43f64ee1890615b42c34edf8f9610b442684249d9b3b343ad87d49dbb1f3c026809e9db71f540bc81b29db318943178ed784d21f8276ac7cb003a39046118c8d1a3d377634d8ddc9da7136c3e74ed18ede0f6c3f54ecf84d61f82766cdf3075a1fa2765c0a50f9d301e6038d1a9d931f54762856f02f21f5a763c2a50fd13b160d887d49d870f2442483c49d830f143f44c058faa302460281b09d7f072c3eb4d6581ae359275ec0d7027d3aee16882cd0fc61b1431287e09d7308d41344eb7983e347a75ac7eb04020e8c6e84eb38cc6196c68e4eb18f9e136442784d69d5f04fc0a48c1f1926347a756c09d0f9d3aae1a9813e9d5308040fb82030fd61f5c3b687aa9d4f1fac3b685cb0f6a1eaa752c2510fbd3a8e3e784d910aa136a750c40b03d6089274fc7190e2e348274ec7e30d8a1b1c34a86ad1a393a6e0d787d49d331c843918d209d2f12dc25e87ee9d2b07e41154e938f9e394c68e84b909b13a463e881651d15380e2848e029d1f18a4316837a9d1b1f8c36288750d993a2e3e8832302193a263e584590bce108a743c28106f53a1606d85010fa13a0e29585c29d0305841a8840d06f539fe08687d09cfb395c1c14e7b849609341bd4e798fa20434638830f1a3d39de0f5816106a204fa73ac1ad0fa939ce3e587ff00361f2a714c6a51c5139b67368b5c9ce339b45af4e6b9cd62e52737c7cf0d1612fc26b4e6d96b234d45ad4e6b972234ec5c94e198a56386271ace3516d939a671a8b6e9ccf2ea41b88baa9ccb0dec1bf8c6f1cad398e3a087431cc3064c3e94e5f8fb210440b0822a9cbb05841154e5b8fa2056c6bd4e599a720be272bc36906c2347a72ac5c10fad394e24084951a3939460da87d49c9f165c2d187d51c6e1f4a726c7d3071a064a725c3b502f9392608787d09c8f130404487d69c8b1f3c34d84d69c870e14413837e9c83094c3ef4e3f8c461b12707c40d0e2210143f5876d1c1d36363eb87d50ae6363271ecd3906ba0be271dc6890d26347271cc7d31c6f05a46c34e3596d234dc5b54e33872a38c63a487d29bab14c46ea4e2f840208ba716c32d0dee1f42715c6971c531c443c84e278d5e3472712c68d0d423472711c15f0ac61f42710c5a30fa5387e39f869f0c95387667a84a319e61f541008e1b8f521faa707c7c31c1e1e5270cc5251a41385e3e8810b021a306470acc871a3d384e0b287d09c231c4c1aa87e09c1f1a5c3f14e0d992632641c14e0b8e321c8c1918e09870620ec1be4e0799e63472702c6a91a39380e2888d209c031fac3cd86bb0f5137fe2ce858f0fb207dc3ea4dfd86a237ee0ae837a9bf310ac3e54df78fc61aa434586ca9beb18b43f14df38eaa1d443ea83af0fd537c616882cd0d8a37be31187e09bdb0e341ca87989bd71b1c3f14de989f613b46904de787a61dd43f54de5828e378e08b811d1a3d378607e83130221377e04a81bf029137763e7869d0d2e02846edc0530fc137662fd82450fbd375e1fc87ea9bab14cc08c8d211a76347a6e9c1970fa537461fb87ea9b9f1f5407b81b29b9b09543ef4dcb8fb205941154dc997ba2fb25fbcbf71681371e5fb8b3e9b8b2fdc59e4d2b9a5628e26e1cd2b146d37066958a349b7f34ac5194dbd9a5628c26aecd5d139d35466a889ba9b7735444dc4db99aa226da6dbcd51136936d66a889b2994332844cd4db3994226626d8cca1132d36be65089949b5b32844c94d5b9ab626226d5cd5b130d355e6ab896a9b53355c4b44d539aa625026d3cd53127d358e6b189269b4b358c4924bfb97f6245a6d1cbfb1229349e69389069b43349c4824d4f9a9e23da6accd5911c9367e6ac88e29a4b34944694d9d9a4a2342691cd231151366e69188a69a97352c44b4d999a9622526cbcbdf110136563ee860c9b271f742fa4d918fca0ec26c7c7db048136363f2817a9b171f6c0064d898fc61b143638ce710e234726c3c19b0fa5361600f87ca9b0715946c083a30fa936062b2856f1aff)) (q (ReplayFast.packedGroup 6 0x37026dfca1f1b7d36f650e8dbe9b4336846de4f67943236f26d0ca1b1b4228027e4ca051b4336844f54f6593de36866d089d49cd727646d0cda1138536de6d089c69b7726a46dd4db9934e36e27b1cf631b6d36d64d18db69b4336846da4f639b4226926d9c9851b653d1e4c18db29b6326046d84daf92fe36c2692cd251b5d36b64bd8dae9b4336846d64d2592fa36866d0895e994336844b14d539aa632826d3cda7194136864a78da11275348e6918d249b932f646e44d4997b637226cdc87d1b353cf679e8d491e8d3d867b08f631cd62e247b24fcb9f963f227b4cf691ecd3f2e7e58e689ed33da471a4fcb9f962d9a7b4cf6916c93f2e7e58e709ed33da47364fcb969e3f2a7b4cb4d1ed13f467e88fc49fa73f4c7e64fd59faa3f3a7f1cfe31fc13f967f28f6a9a5734ac7e34dc39b863f726e0cdc11fbd36fe6df8fea9b7b36f47b64db5934236d26d6c9791b59353e6a78d629b4336846d24d4f9a9e2fea6d0cda11b45353e6a78d269b43368447a8d9f117636726cdcd9b1b2e224a768ced11ebd42167d487de9e973d2c3f44e539ca61f3a777c5251ddd3a766fb8e9c9cf339e46bd4e5f8f92397a6efc8191bbd3efe7df87d09f2b074c7ca4fa5890e3e92841cf5b0fa5376e3838dda9dc33b843e94e1f9a66387a6bccd790fa53a8675087d8a10316943ec4de19bc21f426c2c3c30fd1363e63b8d8e9d873b0c3f44e739ce6361283fcd37057d34b6696827aa0fb073c3eb507b83921f5a83cc1c50fad41de1fa87eaa0eb17143eb50738bc21f62694cd2909bd41c62de87d6a0df16fc3eb506d84de1f82835c3c30fd141a63d287eaa0cf1e8c3f5506589b21f3a831c01d0f95418600c87caa0bf04443e8505d82161f4282dc7690fd141662e187d6a0af16243ea505589aa1f3a829c6cd0fc5414636487e2a09f1b3c3f1504d8d961f8a6c8cdf31b21412e30c87e0a09334c427550479a6a1962822c1c70fad410e1fd87eaa083182c3ef503f9a721b6a81ec4250f9540ee0ca87d2a073089c3ec5037845a1f6281ac22b0fb140ce1e387e8a0630f2c3f4502f844a1f62816c2290fb140ae26b87cea053134c3e75027885a1f2a812c4290f95408e25a87cca043161c3e9501f8a421f4280ec0a30f9d406e13687e0a03309cc3f0501784e21f8280ac09f0f9d404e36287e2a023005c3e5500f8c121f7a806c6070fbd344630287de9a333464688500b8f9e1a6c26c4dd582423752804c161069e04fa803c16f0ae61f52662c7d7198a331c2e150058fc61a6c362500383c6039409f5001828604fc08e811718e2347a7ffc4410f993ff630b87e09bcf3b446f387d69ff71efc3a087909ff334cc3254c5983ee08043eb876d0fd5314e6298c591e113fde0fb82010fae35ac3f54ecd8e361c743f74f938fd2100c1d18fb09a2334447c94df39be63b327fac7d10646042a7f9c59f0fa53fc63a187bf1add3fbe3e28d6e9fdb15947644d239a4622f27b6cf6d147d3fae7b68a409fd32a145434fe7950a2a227f2caa115453f8e5508aa49ed73dac5584fe19ed62aca7efcf6d14853f767b68a449fb72a145454fd9950a2a327ebca85151d3f565508aa69fa72a845544fd195422aaa7e7cf6b15693f367b58ab69ed33da45aa4fcb9ed22d5a7b3cf6716e93f267b38b769ecb3d945c74f639ec62e6a7b0cf6117413f1e7b68a469f8b3dac55c4f5d9eba2f326a8cd5113993d1e7a38bba9e7b3cf45e04d5d9aba27927e1c55d0abe0dea7e0c52f0a4e34827dfc31301ee04427dec0cd01be347a619c37b070609fc61987ec9be70e946f987e89f77165c3f44fb99aaa014c02587e10f96179c34b86169bb71c243828ddb027d3ede20c84150fdd3ed6029835f027d3bf677e81ca9f671f4c0378dd29f630f243f44faf8a0e13d46904fad8fc63eae33687cc9f5319bc3f14f8d9f1a216c3e64fa781ba1f2a7d2c7d31ac212147be81929f4735a47d0cd5500a6134a7cfcd111a413e7610087ea9f37355422b8f810f9535f66be87d49f330e9c1e64e538fc61b2426984d719fe394a7cbc7d10216037c70b4f9583ee08aa7c9ccc51a413e4625f8e549f1f197c71d4f8d87be0f743f482a906420f0a7c5ccb31ca93e2665a8cb91ca93e1e2ca87d49c9b393460e8dd29f0b16543e84f8380ce346a7c0c6251db208d43f04f7f897212fc68e4f7b82e23dea7bec0e50f953dee0678f009ef3109c3e54f778406176c3ea4f758fd20cac1e14f7389fa13dc7304f718d2e1ecc3ca4f6f84ae097c3f64d99887a11043e880d51b3136ae2ca87cc9ab7189c3128e809c5b1bc471687d11b33056c0854d4b810a346a650c94b12a535766ae8d519aa232844cf89aa9a47348c6a58d9710fe21f46cc888f0ff22242650cca11ab636a44ae895b1b5625d440d89769edb28ec7118a3c9ed73dac3eb8f6d0fb22abc0fd8aac9ed73dac3f58aaf0bb22ab27b6caaf1dee2ab27b5caaf1dea2ab27b4cb511a662d4a7b3cf670fc21f8c34b8b729ecf3d9c3e78b73059e2dc27b3cb730d4e2dc27b2cb8b1a722e327b1cb991e4e2e5a7b0cb9d1a7a2e7a7aecbc917963d747afc7730fad3d765e58ed117913d1e5db8f470fd238cc5dc4f47976e1d0c5dc4f3d977a2efc79e8ecd9d9a1faa79ecf3d1e8e1fa27adc169032d3d6668f8e57061e0df27abc47b1a393d5656d85e915b9) (q (ReplayFast.packedGroup 6 0x343c70d517393a635c44e851718fb2103c0b0902ea2df380c3ea516d8b161f428b5caf5160d31f663e91699932347a756cead1036029a80ec6031ff13b2e7658809203934a63598d289de3458434b869b1de21f828b3c2c30592346a7cfccc51f3d45966aa9028a2c733ec3558b1916f2367289acb1904c62c5a896c1231e013b9e2618ee69a331db43cb4f778fd63ddc3eb8d19225a44d27fec7e10c463ff28b0c69d0fc5457e0259002a28b45143f44edb8fb2059476d4ee79dce12ec8aecd351a39456e433905aa2b30c9c74350f5864e43d282ac7cb08ae44dc82a8edf197634742f58ff8a2af010c02487eca2ab010402387ec986f1f8413f8c3707020d8c1b58fbd21a631dc73051538eda1e628a8cb790d6a2dea80bc381212a4062648cc91202d453e62c8798a29b3ac43e5514b8686347a8a4d02b0a7a41c28a3ce051c354516430905aa2871f6481b882f20594506380870f1a4144fe3a5905a9f733ddc3f551318a3644c268cc7eb0faa1d3c3eb876d0ae63c8c70d8e5520b2381c68c9056986f1f8413f8381186e40626f7cdef1f7144f6793905ea2772c641308b16a27317b4688513788fe124c68e513598b2445c8918d6ca25b1fac25c912d1efd44ce8968d1c9c0f33fc70351318a3234827fec5e71ff944be35287e0a25b38143a68e1aa2571f8c311866b202543ce3f190f30cba3472894c76d0f2d449e1ae87e0a24b05bc0b49070a24705bc0b48e54a2433b342ea8f20a23f347c88ecc972035446e1a48d1e9da71f3c68e8f7f08fe3b4a88cc6970fc1445e62c8796a22b1fac0fc87d6a22710143f5511186d60d8c68f510f8f3e4132886c1f70fad442e7bf87d71a3a05a425d8ebea213130c25d8d1ca20f1f5c0b881171e6d44161a987e0a1ff43fc3ec510395b608dc56e510193fe047c4fe50ff82c23b6e20290349e5314347944d819b023b6c3eb50fd890e1f3a87dc5cb1e0e1f5c1068d7e982b08cc72c4d7d9afa3b145fa8c150fd943e629985311a413a1674280e90fa543de33887e2a1eb0a041c050f38fc6381466050f18f9e115c877c48520513a963f18e05209931267208c491d4941de3f58ef520ed3f064ff8fc113f943b623d848d1c0a1f8a875cfff087a39fa874c3270fbd39e67ff80cd01ba037c3e58efb087a39e2873c8b71ffe22e2872ca491e92292a871cbab1abe2ea2660ccc10fc543864e980f913a138163568e04a1bf01dc0398d1aa1bb34c474c50db9906347a86cc95d0106256a86bcec519163942660d04d10d637aa75cceb90fc1330e6618cc120b1381e65a8e06a1ab1f5c8039058a1a7361c82f8c211c29428e6aa90a2a1a31f7c21f85e71a21433637490cca19f05ac6c350cd8dd63482865cd6100d63c92864cf57085d431e0b58f009eaf12347ab50c5861a0c5c68f50c387523b02856cb79215a2dea860cbab1d322ea285fcefb0fa942f6690856b0a4a416285dc0d5027d42e62f68f78a15b1ae485650b798a2394285ac31f062a347a859c7d102ba051c850905ea1633a7c78750af80561fb2856c6b71a3942ae3eb8dd520b142a66208d1a9b2f125c68e4d9d95fe2bec6ce8d96a14f12843f750a5a13e1f526cbcb0f16162c8458e8feb1fbe2d245a38d971ac62e147b0509fa13e1f42851c54d027d428660f8d1f061e321c1c14c85990a347a84fcefb20bd427601687ca9fff00bc7ff87caa1370c9c82e50998fb2103481750979bd633c46c45095992e385a6a7c2a90ce61fa2747ce8f1a4b0a1c3ef4ca18fc21a5c3138ffc9ec738341a281469cd72b7c5794d4195be2bda7f2cfe51a813f9e52e8fe69fd329747f44da19b4229327b3cf67149936de4f68a029ecb27b45044db5938a275a6d6cdad1b6936866d08fc99f923d946db8e6a9ca73b947294db79b6e3d8c6508d249f2b3e543ec4d239a46353a6d3cd231b4d354e6918d529ed3348c7b44da19a4636827e4cd231f913d966918f649cd7348c7354db79a4636da7b1cd231ec534966918d249943348c65050938eee183a848c7770bed423e10a83b6a11b0b6c046508b86ea0a2a844c3750069421e1ba800e9ebf0ed41d94d57876a0ab26a9cd531aad3da66a989649b4f369c7b44d4f9a9e25827b4cd4f12cd32866a78ca09ebb3d745e84f3d975a3cf27b0cf61174d3f2e7e58f689b2f3f2c5bf4bf7964e2fda7b6cb271ed936765928f6c9b3f2c045894d2796022c5269fcd3f15d93f4669f8aea9fbb3f745754fd79fae3f427e7cfcf1fa1368e52a8a6a97f7295c5364d2b942634aa7a3ca151a5539c650a8e709abb35744fd4db39aba27e26d4cda91b65355e6ab8f469a9f353c4a84da597a62f5a6cdc8911b353da67b48b809ac73da45be4d4f9a9e24f26a9cd4f1aa53d765e38f5c9e7b2ec479e4f61970e3d827e5cb4b1f952fde59b8bf69edb2cd45fb4dc79666371a7f5cb311b8d37165978dc49fbf2cb46e24d3f959a34fa7eecacb1a7d351e5648d469f8f2b1c6a34d45958a35127b5cac31a89350e5608d429a832afc6a04fd1953e3f427e9ca9d1fa53f5654d8fd49fc32a647ea4fe3952e3f8a7f2ca951fc93f5e5418fd69f9f2a047eb4fd994fe3f627e6ca7d1fb13f6e53d8fda9f8b29e47ed4fe794ee3f9a736ca751fcd3fa65398fe89a5728a46954e71945634aa6e1ca271b8538d65128dc29b83288c6e04e699442) (ReplayFast.packedGroup 6 0x3ee486a51d1a3a215943e951e78196036468f51838bc63fe2685c32306f543f60f381ed21fa1f4a681c68f1b531dc43ca4d4d83a63be26aecd610b0a45da803c175200e1f5a6d9cd511b6627a44f38d5d13a220944e94d53a1ce354c4bb89751a9a36a28c5cb2923162caa904cb6124121f7c5b18d4f0fc548265b08fa916c547265d28e11174535466a8917d937e3a144e050e78f9a22e445b90e708921f426aec9e11ab936a67b48da8a207440c8be87dea3af079476f91d702c208ba8ebd20303ca475c7088edf23921c443f087810f9a48246818f271a161f440b2918306f6479c14287e30d2637ac68685930fa934367dc820103ee34343f58cbf0fad342e0f291c90f9a16948b84d0d9a1a342c75451c99dbe1f340f291c90fd13b7e3e692091a06480c8eb81e5081e10147dd87e90fc61f543c08edf0b52450a76fc6930fd63ee40fb87d71dbe34343a68e191eee38ea76fc7d70fd63b7c7905209a4061c443f091d70f0245843e6920903ca384c0b281670fa216942ca88511ae61f547dc8f9f03ee407c27c85390f9641bc035804d1d59384e38887e10f021c3c7098e11205e08bc8f391eb0bbe164c19191590faa0dec1c187df1c5e07dc6fa87eb0fae1f8c6f586930d621acc7028f770a4614942948e191d323aa4689900d088a10e43f74e138fd247268e485ab1c25482690191d703ca103c41784050fd21f8c3f5878b0f021f347dd86710faa416c2d4874d0e9640dc71d91411f7207dc3eb85251eed481e7c49022a40b417c4028d7a9bbb02142638d1b1a6a38ea901c16123ae07943e69203205e0d5c43687e100a604fc06a85a50fa1480e1ab816123ae079420792030fd21f8c6ee8095027e03542d587d0a4073bc43f15201906e40c28ebc16123ad3dce3f58d1f1abe325464c8ea71e423c1c79b4c85870a41b47208c9719093bce27c8ef31ee547fe56d823b15b947f611c91fb81da396277ecefd0fad47e662c87d4a3ef404c3088ff8a3eb06ec1f451f381be305618f8c14a3e3409c7928cb719d238128f6c06b1cc13df6029843d1efa111c3ef843d23d947be6058ec4a3db1f2c0358449087a47a63e582352021433e06790cea3c73b3c418901aa04b40946588f24a3af1f348eb91e303ca40bc0f291cd0b4a1f428f1d1e323ae1f340f287150e221f848f391e9205e47ac19191dea3d716943e851e98f9a475c0f291c90fd1479e8f387e90fc619b474387dea3cf19c43f151e3a3ae07948f1822ea3cb033c8b4cf2d22d20dfa8e5cbf10fd9478e3e691d706ae478c0f291cb22e1478e3e691d703ca47243f451e186fe20d41c151df9d1e0dea8eec6750cda41ac8edc3210fbd472e0f285a50b261f443ea80d5064607f40ff813f20be0dec1c18045007e03d48e551c98b5240ba8ebc1e523ae47348e44ecb9b9e3ef28e4d1c9081e1fa28ecc95d098e256a8e4c7cd0b561f428ebc40d081e10143f487e323ae47248ec4edf9c36342c65fce051c323dda8e4c7110fc21c3c70887eb0f9a07942d185a90b56165c81b87d51f7231640fb87970e861cfc3ae8ea91c3638148e48cbf1eee3584035853d1dbd3dde8378cbd20b13b7e76f8f01033e05bc6bd90591ffe14e48134edf81c2037c76f90dd21ea1f7a65fccbb197e39528e4cc590f2e1cfc3a181f71f7207946b691c91eee3b2a8ecd1d7081e1f343f1840d1c2207948af80d5027e014c3f087cb01aa1fa433881e50b4616a42d58597206e1f548ec87430ec23c04868819f064e417a8ecc7e90b2e445c3ea50d18fbe188c86851d7881e1fa43e685ab0fa147568488d92a3a72d143138b42a3a3401c2b28d86a39f014c0a551cd81aa376a8e5cc350fd947263f587970e821cfc6b691c32106448c82c87d7098e461470c51c78e9638628e2c0cd219d3ed606a8fb4a2df3ef46418d7e9f3f1c3c3808f9f22dd470e0b7857f1ba53e7e7dc87011f3d3ee677a8fb8a38308dc3ef51bf875235fa747c7e31d1e404a777c7eb0fae41bc72a8e190e463bba827c7e30c3e1ac482751bd8fa214d470c85290a46407c28a87eea3771f5c3e78ea5097241946599148a2f30c748bc51278f9e12448148d5508b204fc8938eaea3730d2408e8142a2eb1f4c06d9174a2970df41bf830d229546de0678e56a3231f2c6b09190a36b045c0678148a3671f8c8288869209946be3f583911cae46ba8d8c0d31b0d46be6eb83b90709443688687d4a35b40a4657902aa3571f3c22b8eb1205233fc89b51a990ba40828d3d029205632bc67f8eb2a34b3cb41bf831722d1468e3e78457092240a28d0c37b06fa0d3c1a290daa33f16dc8104ced9c0a3a943928ceca1870c448614ced99da3c42863c0cf218d46761cf8ec09cbb1f642078e5ca3370a041a9837a99c344a46708f7e9d0f0c847434f9f98b207dc7cf518d8fc62e0c8c65199968a37d45a150dda1ba357a8cbc11d1e6d4656578883315dd464e56d823f15b946460728e60a05b07dc816518f9492401c5254d1592ba13044ad4cc585aa0b4c68d4f9f9f3e33147548d151a4146368a88d9ca3172c6441c8b16a3130c6c68f51879c0a41428c2ce051a1d460e3ec815b081e40ba8c0c7d301ba39828bfc7e108ba3ff28becadb0bda2b728bdcb19162e099412d87eca2f30c4c68f51778fa60354730517590c64082687cd0f1e1d42f685e87d69a1f)))) (q (q (ReplayFast.packedGroup 6 0x3b745ff8ecea41f483c3e6511d8e221f843f182810fbe19ac3df82850f9e1a6c8094bf98e221f843f182810fbe1fa433587bf0fa20a149088bf9223a1f4c73c90e30f16404a871c7110fc21f8c14087df0fd219ac3df82851c0e40143e74e078f961c1c38887e10fc60a043ef87e90cd61efc142870f0e0207948eb90131bd61f34349843f226a1fac70290ed204632dc813853d1c0e1ba489f513584023b6a73cc5a90f9946163f1869b202544763f485a30f992fe63e880dd0f9a483e6bb87d2a1cb292452590e50ade1f5a6bac7110fc21f8c3f487bf05021f7c33582850f02404a8e3c7110fc21f8c14087df0fa20c8c3f4866b0f7e0ddc793828502ca471c80287cea2b7456c3f451c78e221f843f182810fbe1fa433587bf050a1c3c8098deb0f9a1e2c3c0905b0b52165c678923b0faa38ec7dc820103ee3ddc3f591c70fad48263e88d0b0fd248247938d7520b61f543a58169241e4492904c7d11a161fa405980b102ca07943f0905d20be0e045f88fbb18621f5489285390a7a48242d18c3717f2455488e8efa99eb45843f186930f6602cc05887d102ca07943f08e051c7637ac1428d0b0fd21d347dd905b0faa3c9c0b5837b0702101478885a31abe33d46b08bf899eb1f443f08deb050a342c69a80b3016205940f2902310b233d43ea816b02da416c793905f06f60e042028f111abe2fe41b9806f012e3b8c68d825f20352fe682f87d11cc230dc7718c7717f1342e0b2840f1a153a0e3d981650b02166c2d1857d20461fa42078f951b963ee41008e831f124612904c7e30fc2358403580972196408c3e59027196e38146f582851dae17b48e04e91a2c21f8c3d987d102ca3fd482e87e91e4e0c9c33885a90b46165c82d87d50e9a1d2c71d8d21196a3a4429292090fad3a463ef81e5224a361c7808d6100d6025c7038d8f1bea3b5a65accb5195e408a663c7b30fa205940f287110fc21c3c7ff8ff51af641743f48f27064e19c46bb8d750fbe1f5421f87cb00d601348f68e631b0e4044621905b02da05a40cf85a90e961f5c91d8e190eda103489287971bba458434d8edc9f8334847e087e30f6637ac0588b451a92381c42887d102ca3ffc66390491fea41743f48f270b52168c2cb905b0faa1e8482c920982d248247ca50498fa23ffc69887e101c2037406f87cb087e106c3ef904905020c9c87a8e7f1c2e4254888836501f6351e8aa901a998f267c6a992251aa221444f489f5141e252c25889391b4e36bc6dc922713be27cc5058dc31ce21f447ff81651a6207943f08bcf200e15f466385770aea32f45248a5b13a61f5c54987d514e225746d18a5313b607dc6918fcf14ce27c46d68fcd140e36d47e98dc11b6e29446df8a63149e3f1452f8fe11cda351c7f18d3f1a8a2ba474887e9178616a455e8f951db6350c6d28ae51eba2bfc69392091cf244d487152098fa205940f28ef91b0e41740358097064e0ddc6c78ed6a1c72ebc59587e101ba037c3e590e3220610fc79e8ae1160a4822748c7d703ee1f447ff8165081e0c8c7fa8e910706037c73c8e15192a3cda6f4c7d303ca1f440b280dd1b0e05a40dc87d51c9e164c3f4840f2475381e3f18e8d0d261ecc6f58e050f9a2074690902310b2381c24d8cb719721f540fb8de90fa235c427984f109de1f2c3e9806b1c6d35c63ea9021209205a407c8e509bd31f546908de9204241240b48d711ca1381e3eb87e31d1a1ecc3b686931bd638147038cb920e149363d98fb918b207dc70e87d71ad63e2471d524b875240c2741cfb918b207dc85e8e830fad492610092478f661faa922c7bf0fc5490e191906a9ccf2ebc7338f3ca4831bb43a2903ea47f2bc42fd8aeea47b316491dd035103a40e27a6c49b1e9948e66f98f02a46f07dc1175235897212fc7765233a42e0e343c84d0383ca074c3e78d030fad3d362538f4d21bd48c68c087caa45f17242e587d5245b0e8c3f54f33868e3cca60cc7d50fd20e8c60c90310722395a915c34d062e0dea914c4850f9d30663ea816b1b0e30646bf4dbb86fa0dec1a68e56a3cb050c07391e49a5738441bd4fc99c4a40aa769cc1f1c2939be73787cf226e3b4c34a9028a2fb156c19187d0a31b1c1c3de8e9f0e7a454a911c149244604fa8e4c7d301ca47b2904d209239246326ced1c9241236728b1d2092392458a873d0e722fa3f226d9cdb31a553d1e6d98f469ce336cc7384d23a1ce348a6d3d0e71b4d354e6a98dba9ed3439c7b44fcba4123f2a6dad17d1b693d868e48f609ac748246b14da1a1ce45f46d05227a2fa2722912d17d139535466a889e2a3db47b43e952239926309468f52218b561f32779cef309ee1f4a8d2c35300a6050c75580cf2349487e2bd85b70f2d46968d2837aa43b16543e64ffd8fc211647fe521b8552421271fc7e30d2e38fa90cc7070e1204fa90bc743072a1fa27d5d09b1f5548563e891591f573eac3ef52138cbe1f32908c50501c61f2a86dcc9521b5483e70c87d6a41b35840359064a29b1f8464c8c95192e074480d906d22c2024c11a914ca4171f3c7bf90649a271f8c3119052a1371f44016909a9d3314a429187eea3d73c9c39c91de9d5b16ac3e651398fbe110c89c4e15993238526b9c7d3071a3c02709cd5508be04fa874c62321d2356a65fd1370f9534361b4830f070543563ec90351b0e) (q (ReplayFast.packedGroup 6 0x1f3423d841d207b32dc8114cbb8f9a1f2c23d8d2f0fc21f443ef90f50e8647cc8ac884b0fd6437465d903d196e105c20990230eba165c21d8f210faa1fbc6679124a07b1f443ef83270fc2409c81e8fff046e31248b3901699771f343e5847b0fbe1f8465a8cbb087640f4318823723aa18ca8ddc7eb0fd21d0c8dd86710f9946ee75291bb209a337473c91ab0f95343e38387150fa2306468587e90e821f4c39f87430f1605943358d0f0fd610146868e4306f60d8418c8f591f7a455482781d30fae42e43ea82011df605ac6bd8e5120763ffc6b087cd2416129c81150b98fd2165c3e6504f8e821f4c3a18f0102d61f342cb87d4a2ab1d043e9874303ca3c043e6816b0b2e1f52687c7070e2a1f4460c8d0b0fd219ac3a087d30e7e1d0c3c5877d0e22343c8eb81e522aa413c8d98ea50f9a18ac35991ed0f9610fc23d9023196a165c24b8cb70faa32e485c87d71d3241c285cc7cd0f9610fc3e981e52106353404c8097242242e476b51ed8fa603748f64d0f8e0e1c543e88c191a161fa433587410e7e1d0c3c5877d1a1e39e48dd51c78d5a1d3478887af1cae0d841f983ef0ba6471c3ea4e798fa61f4406e87e91a9a1f542cb87cc9a1f1c1c38a87d11832342c3f4878b0f96343c35691aa9a1f19ac82652159cae471e77d816b1afd306660c87d5238e103c7dd87cca38f30643ea91c70fa616343e651c78e0e1c443f082810fbe1f8c8e387150fa205941c192150f921efc3d987eb1a1e0d8468687e918321f547cb8fbd1ffe417c73c83ed20620e4472b8c2117f207943e691031b0e3584850c8592045440e3e6858d0fa9464e8c991030f952fe63e8870702ca1c548e383830e221f843f192150f661fac1b087bf0fd234347de905f0e1e2cac60c87d514de1c045fc87c90f0e1e245e78bc51b923d047ae8e67050239e41f69031072242844fe8e57184607e43eb918f07e22de4141836f1f2e2fc4102917b15222af44cf8b8316060a145a289e90f9e34543e68d53244a35444fa89dd13e628445058dc314a625d47b48daf1b72489c4ed89f1140e37045288a691f9a3f4c7388bfb1f9e3f1c69f90f11e5e252c3e58d9b2326439c6d08ae71b7e367c5278a6514c23f147368fe11fc63dac6a18ae315c2367273cc7d103c6372a741c0691a353d865c28f609a1f19b43e64e1783a61f5a90ad21518321f547dd87cc98f33fd463c8e1697f3274c89889d09bd31fac3b691469aeb0b341f452158e2a1c1c8e387d102ca0e0c60c87d50e221f843f182810fbe0a1490a87cf1aea404c34987810d1237a47dc8bf91a1e07943e68fa71e2a408c6b085810b2e374c7309031183a037c1f68d5f1ab137a63e88c19242a1f3c0b287d52476164c3e64d0f8e0e1c443f087e3050a1f4414087df238e306490a87cf1aea404c344878122c21a4c6f587d502ca1c547dc8bf903ca0e443e68fa71e2a408c6b085811a1e1fac70290ed196a32cc3e58e551bd23b72687c3830fa234341b08fbd21a52fe63e98c190faa16343e64d758fc619b43e652158e2a1c1c3e881650e221f843f182850d3648548094c198e221f843f182810fbe0a1460c87cf0d3635d4809866d0f993e761f38e330f2d44767d4866b1d8135d638387110fc21f8c60c87cf0d361c548e387d102ca35d420782810fbe0a0c3c287c90f7e1ecc3f583a3040244748188ec120721f4c7d48c3f0f9a163424390290a9640847648c11189a02d41558d579aae02da60ccd75081e1f443f1816518321f243d98f9d247530663e88d75081e1c443f082810fbe0a1460c877d0f1638cc5fc87d30e82490c7d4901298331c443f082810fbe0a1460c87811f5a404a60cc7e317f230640eb81ed0f2e1f446ba840f103a0594380870f0d26343c81c87d30b361f32687c7d70fa63ee410090bd0fd6343c702856d1eee395429c8caf204130665fc87d30fa235d420787110fc21f8c14087df050a3eb460c90131bd61f346e591350d263ee40fb87eb1c0a1f5c23e856d1eee14e48104c198fa6166c3e64bf98e2a1c1c8e387d102ca35d420783830e221f843f182810fbe0a1438781e523ae3eb48098deb0f9a1a4c7d38bf9183232d488e87eb1d0639e410f85930bbe448c90780dd01be03343e58d5f21da3564811849b1d89483e3e687d120be3efc90783911ee6361c7628d6117ff126c8114e79996a103c0b28dcb1f2a3ee47c48e551966408a7b9c0ef1be6069c7b98dcaa41f40c40d28f00a23b0e0c3e883a31a1a0d848188fbd0722427a60cc6930f9a1f4471d8e0519e61fac81182011db6358442b859318312fe63e881650fbe1f347d38bf91c7633bc3b2900c97f31f342078165196a16a46e591351f2a3ee47774fa78fa23ffc21f8fa71fe935d63e891c70e0e1c443f087e305021f7c141828504fe059438a870f0e021fa43df866b1aea2fe482e905f1ffe447490787cb009a1f3473c81e523ae01ac80280b1202637ac7719161202a01fc03e8bff0fae3b3c11f8d11201e1ba48668cef1c3238ec703c57720e139e66bb87d2a41f1c443f082850fd21f8c14087df0cd6455490787e90b521f328aac7e30f7e1e2c809520f8e0e07a489a87eb01e62fc438887e10fc60a043ef87e90cd61efc141828504fe1c543809005241e475c05890131dc645548b08e791c0e13c48a090cd227d39e63f08013002a) (ReplayFast.packedGroup 6 0x371c6e29198a3df303c8f74fa7888e3e9a888c343069a3ef468f816b224946667339199168e3f2a7c5ccaf1f15352e03d8d4a9a8f371c7e58b471b8b3f7c6e2918b1635409e4158552a24b3c0440a903a996f1f5c3b69058a4371fa490d906a9bf70d4c6fd5243a4861fa26aed2171ab9302e6058d1aa4231a9c77252098d361e5267ac15b205d343e68787ce99331ed48a94c4ba0d6312c81851d78e0e475a719ce330e8240c27b0c7e30d364132748c69b0f9d343e34d9028998f331c6878e911ec21f8a61bcd1f061a0e7c8184e799b72489a8cec30d23393a4660c8e910fd608043ea85950f993a463d987e2998f30643e9859f0f9947ee11e91fa9d9731548364e15862e0e448184d779a2244e4887c23f0f953d860f18e5e9ac727fc29689fc9f972d247e58d631ec145668ac8af0a093122468e4edf9d1a1faa687c7e90f7e1f8a60cc7070e2a1f4460c8d0b0fd2343c3df87e2a2b317f45774d0f8fa21c1c38a8c191a16343c8ac87e3080a1fac20687e90f9a19c476f9049221e1c1c34d87cf23ae168c3e950498e0e456420287eb0e2a1f4460c8d0b0fd23b7c3a78df30fc61f343388d0f081a05943878711044208748878781209235fc6bb83810b461a6c3e780b122c21fa43e881651c2a3b2a6bbc70722b21f8c34d87cf0f021c543e88c191a1610143f5840d1a1e1c3c3808711020604246bb87d3198e3a42824c70722b21f8c687840d080a1fac38a87d11832342c3f487cd0ce23b7c887869b0f9e02c43a68e3b0f0245843a787d50e021c3c3a58d2102ca1c442bc8d770fa605a43eb8e1920e232d48248cc6a21f443c3cb4edf8e0e45643f187150fa2306468587e90f9a19c468784050fd610340b2870f0e021c4482d8fbb0b4616a479387d50fa60e0476f8221043a39e40588c370f2e45843498c990fae385467a92092422037482f52118f9a1f2c23d921099eb1c1c8ac87e31a1e103438887150fa2306468587e9080a1fac3388fbb20b63c9c0b283810b521f542d187d31dbe088410e8e79186e1e5c349870f1c0a3c4486e80df198e33d2908c7cb0f9a1f440b2920920be43ac9089023196a32dc892853d204d482605887d102ca0e043f08c87186203d49048363192e351a904c7d102ca0e043e68f971f7a3ffc65a92089c2b1a248b087d30faa1f3433887d10fc2385406e80df019a1f2c86e9111238e38ec7ab8bff1862040407a90951a8d2ffe3e690eb17fe394264cc7e30d3625dc34491610fa2342c3f487eb0ce23eec82d8f2702ca0e043ea8e79186e168c3e981691d96385406e80df19321f2c86e91c71e223c8471d8f570d7a16cc2d78fc11a761ba47de87df192a453404881d09c2b1f4482f8f011b0e025c80d8ed7192e31dc77d4ecb8fa61f543e887e11d96417c7808d8701de01ac047809720fa3b5c70a82331b1d3b2e06f80cd19323cdc64a90db1d95326606680df193238548b74c378166168c3e987d50fa20594768876d0fae05a479b8ebf185a3264047809300fa393c61b8fbd190635f273cc7e90b461f4c3f186710fa205943e7869b0f2e43c474691291da21f2c3eb80dd02d2393c73c909b1d7e3584622920d0fbe40747734edf880a1fac3f1840d1dbe1f3c34d91172252385c81b51598e0e1c543e88c191a161fa40b287110fc245643ef91bb0cd61f8a8ddd1bb0fa21c1c0b28c190e2a0dec18c8f270e221f848ac87df1c863cb46878d0b0fd21c3c380915b20b61f548a087d321ea1f5c88f8fb918b2085c1008eef0fd643743a6874b1e1e348470c8cff1a62330c7bb90591a3e34748038cc9192e32ec3f187cd0d261e5c1668f09203640643e58d550bda10fc8644cbb8fa61f3c35191291976415288fc1651a161fa41bd8f2722b6416c6f990f50fae1f4c18c8e43223e48ec81a87cf03ce48543f5874d0e961db48948d211c321a8c3478d1d1efe381a90ac7d506c2485288fcd0b0fd216a43e650f58fa61f547ca85a90f9945066bb87cca3771c1c3e8816518321c5468587e90e1e1c048dd91410fd61d2c3a787d521ea447c3e9859d207207dc62c90bca23f1c1c3e8816523761c5460c8d0b0fd245043f5874f0faa343c1bd87110fc245643ef87e30cd643d472183191e5a1c04387874b1a4234c468f8c970e9a43748eb87cf0d3648dc3eb876d1c3244a478790bd198641640f386a920aa401c65dc0dd1e120f94780523783a648da8a0d1bb1be61f44383816518321c541bd83191c86342c3f483611cae34c48a087530faa080477d90391afe05ac2ce87d2a3771f44383816518321c541bd8f270e221f848ac87df1a1e342c3f4905b0cd61f8a687cd0f0fc543d67dc85df2071343e38387150fa2306468587e90e821f4c39f87430f161df40b287110fc2343c3ef90f523e6456442591bb23ae079465d92051cc63c046438099012e308488f4cbb8e0e1c543e881650e221f8468787df22b243d442587eb1832342c3f487410fa61df43c5873f0e861c3c8dd91d70f9a19c482686b30d62404c75281e523da087465d8d6d0132025c80d8c971f7a320c2cb8dce99771f4406692110f9a1f2c23d87e10fbe43d43a191f322b2212c3f590dd064e32ec6aa853d08a2115431886332122333c6c98f791ffe43ac21b8f97212a38543f78c952036024c83d85d51eee3c8c7824d938fbe1f8411b8d92999f))) (q (ReplayFast.packedGroup 6 0x48a66aa8053245240a28b1cfbd213d3f6e3e486970f29490601687dea2e706943ea4d2588be40a26facdf51a493aae0298eaa9f071fa41958ec09f673ecc7c151e38cea1f8a649c7e11926327c8f14f5f9ebe084a67accf50fb136ee6dd8e5710760e0a7f3c1611d553f663f58e1b10f2419a913c7d102ca3fd26dccf891a3944c63f187c522613f5e25287d4a2631f8c34d8f0a9a7b34f48984f0b9e161f8a83bcde302913fee83e8c9d1d7d36ce79b8c5f20f93ce679c8d1ea3a72c148ca8b029cab39543eb524d9e2a49343ea4f438d121dac3ca4f918fae1dc47c8504b8fd21f441919031034e417a72ac76d0b9639527a2ce230fd2156c8be903119ff069482f4ffd8fa210fc22087df19f70cac82e50059bc63cda741c0711d053ede7db8f789d27079c749516f98ba406a749c16521313c7e1af87e0a38718941439168a1ab43543e95127a346449a8dec539237947ae8f590129aa335444fb52259aa227d26a9cd532449452e915914aa47b48f43ec4ddd80f637728eec67123b9488691087d09f3f3e7c60c517581aa45d28d3c6bb234d43ee2e790fa9c2b38543f4519d88024672681c1e71a05485e90b91c2a38b47143e94fb583e63ed289bc58d0fa5433e86787d2a18f431c3e94f7b9ef61f4a70ecfb91c3944d689a87d8a24b44943e9523ba4761f62902d2050fa135366a687d2a1473a1485151f78fc2335c66a8e8523ee1f4c06a80e50fa21f2c89b8f1f0f993a261ea83e89e3f1f2c22c8f1e9ab7188c3ef83211ab547de8fb87d91afa1f84744840d0fc61f640b08747092a1a8474990350faa31643ce916f1ff21844802516f8cce1f32744ce890fc547de3f08d7d19ae335474287e31d1247dc3e980d501ca1f443e58459226e17bc792843d0f9947de3f186a1092a1d1c3c887cd0cce47da78fc5ef1e3d3a263d987bf0fd61fa43ec8e5d04021f5474987d301aa1f442ca87cc9d273a1424a87470b16218c3e880d52041478638287909afb1f846be87e310461f4c8f087d90b361f328f0c6a110461f4c24a8e8503d607a40ea8ea320521f5c3a39021243e16dc3e287b30f261fac30a91e11ff2198c3ef4d7d8fc235f435288230fa63a4c3eb81d503be1f642cc8e8922dd3a4e35288230fa6337c66e84b91d2633ec0f487cb0fb2035c2cc87d09cd72c1c5848e6b160935f63f18d7d10461f4c7fe87e10d321f243e287b30fb21fac0f481d523c21f5c3ef8cff19b6482c24387cc99ff1a647598d129afb3ff43f086991afa18948284d7d9afa1f447fe87e10d3233fc8d987de99ff1a6441187d3025e04dc67f87e906424144313837b081e16643ec4cff904616843e94d7d8fc21a6441187d301ae1f2c74481e90fb2166c3e64ffd8fc21a6441187d3025e04dc70287eb1ffa1f7c6be8d1d19fe1f4406b80cb01b21f2c74481e90fb21f247a286251dc93d161938e5707020a1c7724cff8fd61a6467f88230fa61a648f085990fb1478641187d3025e04dc20281e923c23a247a24cff8c4a1f147724d7d9afa1a6441187d319fe33f467d87cb20961c143e29208a097208c3e9812f026e412c7a14cfb8922116426e504b880210143f487d90f821d043cb4f439e8647827fec7e10d32208c3e98ffd03d607d43ec8e890f96035c2cc87d09ffb1f84311869910461f4c7fe87cb0bce1164744904b03d233ec3ec8d1d0f923b927fecbcf1c0a1fac7fe87e10c463d547138b7923a6267c6a992251aa2208c3e990e514b204e450b812713fa36cc6d1812f026e3a1459480eb01ae03447a187d113ce27d45078e3514a6299c7fd90770f921efc36087d9157a1fa45e28b83080a07a40ea8dc923c20e0c4ba87d715223d04581830d1a2a3f5c7ae8d1f1ed23f747338d3d1b5e36e491389df13e6282c7348a5114c63f647e98fc715ce367c7f38d1d22e61c342f29240a2e72a444f387d11eaa43948b989db13e2281c6de8a4f14be3f6c7f08f6b15c6458c5708d431fc639b48b68a709fcf2c0c7aa8d53244a35444fa8a0f1c6a294c5338db31b463f5c7ee8f691b5e36e491389df13e6282c7348a5114c63f647e98fc715ce367c59487e119e633bc49c8af12082403457e85e5088e2c3c8b9894d1eda276c69189f11b5a281c6da8dbd1b6e293c7b38a5f1fce3f6c7f18fd51a8a350c5718ae11b8f2be457a8b0b160e2c8c6e350779c0a1fac34c9077080244ac3f450778fa23fec3118e271c0a1a641c190771dca347283bc7d10fd61a6467f8cfd0f2e1d043f4830d1a3e41dc1d1858b0fa941de3f5904320ee0f642bd8e549c4f1aac7134ffb9c0a1fac34c87050f8a3fec90487e91da233f42008d1d0d5e410c1d1858b0fa935f634c88230fa607ac0fa87d91d121f2c06b85990fa13a262488d3b88b240a27fec7e10d323ff469d8401080a1fa43ec87c1225534ee79388230fa604bc09b8e85070634ec7a187d10f96214c2488e889ffb1f8434c87310dea3ff48b7c7d1229b035c3e54f55a3263d543f04d3b82ba032c06c81371cf9446669591189f833abc639813e9e43455c0a250959aaa013c73787ca9f870dec7e190949ca338c41ef8ed10f3142560b387d8a2330dec71883e306a644643c84e31a42e38c25ffc59f0f99475e8eb9202a38f1fac77a8dd0a2ff1f8434b917ea333013c0a24dc59492401c5254e6b960646547354dc7963e) (q (ReplayFast.packedGroup 6 0x1a4468e4cf999f2103c92f4f159e2a39d292fc7cd24be16ac3f450e58fae2a4487c8fe321c933e63e6925f0b4a1f6291fd23f1cd939265d78f3c9a431bfc3868d20a0c3217c8394d8b8fa6039c1cb8e609cd71ed43d88e6a9ecf03947b34d2d85020d4c1c04cb18d2e40726cdc7d303de3982922c7d303de45da92fd25f0fb2103492251d9a3b2366a843c7d10fb2056c9128c8d833e48126f0c76d0f39491692f87d9081e4912614c65f1d493bc63e8815b20be308482e8bf1201e35843eb879122c213447788697016202cc3f08053202a052409f8fc1181e2ff46ee8ed318523f946f08c8d0fda1f546c685d302fe06047819087211a1d640458e3b1eae3dbc62d8cb11a5a362c1339060a48b497c3ec87e9248a39243e88cf9183210143f587cd238a497c3ec87d11c921f4c0f28d5ca38b1fa43f186711e861f4c3ec81e51ac21e643c891531c563eec76891610fae1f843ea91c503ee420c0b491431b0e3afc06e80df01221f2c23d8f5721da362469a874d1fd23bf4257905b187e310c8238f271922180468f8dd91b9933e692f87d90fd2491472487d303ca1f446b08d5d02b633e46e287e11dde1db43e687d71f763c743ea4cf9a4be1f6420287eaa4bf497c2048cf90fd639243e8925f0f9a39542c987d499f3100492f517b8fc22cac8bd8d6ca0d3357c8344ce78fae454c2a08cb69cab1ed43e98d6103de035478e91771aba361c3eb83931a7e401c783876d0fc239547868f8b00a613348b08ce719f2347480a8d351a9536be6d78e78a27744ec6b6525f8fd216a43e64db19b4e36c2659d0071e0e32da771c3771dc6417a657ccaf196641d28bfc7e10e2245fa92ecf2f0fc1451e3f58f8b228d392642b87cca47f36f452f4d479a8e48fc68e519787ae465a73fc7d11cfe2084724525b86ba0d2477d525983de473283bd1e720ed36a63448da89de307a477852578fd649567028e36a4a71f8c7028e3b236549466978ea4a49f103c3f44e378fd63c3c834876b0eb234726b8ce0907061f847088f2e9b1336246f54db19b5e36c44bb90e39a2a348a89fcdad1b6943363cb8c492099389e7138eb4a01f1a243b5879a9ee7056c91d520f8ed61e5a8f7cc5b23de346a891d031187e3b028aec7e11e4e43146bb8c9f1d9d350649b8f4d12713f961a4835d213d3fa63f18df5050237ac33687dea1cb36dc6a190e5209e3fa457d8fe51a813d566fa90529bd31fac3d98de8a3c7478c3388ec09a271f8c3368d129d7b012c75e4d41962235045868f5516462fdc6a350d99bc6052a6cdc95b1b3643648ae4da186421fa275ec15d1d79399e7338f40a3ff3dac8ea50f993fe43e44fe4f538fbe2c0c7a991fea1cf059491d4d9b92ba352c4ad51ff961647fa797c6971e5936f66de90b89a7f1ed43b68eee97f7350c827518f873e410a881c7d120be1fec7454bf99bc6347c1a281429b470e8c7194f67809604fa735c7e9081e1f627aacf551cd539e64cf8e789b5b267c6d64fd19eaa3f426a0cf551a813f767aa8fdca1cb43947b34e719ce243946d150b9a1ca293a827cf5515c135466a88a0e9aa7354c4ef51559aa228427acd0e514a146ae8728a52a3ab3d545714f059eaa2b9a8b5cd5313b948fe91f916aa40348047d850d992ba43647824c4999fa31227efd0511dca33f468e51d38cda19d47ba87dea30f461c3f14d9d9c32171a8c3c7b9230d3f2e1668edc9fd73b443cc8e110e0e35926b6cd6d15fe2bec5888b211fd62fdc7e58d9d168e474c7ef4de581aa379280bc32302ca103c1c14dcb8fb2103c6e55167874635fa771c27f05063b8a7d9cfb31ba542de85b8d7ea3ff2bd45838d469e3310046dd4d479ada351a8c9c053028537160f780d51d5548963ec815b206d351e58f8d469e8f1f5c03c8ebe9e571c1c3e292089ce335447388f2b0fae3d1c6b18a169e5735448808e709aa3354c6a889dd1e561f5491290e113cd3cae6a98d5113ba489479589e8a1cb43946e287d29eab3d543ef91931e321f82738ca0f1ce139d67a68e749b131f8c3568d889aa7267c6a94f199e3247fc3e54e679cce3d72624ccf11a39491e92387e29e0b13243eb519595fe2c3c5888b03232a2be2776ceed1c4a3472791c7e30cda38fa88ac7710ed644526c9cfad1c7d33266b08cc8a21f17b488750a98fa605a48544ccf8fa607c478d509186820d2c68f4dcf8fa6078c78d4d258f9e1a946924d6d968a37d45a150a983b63c6a602cc05215142f63ec83a30b261f52703cfb918b2386a68cc1eb03aa34643eb50559be61d3c76050c99a561e4270bc19d1c2e361a784ce31071a1e4265dcdf51a1533262438e60a3cb078c6fa816106a647947f34d3188b23c7a751cdf31e4e1d7c8184c9199223b5a6a2c7cf205235147514eef8f2e21b43cc4c6d990204fc6368eaea23f45e41c48e58a1eb112c3e64fdf95ea3f7c5868b1ca28305741b08382a05b40b43ec4f2d8f921e42721c7d903d245c26b7cc191add46ee3e786991a49385e1c687e90b461f328f4c65d0fc5427684e91e8a03b189480950f7a1ee1f3284cc7d902c242628c1cd5508be39da712ce25230544ae29690589a8b1a847bf4c0b9e6e3afc76983fd18b6313c6054fd58fa23bec9024ef5841a3bd43ea85db0fd533ee3e8802d19f5458e8b187d09a7b34f479a516d8fd638ec3a686ad1e21) (ReplayFast.packedGroup 6 0xc8c826901323be37d41be8c8f1f2e3ffc85090ed0f96460406e839121a5457e8af87e90fa216ac3e64e1f8fc2330602991e4a2bf1f4c71a87d90fa21f5c0ee8e5d03ee1f542ca87cc9a7f0a9471f87dea10b37d480951a1a3423b026a7cd4f2109366e3e980e70722366a771c6972025447e6f18f129eb30d0c7434e358f9a16943e84dc3870a04cc1be5155a2aa370a6a8cd511c6946ae8aa8e349aa7354c4f9516ba2d627ca6e1cdc3235538d671a91aa9b8337047ac4e699cd23d628aec32122b9444688887d29b47100c6d14fb39f661f4a712ccd51c493196632911e9dfb3bf43e84bf797ee1f4a873d0e70fb13dce7b987d89f973f2c3e74e078402381a7fec43d1ff9488601692209c9f37d41445061a0c21f6278bc40f1f75480690087e89d273a4c3ec519da33a1fa28f0c6a523c131de3e68c771e2e164c3ea52258fa6035403783931b353c5632f86671a393c5e63b85a51e2e10043f587d11e2e31dc78a87d31cd648947278e230fc63b8c3eb8d3f0eda1f843cc85491b89393e3f18f171cd631dc72787eb244a363c3eb8ee38fa61f4406a81ef1df20e441de8f151cd605747df909f1bc60d148e781471c561f826c7c5cb20e548962048f1798ee16a43f44e4f8f9a103c63b85a90fd1450e2ca87d498ef1f6463b84050fd533e62d587e898ef31dc3ec87cd0b56103c3f44c778fb2103c3f487d90fa63c5473587cd0b2e216c3ea840d0fc631dc67c91430d2e1e428a1c7d9081a1fa42cb87d50fa2056c3e980d51e2a07bc73587e100a60d4c0a59153229e1f5c8a18e4f1e2e046c0588099244a363c7718ed6a44b1f643e8815b0fa603549124cf98fc61f343e8815b01aa07bc7358cf91c22306409f915f1b8a35543e587e11e46330434b8e1f0fbe381474683270c22366481e8df898ef1f6420687d30fa203540f791c9248a449463b87cb18323f5263bc7d30fa2035478a81ef1cd63be48a987d6a44b48142cb87d501ee03d407987d902b61f4c06a8f1503de39ac3f0805324b6052c8a9914f0fae4894727811b1bc602c4059809918ee1fb413e8ed6a32b2c3c8ca8b0499271f840298c93239d36fe6df90b89e2b1f3478a85a51cb53c5678a87e9081e1f62858ce0521613c563e685ab1cb71f3472d87d90b263c52782c5711a393f1e7e38f049e2b1f440ae8f151b2e10043f54d978fa61f440f78e3101aa365c72d87d51df23c6c6848f150f9a3efc91187e10ec61f648038e6b1e0e1f5c3b687d11c621f8c7ed8f231c2234143ef8147065648147fa90ab1cb2069412390329e2b396c3ec87cd0b521fa2684c4091cb61f643e685a90fd1396e72d840f1a11396e72d84050fd5421e7ff90229cb7103c72d522380a604fc1ae92229cb71f8c3e887d301aa38c40f787d51df2365c3e68d9b00de449420687e90e7e1cf4735815b240619c472d4fd58fa2056c06a81ef1b8a1f847ea9143210e067c89e90d09fab1f440ad8e6b012e364c804813f0fbe0d147ea4e5b8fae1db480387d102b61f3406a81ef1cd633e46d48f710fc2014c0a4813f06ba496c91190ab1cb6417c7dc8fff18fe3c5481152039c22480c04b813e99cb04fc1ad92229b2f1f346cb8ce50b261f62672cd97081e3392850d0a10f9933963e685970fd134263f485970f99365e3e981ef1c621f4406a87cd1cd61f5477c87d71b2e150c68487d919ca41cc3f485cb08021faa684c40f1a1210143f54d0997861fa43e8815b1c621f4c0f787d523921f2c6cb84f11a12153c29d8a7114b639c406a8ef915223f3c4f490e122d627cc8aa87d71ac6282c6e191ab14ce3f347e98fd11cc201bc78d900712961f347358d4921821db439f8cb3196e41c46a091d9157a3ee46d88d231f8e40dc73c8f0521ee026c04b809913b61f8c5c1897713e236b45038db51b8236dc7ac8dbf14c642e47e28a5f1fc239b47b58fe323aa350c57f904f1a4e2bec5888f6d080a10347078da5179e35ac7a187e11eba0d4c0a590270fbe2c0c21f8b0b196a2c8c8b690ad231a39226cbc7d10fa6035471881ef0faa3be478d8d970a6e432c3ec91f10fd2100465987eaa3e31f642d487cca197103c86584050fd5432e3f187e91b2e151c2a48e231c621f4c0f787d10faa47243e580d51df21f5c73087cd1cd633e4338840d1c1e35ac3f0916100a60d4c0a590270fbe10fc81190cb23e217b47f48ed6a04f1f843e88c1519263f526cbc7cd1b2e1fac8138ce508021fa2672c5a90fb1409e20287ea9b2f1f443e980d51c6207bc3ea8ef90fae39ac6cb87d90b9641ca6cbc40f0faa30643e8815b1c621f4c0f791c90f963c6c80380d51df21f5c3e68e6b19f21fa439f8405081a383c6b587e30fc21a24338805306a6052c6cb852d204e32dc22a84510bae175467287ef0d7a334c6c44efd81ba33ea872c7e30cda44c28dfc7d51df646fc68f4ffb811e3fea78bc06b01ba3c5a91fca07247e43926c4c76d0eba3c426cbc4371b2e408a646c185191933963e587e32106404c6f586b10fde10dc8118ca3092e3de46728e04a14f24dc49c849d214d420e3f186b31bd5462e71d8de097ef03340b88d869edb3db45fb918b164144ee3f08b2b227547163f186b10c3e37aa792c69319d235ac2a28f249a8f1a5c80950ada15a351a735c4071cd61faa73ac5cf0faa0ea407b90fa9b2f127c6cb525f8d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x458463b8f731f7248940ad80d50162079464a905d20be3ffc0d48c2f214235846108d8723a240540de8c0f1bba36340c08e4b211a084c1088f1918be346c0458d3507422ff47ab8ec102921f2c6238feb19cd317e63b8e351ee632543e987d903ca03546b08d87037a056c610905f072238c40298fb9244a1f3462f8c5b19ce3f04778839f190e410a673c7d3072238c463b8ce720ea14b48e783491a3e434c8c74ef38fb21f343e98e3503ca1e447848d5d23da0c8c8508d990f9530863e980cd1b0e308482f4e1f9ffe428267ac7d31c6a1f640f28c7719e9452e21f90a09c6b38d43f487d10b561f3291bc7d918ee080491d4cc198ee33043e94e679cce1faa71ace35246d307684087cca46f48dc3ea87d118ee1f6460e914b1c3e48ec77987d323ae1f3470881e51ece1f2c21e90cf04021fac63b91dd23d61f848c980531c0e3a348b085ab1f6645748184e078e6a47928f5ce110d2e1c146c991db23bd3bce3ec92370faa31dc3e98e1f247608047dc923d1f2a452c60e87cd1c2207943e88c950e0e1c447798f9f0fc23a1c3ef844723d61a4c7038ea3203e14d42d58f77212e387471d51eb8fb248dc3ea8c770fa6387c91d82010fd630743e6914b0e0e477470887110fc23a1c3ef91c50fa2111c7cf81e51de61c3c64a8fb9247a3e543cb9013209a47ac31586b30d5a407c8de8cb71eee485c9298d6100d63c9270fc1610fb1452e3ec87d3246e1f5460e8e1103ca325463b83910726452c7ca923d24763ee410087eb1c3e458434d86970d261f840298f7d0e0e1c0c6ed91931baa06448378ddd20293df63e987cd0fa23df47dc8e1103ca31dc74387df0cda44647b391a50f963fa487692071c0944667dc854f0a8215247cf8f77203e38147938fe92231381e34982011f72381c6f491470d76481a70fd2370faa31dc8a5923d1c621e5a619c7cd18ee1f4c61987df0cda364c70f901298670c848f191dea19f1f4c0f290cf019e480a8a5c1610fb130763e687d30fb248dc3ea87d118ee16ac4288c1d22963e5491e8c3324753ece02987d303ca431c1d481a11e02039c7d990691a3d30ce61986970fc21a4c34482010fa6079463b91cc9f6708043f587d303ca37cc1d583a90342381c68f8dd31f661ad412e8c9d011e41fa8e6c7eb1f72493484b4c3384021fac6b58c94a29705843ec4c1d8fb248dc3ea8c771c6230748a7923a983b05843ec50978fd61f4c8ee90231ac2451c7c58dd31cc237cc84b8e05183a38546fa8f0f1abe1cbc8a550698692050a91bc7d10b2a1f3264acc95246e1fa42d487cca46f1f4c3eb81dd246e41a461991cd192a323c3ea816917ee147c2ae80d521523c747df83911ca2378c79b8ddf20892fde3e987d70faa05a40ee832317ee38e477c87cd0722169484f8ffb023a39448398ef51e6d2fde06a87d2991f32542c987cc9867057491b4c95a46e1f5c3e98c770fb21f3464a87e90b2e1f540b28f94992b1f4c3eb92370fb231dc64a87d502ca3e5264ac7d70f9a16543e981dd20d248dc3ec8c7706463254619923b20ba3ffc6478bf71c56398476ecd612141323e0fc87eb0fa607743368d931e16439464790a10fc245843e58d611db92fde3e983911c621f643eb8c77186648ec0fc87eb03ba40bc3e68595246e41a475b8323192a417482f8fff1dea21643ef8cfb17ee35840c4808f2046353c8f19055191638047688de320892fde3eb8c7724761f4c0ee8d87036e401c91b8bf70f961f640fc87eb20d23adc80787cd0b2a41747ff8ef520be3e5442c92571a9e199c32f91e320aa347464590571a3e34f41a28de5239e052c28187e11aaa17c481252578fd64284876847b091a37ac3979256986748dc0b287d8992b48dc06a87d2991f19b4314843f1bd643b48504c1586ba3052715c67124353ade0ad91cca46f1f3491b87d10fa61f5c63b8eb70faa16947ca4eb78b2a1f4291bc7d10f9a16940b087d8a2bf478c811503d8b561fa2834c7d30fae31dc3e69069207a1f547ca915f0b521fa27fdc7d70fa605a40ee8c7703ee3fec91b515f8fa6457c81e87d50fae077475b80df07223be275bd15f06461f4c3eb81dd0f9a31dc834903d0faa3e540b48eb71df238c42d2905f1fea427c5f88e0d1ec638ac6b887e1191e32541bd8f37208a0a0c104807d18653ade06a87d2a07b1f3481e85970fd140f63e685930fa631dc8af903d1ac201ac3e590690fae077475b87d91b9640bc0fc8ef5011e025c9154eb78f9a037c1c88ffd23ba4282915c7eb0f9a0c8c6b087d72456353c33691dd23c641543ef8e31031206442ca92051916447c60c8e011da241147068eb6a4570c8c3e68d99214141a60ae915ea07b457c3eb903d1e3a1f5281ed03d0f9a165c3f4503d8f9a40f42c987d89c6f38c41c88e571ae140f62c987d30fae077463b915f02ca2fdc1918dcb03f23bd43f5903d22c21a6c34b86930fc238242ca8edd0f9638dc7ac90a11a9e477435d9055072241a27acc3231c123ffc21f8f971eb21f7a76ec7d301ba3b740dc8d869c6f1fac876847b1fd238dc9158d5ea07b457c3e98c770fae07740b28f951b9607e477a85950fd640f433687df1dfa1f2c5fb91dd072243dc1918d4f20aa35e478191a1233603543f0905f1e6a146c69e85191ec634842f8845d194135e63e987d7200e35e281ec1650fa6) (q (ReplayFast.packedGroup 6 0x7cc7308d9b1c9a374c63b906b1a9e3aec625903122e61f342ca85a50faa05b41d481a11a3e48ec1a3813107d20f5464d8cb11a3630f47674dcf9ee21fa419191730fa633d47b887e9071a31dc81887cd0b2a16943ea87d918ee373c0d08f72a2e71f343e98cf503e63dc43f4838d0fa247b43e58c7723ba0c8c81892458fa20c8c3e9924501aa05748928d61030a3ff482f90a122e546de3f483ab1f0a1f527b8cf710fa216ac3e64f99854a3e627adcf5b0fa5362e3e98e611b1646da627cc4f18a2471a7b8c7cd0b2e1f4c63b87d51ee21f6481687d702ca3e52816c7d301aa40b281ec3e10d2e477a816c7d319ea07cc3ea902d23da1f2c81e8f710fb21f343388c77224a39840b590e7226a3a4c0b2819f0fd6025c04c85ab1cee323482f87df1e4e0c6418790d11a3e424464d901b18323e2c3c68e34a05b40f41ef8cf4a07b3dc43ec87d30faa33d40f98c77207a1f5c8168f9502d207dc75f8f47011e02046c38dd301fe0e6485b8d1aa07b1f4c06a8f710fb21f4c3ea87cd19ea07cc63b903d1cc244942d5816b21ce3a4c0b2819f0132417c1f4830f212140f63e987cd19ea0e3481e8c7719ea1f343388f710fb21f4c6a381f30faa44d48738e31183238743ef8f8b8fd619c48e281f71f7231646f0869b0d263c8c3f08f8b1bd21d348c54f8b83e63e247bb8f8b204610fc21c84450f963a640358fcb098a34a26a3c1650fa633d47da87e121d2351a70ec1f71f7205947188327240a41740cf8fff1b0e358462c879d0d121a4c8118e1d1b7135d61ac8d749ee316a43e64e359bea3a3267accf51c6a16a43e64e359c6a1fa41918f711c2238d43e98c77245a49641bd8df523ae486c64a8dc51dc61f8264acc771c6a1f4c3f491d7206237cc7b88e11245a49641c18c9519ea1c3c64c87d507461fac75390dd0e46037c70c912502d232ca64cccf50b261f328ebc7d31c6a3dc491692591c221fa467a8c770722475c64c81ef01aa3d8c42f90b299333dc42a491d78fa61fa41c891d7245a3dc47088e3518ee32640f780d524b23d8c85990810f9932663e987e90722475c9168f711c6a325467a8c770e221c1c3f08e090f9a164c6c790730fd648bc77b9214a3af48b47b88e111c6a1f4c3f48cf503ca3adc8eb8d0b202e02cc0588c350f9a32646e28f3101aa1f847698c2d027e364c08a803f215e1f7a64cc5a5183148b60ae8e349ee338d43f483230fd233d463b8f710fd648b481883a30faa164c3e6522d9ee21fac9168c990fa61fa467a8e3107223cbc3f08e5122c61f32728c7e90fa6325467a8e51072231dc7b887eb193238d48398865245e3bdc90a8dd69ee332643e987e9192a33d42e5876d20e637b47b887d50b261f327b8d22d1c6a1f4c3f48c9519ea31dc8188df307461fac753876d1ee21f846e287e918ee1f4c81883a90aba38241b38fbd1e8a44928b1ccf50b261f5471a8c770fa63714840855d1c120da41b09162a45b326471a87d30fd2325467a8c771c460c8c83988650b9648bc77b87eb20620e4472892151bad326667a8e350fa61fa463b81e5193203540ad87cd245a3c04191903121ee1f542d28cfea45b33d471a815b1c623cbc3f08dc50fa543de2c987cc99331f343e981e51c6a1fa464c91ed0f9643dc64a8cf518ee474c19190311be648bc91686970d261f842c987d507461fac7538de90eda16948a98e0b1eb20ea438f8e1b0d7a11ec63b91110e560e1c14087df087e32d48118d111972341c6ce4f5988f61f4c7048c8306ce3d647de90231df23e22916ccf50fd2325463b8e350fa60c8c91685930fa932663e68e310fd21f4c64a8c7719ea32643f58e51072243dc71a8e2f043e433c3ea83a3242a375a867c59319e938be67a87d303ca31dc71785930fa943de0b28e3499eb38d463b87d30fb2079467a90f7219e384475b815b1e123cc46e280d50fc2480c34b8d9322ee361c80991df0fbe31bc61291c29e131f648678cf50f9a16ac60c50cf8fb233d487b87d30f9a38d40f290cf22ee16ac6b080d51e0231dc0ad923b192a3c246d48fe90faa48dc0cf87eb1af6493484350cf98ee38d43ec815b247633d4718914f0faa165c3e64fe98b2e1f32784c6930e7e1e4267ace350fb231dc3f48cf50faa3dcc1918f091b9e06848184f099c6a3c2470887d90fd21f4c0f28eb71a16405c67a87d518ee3dcc10087eb03ee31647dc815b0f9a38c41c88fe91b8a433c3f08d5f0d2e35646194fe98a821c443cb8f770fc21a4c7028fe89e131f6467a87d518ee1fa471a8f7304021fac0ad87d301aa1f340f28f090d121a4c64991ed22ee474c3e58d611ffa49348114c9398ee325471a87d919ea1f547b982010fd638c48a94f098fd21f4c7848dcf03420c8c818522d8fd23c246b5922d206133d63f487d90f9a1f4c71a81e5192a31dc67a8e111d6e056c80b923b06463ee46498dc51e6203543f08e0d24061a5c38686ff1b36361c8e890d31866380c0d1923899271f342ca8c1899eb1fa43ec87cd0fa638d40f28c9518ee03547b9815b1f7233d46a7866d23a61f7c1c88f091f06458434b8f8f1be606ac3f085711f0e3c0c9028f350692324a67ace350fb2056c3e980d50fd21f340f28cf523da45dc3e58d611ffa428267ac7e91c6a0c8c3e987e9072238c471a8cf50fb21f3477986970fc21a242ca80530d36) (ReplayFast.packedGroup 6 0x1ed4894869b0fc531f663e83bf1db531f61c88c7d024a06348628ed31ee2417a862c1e303b60e441c690c5183e31f4092812b0fd639f471890c70fc248bc3eb4eb38fae196c7598663195e482a8f6cef723d948be3e38e4f0f9e1cdc39a838705021f8c8c287df20e648bc88e50c583b61f5c095812518fa307c1c890c51b921fac73ec4011cf937263da8dc8a18b0e3472787cf1c621f1c3c8869b0fc542f685e85a91d8131f663e87c90fc531f663e82191dee418419187d098fb0e4460f8c7d07720ef41c68e31218a375c3da8e4f0f9e076c3eb91290d361f8a862cc9d2189307e60f81251b9e078c77b9167224a41843e487e2a24b0c8c3e85167831a417c77b81e320c21f243f14dcf98d20e446f1812503c6307c0c1818d1b9e35fc8b383b90fd6417c8928e14a18f393c3e787c723c1373e2c987cc9ee316943e64edd90ca41ca8cacaff232938563eb85cb0f6a41ca8b3d1670fa93e5e6878ca720153e661888f98a453013c91487ca99e73afc414907899d733ac67990229b0715943ea82011b05422e68e8cf72415410e75987dea33b3a148104f059bea18a41bd4ffd9be63f6272bc43d00621f2a77ecef7040241ca727ccf50b361f32639ce051d6637aa6f7c0531bdd2fe609f81431c1a479a92ece1106a60d4492e511fa23e033c5fc52458f1a0d448ef4d8586a6477a5fcc0e717f1476e3f48d4f0cda476c6c251eda45e375a76dc7e908021faa636cc6d20b938f61198e3ca23f04fc1a7911ea46f0cac3ef50b18fd615ac2b690b0a4ab1f4406b8cfa9d3f3a7c92a4fbd9c621d048354c6d98da35ea63bce8509fe41727a4cf490fad33d667a87e29b931db46f64c6d820e31b263fd06b18fe3ec2776cd1d09123bb2733ce671b913d067a08dc89b4b36946e451698252048c8b44d499c221c147b190b2a397417c82e8c31239537266e48e6b1a9133d667a87c90f661fac63b8fbd246e1f542ca87cc986f30dc3f44fbd905a3ef263bccf518ee1ecc3f54c7798ee0d447de4c778fa233d463b87d30f7e1f243f487d9064607943e68edb23da486c81892450f953b6e3e98cf50f921f640f287bf0fd21f443e281650f9a44d43ea8edb03f21f5c63b8fb9064621cc7de8e111c6231cc7278efd0f96395c0668c211ffa417c6b080f12142199c32f91e31be61e4c78187711e09395e3f487d10646395c1be87e90fa203541a28ff51a3e09248ce4e4f99ea1f2463b87bf0fd21f4c3ec81e50fa21f140b2902f10e61f343ef83231f7a31cc33691350faa3e9c8508d61184236ec3f08d131cae0df41c98e3101661ecc70883451a3e46741cf8e4f20863b443c94e4f85aa0b5c1558e4f21160aba7decfbd0fa633d43df87e90f921f640f287b30fd6397c10087d50b2a1f327dec7d319ea1efc3f487c90fb207943e287b30fd631dc3e89017226a3b6c191816506d20d843ea83ed1f7a3e5c7608e151ffe353c76e90d2a10b353c8424cf599ea0d443e98cf503e63dc43f4838d0f9a373c7c287d5218e37c463b87d319ea07cc7b887e9071a0fa48b98e4d0f9a3aec7938e891b9e01ac3e58f850faa10f4033806f18e2346c1d592011f621f7c6a78d3f22fe43140298c9b213231ea638c3d52189393675d87d319ea3dc43f4838d03e63934638830d212131c63e98cf51ee21fa41c68c7718e248047d887df1be231dc3e98cf503e63dc43f4838d0f9a45cc7448ebb1e4e0fa472690c51e46326c6a78e61239204ec3e58c7b203637d489c4c71a2e63a243e68df118ee1f4c67a81f31ee21fa41c683e91d7639846388e4d1ba631fc68f8c9b0b4a0c843ef85950faa068481a83791b2604d480d4df199ea3dc43f48ebb06421f7c6f8866d0f993a267448c7719ea3dc43e987e9071a45cc75d81f323921f2c6cd87cd207a3c9c1a883e9087a35849008fb10fbe353c86890a10b4a1f843ea87d900a6431c63d8cc11aed3a267b887d30fd245cc6cd806f00ce1f347448d1b07563e1a744cc7719ea3dc43e987e9071a45cc75d81f323921f2c3e6903d1d1243148639142a07b1fa48ee903ca24b217c3ec503d859a1f84793832121a1366e3e98cf51ee21fa41c681f31c9a47243e58ebb1e4e373c8b98c771b361f347c285a50faa1f6481e8d4f106e1f7c86883510fc20fa40298c7b227233063148cc098f73b3c64d90c4a07b1f4c67a81f31ee21fa41c68dd318ee3ec40d08e5ca133406c6fa8d769b371f4c67a8f710fd20e340f98dd31b9e45cc63b9161059a0b1416587e10f9a3e142d287d50fb205b46ad8d1b202646dc6a78fb09d773aec3e98cf51ee21fa41c68c7720d6353c625903122e607cc1a88d9b00de019c68d87cd0b2a0b1474485a50faa0fa43ec8e5d21320ea486381610342025c68f903d18f644926cdcebb19ea0d443e98f710fd20e3463b903122e607cc7268d9b1b860fa486d838302c230726e1cf710fd2366c3e98cf5071a07cc7268dd31cc23aec63b906b1a9e40c46f98c4b22c20b1416590851a363a046e181730fb2362c6af8ea70fad31ee3f08c7b18ea35d462e8ece9d771f4c67a8f710fd20e3463b906b1a9e3aec625903122e607cc61e806f00ce1f3468d85950faa0ea48638e891a3e039c7b991249d130d1c7444f739ee21fa43e98cf5071a31dc81891730f9a16543ea81f30b4a068472e4c3d8fa633d47b887e9071a))) (q (ReplayFast.packedGroup 6 0x12aa860c7cb175643046668cc31f6d3b6e73587331ad63b6a667c0d50f9e07c46678fa522ca339275fc7e90fc6393c3e78d491d661f342cd85a50b261f443ea8ebf0646442c8188f3f1be61fac748918521521f5c6c7876d1d4e388c90a879d0e5a49143ca4ebf8f7635c43f550bb9aaa388c708854521753b9e16083e89e37393c8c287ce9d673acc3e885a50f993ace75987e90b521f32759ceb30fa6078c75987d31a920c8c3e685a90b4a164c3ea87d302b63c6c06a905f034a103c818510b8ece486a864cf0b1976404a759c59b0f993a467278e90a34f384c8a6c459229935c63ea8e6b1ae23cfc3df87e29ae335c419187e89fbf1f640f1815b2069338e1638d1a9ae31efc3f151fb8f9e3474345920a9e7f3cfc3f44dc7a00e3c028acc7df160645646e351b19a363a0c0bb91b0a09311e48244fc99f921f3a8cbd1970fad3f967f291fa9f933dfc7e44d2b9d063982863c1e319913c4e3e78d250d4a45947894f3b9c220d4479d4f0d9002374a69dc7cf0d4a34ea914c1db1df135266a487c90fc5441e3f086a5205135261c68e4f0f9e38c46a49107081e48a411187e30d361e447868e11218e477c6958df51ae241946718fdf08f21f326b8c38d1c9e1f3c3f1869b1e1a38c43c88d49220e103c9148223218e34ac6fa905119fa3b946b88ed1043e469c1c983911d6616ec864910b1dce1f5475f907b0312062c0c38e0d0b22434a864c38d1c9e1f3c3f1869b220e35242078e310f2238449148223218e477c6b890c9234e338c33186651a1e1f7c7608d551d0e320c3f08e29223d3ace1c68e4f0f9e1f8c34d8f0d1c621e446a49107081e48a411190c71a5637d48288cfd1dca38448ef91a70fae16c489485b91efe1fac7598ce31c6e1f7c6878e870fc2033c70950c78f9a0c8c2d287d0a19335249148223220e103c1c68e4f0f9e38c41e087e30d36421486452299c620e3472787cf1a92469c2079229045e431c3ea85930f9948a60b08d48a18f445c34d87e2a20f441c3e885a50f99441e8d3838d220e38c486387e11a9235a472787cf0f9a48a434d87e2a20f393c3e792330d361f8a6a4d1a7071a393c3e783911c6235243f591070fc61a6c3c88f0d22523b443b587d71e621f8469680d5197e41cc77b8e751e0e401265fc7e30d36388c39992191dca013c65f8fa09a5b34b48308c809a5b441c1c68e311c9e1f3c6a487eb0fc61a6c89487d71e1a3b448d383911dee39d47838de31e6d32068838f310fc20e347188e4f0f9e35243f587e30d3644a43eb8f0d0ed61e448398e230646384472787cf0d36469c1c88e3101aa152482f8147027e3b4c6408d551a5a38d48d690429e630e347188e4f0f9e35243f587e30d3644a43eb87911c223c3488391a70722431c714832302ba3cc406a8de51c2639d481491ad20c2417c6408df5230a49766718fde99033b4c6f18c81070249743f151078fa216943e64d498802352488387d121f61f8c1c68e4f0f9e38c434d8791242a46146a78e231c223c348d387671f063b047ef917d235a355485d52159c4637d439983231a553e0e6a787670cc63e0c3ef50fba20e1f446a48e4f0f9e1f8c34d8f0d1da2469c1c983911dba41cc87d8ef7242a375a883c5a50f9935261c68e4f0f9e1f8c34d8f0d1da2469c1dc83a3073e1f5476e8e231a9241842b08ef70b92441c71b4d499c4638c41c68e4f0f9e1f8c34d87911c22469c1c887d11a921f847e1855d0e66379477280d50fae425409f4fc38fa2388c7088fc31b7631ac06590b29a93469c1c68e4f0f9e0e447188d48a1f71f548398ef71e0e172c87d8ec50fae302c1ec8efb0f9a16943e84d498d4a38a43c887d1064603540ae8d48a34f469c0ed87d6a34f393c3e787e30d36469c7358f9d0eda10043f551a7a34e1fac6bf87e103b6078c3eb8f2f0f9a1f8c3e48f230fbe0c8485e4f2f9c620e3472787cf0fc63cbc70887c91dde431c35283c10776353c8ef87cd1c46164c3ea87eb07223b443bc85a520e63bf43e8921523d943be3e7845921dd31f63e78cd919ba11e49055141868a45026bfc7e31afe31f40c6838d1c9e1f3c718869b0f923cb477481db03c61f5c2e48591233241ca774ce31071a393c3e7869b1e5a1f246bf8ee91f86164460c886520e535fe8d387eb18fa06341c68e4f0f9e38c43ea8d7f1dee086410587d70fc61a6c3e490731e5a41848cc8ee91f8546663e88e111c4605148cc8d550f9639bc77292130e660c8c6c24d7fa34e1fac3ea83a318fa060c0c6838d1d8a35fc8d787e31c462fd472787cf1c621a6c3e48f9d1e5a3b447088dd71ba230c461c8c171e4215747e151af83c646bc3f18df5234e1fac3ea83a303063b1463e8e4f0f9e0e4c34d87c920e63e747688dd1189e47bc8c290790b621f34259900aa35f060c8d387eb0faa0e8c6bf8ec517ea31f40c6818f071a393c3e783931c6246bc3e390c70fc61a6c8398ee91f3a48cc7688e1103b6375c6e88c4f0fae30c461c8c170b62455c75881450f96314c68d87cd181a420473981050fa146be3f18183234e1fac3ea83a31afe393c3e7869b0f923e749198ed11c2246bc07787d121021f328d3ce31071a1ed472787cf03b61f5c894869b0fc53f0e7088e231d0e1f7c72787cf22fa3f0c2a28df50fc6461434d91a7236531f61c68e4f0f9e38c40ed87d718fa) (q (ReplayFast.packedGroup 6 0x1fa275eccf50e821fa472787d9081e3af46824e9f8f8a3a7c3f54ebd99ea1d043f48e4f0fb23af46548da29d7b1fac75e87b30fc53af63f18cf50e821fa47188ebd195240c275ece4f0fb23af40b0923c9d7b33d43a087e91c9e3af470d87d91f72397270dccf50e8e1fac6f98e1b1c0a393c3ec90e71fca3a2c0b0923a9d1733d472787d90f9a215c3a087e903ee086c0d38f892046167c3e88fff1d15439e72787d91d7a05848174ebd9c9e07a43ec4fe58fc633d43a08e4f1c621fa43ec840f23b61f328f9c7d9080647cc91d4f3b9c9e1f646828f3b1c2233d42078fe5103a1f8c3e68ca90b46167c3e88c1902b63af489a90e7247a1f2c3f58fb903ee491c3eb91dd22921cd43938ddb1d6e3aa46ac8f0f1d0a33c48f18ee11c763a328a4cd051e76393c3ec840f1fca1f3467a87e31952168c2cf87d102b648f48738fb91832491c8ee81f70fae207489a80b3016245247088d0b202e30d45fc8ea91ab23c3c67891e323be21b471d87e10ada37148ce8eaa97f31f441b6836717f2479c01f91caa3bb1f8c7088e310f1647747a5872723bd3f9679d8e4f1c85491e72787d903d23cec72e91f3248d32a61918d6d0fa13cee67a87e90b461f328a4ccf510ae1f32681c7d303a63be44008f5aa0771f5c67a87cf0fa63dfc90590491ac233243b8903b1a06401c8a44e13a1c61f62877c7d903f20ffc81a50bb8f9a42ec0ae87410fa633d43e786a521de1f2c06e873f10f638c40f1923120ca40a470991831c223cec6808ca91fca10143f590f319ba35327f2cfe51fbd32a67fb8fab0fa937062cb87d49cd339a46e08a171ac6281a75fcebf027d356e20587e323a61f8c34c87e30f72356c8094d579f3e355c05a4d6d8b3e1f3289dc7e30c461a64746523190ae33d43e78d61090a48c28d4d1a90fa548de91b87e8a14f15946e3514b890a452a665c7e30f8a3d827a9c79310ee1e5a79eccd119e943063ec815b03d640d27f2d0e30f9944be7088353225e1e427a8c7d11ffe3d427a4c56f1e9146063e98e83230148fe42b923f1f4947ce1008d0499ef404c67b8dea9a0b1f5467a858d0f9944a636090a09d43056c75051519da21e5a6d2ce31071a1e5a76dc69b0f2142d63f587d50fae174c1084e258fbe43d40194c7398e61f8a87bd0f70fc53d467a887d0a36346c43e94c6d98da1f42610cc210fa148a691487d2a3b719c48ed51d38ce2474a75bc1e51d6d45a660d9168996332c43f14cd999b23892632cc6318c948f6727923c9f3f353c1555197a32e1f5a679ccf30fad331e6638f9e9d23169c7484c238fa2481482e8c2321693e5e6ff903499a3168c3e64f8d9f1a0fa2656c7cf23571a6c814516b8096013c3e791e10fc1353e6a787e2a1ef189434b91878fc6461c74650338fa2056c92a51878cce461a804c0eb20113ea69008fb10fbe3ea489850378fb240bc6a890369dff1f8c3108efea36b16543e651898fd241ac7bd9188a03f1f44428901ea187430c3f44e1f8fa60e4407392289dd71f443e6905d1dd6387a85dc5a90fb133863ec8201206935ce3e981e71ae535363e787e30d361f3439f874124161f5c2cb8d4d0fa93eae2cb87cca0e705641b783829dbb12443e94d8fa1c61f3278dc7e30f923c6a871c5a91d21440674885a90f9948fe6a487d29a4f16747484d319a623c5a899d1330fd53c5e6aa8457027d35466a88f170f9935463f187d51c6239ac3e7840d222d43e654887d721f235445338fcd1fa63f1c7388fcf1fba2bfc69387d113d243844f8913f247d445e34d9116a2af03cc92d8efb1dae406412c91569ecb1cfc3518790a41f1a3c9074e919d221f4c2cd87cc9b4f369c6d789db13e2281c7b29101227e438c3eb4ebf90520512772cee524153c2e3f186951e15465e0f09196a33f1f4c3e784911d62467c8144fbfa14640828cfd0a3233d3ce63f491791e71492e3f491792496347a748c7e31d221f342c987d50b4a1f442cd8fbf1d7e39ac3f48d491d6642a43eb840108121fac6b585491b1d3efe75f8e6b0fd23acc7df8edd20e6172c20087ea9dbb3b742d287cc9e173c2c3f14edd9dba1f42785c6631e153b763f48d490fae3efc75f8e6b1d663b743ea90a90b361f327dfcebf1cd61fa43f18e4f1a92388c42f87d101aa3efc6a78fab0fae076c67090291aaa42ec09f8149236a04748bc905f2066322c6f1835b0f22160c77c90f70fa93eae3f487e31c46217c3e880d51f7e3afc7278faa999f199c3e64ce19ac216048bb4faba42639ac3e78fab080210243e587eb19c23ac27dfc85f0fa23afc73587e91c9e1f3c6a487cd0b36164c3ea90a90fae31f47df84891d4a10043f54fbf9c9e1fa46a487e30f9e388c42f87d10f9a166c2c987d501aa3efc6678bcf1d662aec8548a9114e2296c50b89e921c245ac8d58a671f9a3f4c7e38e711f9e3f744ba87d71a2a3da46d789db13e228347348a631f8a3f848ff8aff1a4e31f44a58ebf1cd6404c7fa8fff0646417c656904d19a237d42ee8b83178a40a48328f97204633ac8fd8d55097e12dc6998edb175e10043f58da522a244a46b5876d1eba34146748e110c2605141c087e11da647cc7f290c11e7a3d4c5fd8fe31cda297c6de8a071eca27fc89f8ccb214e348a7a9cb03165646547b687d515f62c2c5918f53227635b465490df163212a468b8d952126) (ReplayFast.packedGroup 6 0x45348d3845f221a42741ad83471e663abc83b811921d21f5c82c8d831ab61faa895cc070d4a431e759840b21823ee40f5815b0fc20d7c86387d31fb203546b990071e3e37f43f14f1f9c9e1f4c06a838d20523c7c730853f20b1431e7278c690f9a3acc20590c1218e44ac3ea820103ee1fac3eb8c7d230d44ae2c687cca18f37f43f150e983d635cc6328c25221931a663487e121d21f8a634cc0718d21f4c06a8d73200e1f341c690c71fb23acc20590c11f7207ac0ad835f0fc637f47d08f1f1cc2052c89587d6a14b16342cf90a498d31f34759840b218231a40fb858d0fa931a672787e318d21fac43787cd08161f5c8d58e310f1a474c63e87471d4946ae60387cd10ae1f8c43786290fbe46ac87487e106be31a43f58df51abe3acc20590c103d6056c8bb87d519f6035c06c80d50196479c3e58def23c61a6c60387e11f42468c75281431ff2327c11b906ca3c7393c87487e106be0c8c3e68eb3081643047dc81eb02b61b0c35f91e32052467c6f9906699f718a43ef832321d21f346fa8d5f1d66102c8608ea1182607ac0ad8e4f0fc2167c2d1905d20be33ec01581a70f9640c476091270712091c8b09156a357393c60390e90fc20d7c0f5815b214646aa8bbc58d0f9931a63e68eb308164304100858d0fa937f634d8c069abf357c20587cd1bfa474c3f14dfd980e1f8c34d8d5f0f9a0c4c759840b218237f43f58201073e1f542cb90309f331f346f981a119161f54781905f0a3a42826fecc071abe07ac3e692310626102c0ad87e31d1a37d48748dfd0fc218a41af87df1f3231a43e9917701aa31946b98d311aaa30243e58ce31f02315c8c04c699abe1f346348c6718c2102c6f387d50b46492a6f3c58d0f99357e603815b03d63acc7188d5f0f960e343e984911bce1f5c7df840b218207dc3ea8e4f180e40a48ba8d30a347393c8d14de7980e0e343e98d5f0f9612441c58e310626319c6308eb3081643047508c1302b6379c742917520423b843ea8f4904023bec0fe83a91d361fac3e6859f21d6168c73f8ec118022fbc6a7902321be3d3425391f706be0b047b78f9f0fbe3a1c124824724be40627cfcec11a9e408c600824f1f3d379e1c68c6718c2379c77d87d5226e1f326f3c38d0fa60c4c82f859f0f99357e1c687d30626319c630815b01ae47d43ea8efb1abe1f3291ad235180d47d62c687cca21b301c6aa845f02913c7e60387d3071a03548bb8f011ac206dc6328d550292052c22f8f1e9f7f3acc20590c103aa45847df87e106be44343e9838d01aa47d4780510d88163acc86081f70faa16343e64fbf8d4a301a84ec3511c9e42747df8eb303d6056c87787eb1fb244346f3840b21823afc0a5811d022e1dec6928dff22f21f84625906b19c6353c9284fbf9d66102c86081f70faa1dfc8ba509d9c9e07ac0ad87d7205241942db909d06a21dfc7df509d9c9e301c3eb910d2052102c0f5815b01aa42748c187e0a13b301c727902901aa34c43e5920b1a6a379c1af8ee70ef63a0c84e87e31dca386c3ef4fd9980e44346f38eb3081643040f5815b0fa60e3406a878322ee3c046048c651aaa3f6422f87e10f9a0d7c0a58ce30ef606dc69a903a98cb393c8144fd98fa6035473b510d9c9e3acc20590c1221a3f643bd877f18b240a47fc87d51aaa45d473b8c0702b607ac69887cb1aaa117c3f0835f047e052c632901321920c8c6fa87df20da00b464f8ed50229357e2cf905e9fb31a8c603510d8fc6199c3e6519f980e393c0ad8f1722ea467c8865067a0ce3f646af4dbf84360fb47044fa99f52301a73ec3231cf932a68038ca89b7b36f46df8a171ac636da897cc0706a244ba8d8d1b11a3d3c6e6fa8f1aa00307548004c6b98d6318c1918dbaa20f393c6038d55009e441a8d3d1a7180d45963c1906e9cc3393c730813f1ac24592671c3e91dce338a6afcd5f19e932a62b28dd299eb10241a883829cff1f446bd8e7f0626479a750cea10fb142267278974980f393c3e74f9f8faa3b0474d8c4d00ea3e7a7ebd0df1fad31066208c069c4b00b408a4f9f9f3e389484482ae9caf3ffc72b87d0a4bf1f8c312925f230d393e72787d902c21f8c67a87cd0b3e33d472787d90f9a215c6548d050f663eb43ef8e431f7247cc79e87e91d7a3cec3e8903306561f2c63b92051bda1f5491e81f70f321e743eb91610d261a5c71d8f8f1bd238143f087571e1e37ac029919b06be1c5c76c87291f5e08dc810903f216137b667a858d0f99481679e8ca91f5a1f7c3e88cf50f9a34143d98e4301aa48146f6858d0fa931de72787d91e7a1fa46548fad0fbe40cc3e587d106561f3468287b31c863af467a8c771f1203549028ded0b1a1f526f6c7e91e7648f40d38ded24013e263e8832b19ea1f3442b8e4f0fb23ee475e8def1d0a48142c687d5247a07dc0d38f8922bd31de3e88d991ffe31dc6f7c58d1dc244327d6ce431c9e1f646548fb91a0a07a479e87e91d7a3cec67a8fad0fc61f346f788571b4635b43d98f230faa1f448e287e1247a07dc3cc879d0fae0d7c34986891c36420c6398f891eee15b481190f5088a10e46368e991f6a4082636ce850a7631b270dc3231e09368e67a858d0f99390e6548e4f0fb208747214ca99c9e1f640f48f3d1cba1fa28f9ce4f1e7a47cc3f44d059c9e3cf43f491f30fd5390e7278f3d1c86)))) (q (q (ReplayFast.packedGroup 6 0x56c3e6923f2462215c24290371c6235443e98d870f96304c1c88393200e3e448248d3524921f542ca859724aa1f7c8728323244e440c6108c01016a355c05c8ec1211e322c6c891411a3d49266039249222d429660391e11d42075472f81f90fd61f8c34d87b3214a38c490787cd22e3301c3f1848908f230a48244e5fa3c23b7472f87e29dbb301c06b80d51dba1f2a72fcc071c9e3a8472f869b23c2056c8528e311db61e5c70891710f9645ac6b29219081e154465d8d0b206a3c6c8d6925ca2d7301c7278ea123c21a6c72f91710f9638c476d8e111aaa45ac65d8e5d1a92394c3e95171980e12143e650a5a3c248c43e651e19d6647843eb90a503aa45c2852ce4f180e47843eb81d5214a3a843f187c50d36056c81490651b4a44346538cbd21ee035c06c80d50196479c3e587d31e9245e476d8f5322ea38448cf91bea2f3301c8bc87e30f8a1a6c71887410e8e1d1471987eb1d4a353c7de8f39043a1f549198e9e9c67100c1cf8e32a1ef393c6038ea10fc61a6c8328ca7197a056c8f087d703aa40a46aa90a50f8a486476d92091c62340487b8dc70e8e34743e68c070fc61f1434d90e3206a100c61487ea9b8f371c3e950f79c9e301c75090a50fc61f1434d90291aaa47843eb81d502b6486476d8e3120ca329c65e910d1b4a08740fc87cd0fd643948e990f70fbe3a943f083230e8e3d9471e8f7a994f393c603815b1d421f8c34d91e10fae0754814910d1b4a41946538d55214a1f147ff821d03f207dc3f587d51dfe453490c8edb241238c43e690e523a61f7c6588ccb20260cac3f086b30f3e32ac71e8f031e6a3ca482f514d81aa1f4c2c687cca21b301c6aa811d221a035c06a914d0f961f4c3f091a3237144366aa814b221a37ea7ffceb323c21f5c0ea8e5ca4673d242b391be9b4b3ee48f087d703aa369472e4c1581b230526d2d0e30f9947866038e4f23c21f4c06a81e3214a1f8c3e2869b02b636943f58403205235546b492331d6633843e687d523a642847ff85951fe9369660391e10fa603540f190a51d421f8c3e2869b02b61db46b58da51e56384473051e1980e429475087e30f8a1a6c8f087471f521fac3b68d6b1c9e301c3f587e320ca482c77284b919d93ea68f090a508061d047188fa907461f542c687cca3c3301c8528ea10fc61f1434d8edb23c21f8481881e31f4540c6603815b1d421f8c852869b1ea640c481091a9180e1f8c34d8ccf2262332c3ef8ff924aa1f2a7fccc071c9e419425c9029083e10847fc8ceb2115333e7278ccf2426482a818cc071c9e1a6c2db90649ef71f4c7bd8f0122f2347c803903124363e626fdc3490fc142963f18e4f180e42940f187d30646103c0ad8dfb0fbe466c3f08d7d1a761f2c84d859f0f9937ee6038e4f0d3642940ea87d71bf6198c32d920a9bf7301c727869b214a07543eb81e30fa60c8c207815b1bf61f846be91f51a3233643f591411e7e1f54100906524163acc81c8ec923523d443e68ceb1a253b2660387d504020e8c191840f22823a8434d815b1d92360490f8efb01de1efc6b88ec3069e0e3c7328e7b1806304279fd0a503c644dc3e651f5980e37ec3f08623214a1a6c0f187d30646103c718874123ea3cfc74687eaa3eb42940f187d323ea1f526fdcc070d360d4c65d8dfb1d1a1faa6fdcdfb214a078c1d187d523ea1f4a6fdc323081e37ec78d815b214a078c3e98e331c1240e468c87eb04021f542c687cc9a33301c34d87b31a3138267278c07081e3a8485281e30fa60c8c7198dfb1e362af414183531976056c704919b0d3607543eb8bcf042e40a48328e8f1c6a414c25c84bf0f7e1fac7a08bc522463b048188d0d20e631ac7338f5d23ce301c8448b0317061f5c68a8f691b5e29647388a910fa60c8c3e6894b17fe44dc4f48c7920be1f545388d531ffe2fc48708efb1f9e33ac4ed8d391fba3bb44f88a0d22aa39a45338a631f9a3f147e98fe11f8e47fc6cf91951eda304449b8fed1a46369c810913f0a9a36f450b8a5f1cda3f8c5fd917b05b22de48ac90f8a2f7393c5c18d5722f60b545bc4c119c9e30446268d56a14b301c191840f02b642943f0919b06a61f8c3ef8cbb0d36349475990350f9a19b474687eb040234346358dbf0faa479c6d58eea9a4b103c0ad8eb3205d42967278c070d4a42948a69028a14b1f3472790a50646056c2078d251ec640248719034a0131f4c6038e4f1a4a1a948148d551a761f2c804815b1f4e1f7c84d8e250b2a42fa7d3cc070fc61a947d38d131e4621d43f5820122521f52852cc071c9e056c35290291a4a355469d87cb20120c8c2078f6321493a86603815b08163acc0f58ea12182304c3e6912b218e0c8c1a88e8119ea32ec6018c351fb23a1c3f086a51c9e469c8144e87980e0c8c67a83510f9a3a1c3f187df0cda2ffc8e580d9019639f43f5869b1d19472e1a883230f9a44ac82f905d23963ffc02190a10b46052c3ea8ed30712412a7ecc1eb0f9a44ac1a88eb3081643047dc815b0fa63f6406a8d73200e1f8c6fe8f1ea25748c442b838d0fa5431e60390c722561a643f1512b9c9e301c895838d07123acc8638c690f9a357c20590c103d6056c8148d55234e117c1a390770fae31f489b87d50402461c3f54e2586563892895ce4f180e3acc86387cd1abe102c8608fb903d6056c89590291aaa) (q (ReplayFast.packedGroup 6 0x440c7d28c2121aa312482d51178fc61efc88087d91a8a41f49208e290f9638840728e2d0fbe1f347e487e1009e3e046788f2b06be052c0e0852d046a3ee48b29117202637d48369221193e16ac61151659efe45949054f2b9a323cac760873f222a31f468e4cf199e23cac62c8dc099e31f8402787bf06be413435687eb040237027e4cf8122021f643f187bf1a8a38843858c8b0c4a46ec7e486d11f4a33c482d8ff09f031f8c33887cca4831f8c3df91010fb249043838d0aa483440420687d89c5b1bc43778e2d24821f42611c7cb046a308c78d4deb8eda3caa710ce210f9935160f181eb227a1f4a7e4cfc92092351283ec16120f939be6008e6ea03b322c80e505b9c620e3482d4d45a2d63512826c7e3209a37ac8b08f809dbb215c9054db38fc636cc76e8c072282444c3e64db39b661fa460385a30f99444e42b90649b671f5c6d9911303ee103c69381d52069349e6938c06a227301c69387d89b67058483e4c078fa6301c6d98e6b22261f643e68e9108160ffc3f187e90fd619c46fb4e918f9a3a446d98e6b19ae336c68c908f1c6248a4664920b0fad444e87187cc9d231f4c06a87d11d2236cc3ec9113081e1fa2889c7d90fc636cc73587cd0ce237dc8894eb18fa6335c66d8edd24163ac48c84db38fa636cc603c1e3180e1f626d9cdb30fd2335c66f87e322821efc66987d902c233843f58e050f9a19c48264f91827e35546324db38fa636cc3f58f911c620e3468c87b30fc53e463e98c070fb2078c66b8cdb211e1f8c7c890351ec21f5c681922902d21f2c09191091d613d8666b8cdb19be3d848fd4f91a11e1f4c60387d903c607dc7dc87d71f223b746e380e51d621f2a6d9c7d3180e1f6410090fe9ec33e943e64eb39d6607dc0ec9034a27b1d0468c51ad9aaa355c8d64fc999b6337c66b8fc8a3d3102c3f44d87871a1fa2895d2270f9641243e981e71ac21f4489580dd0fd2361c8f48dc10e9a067c89e905a9c5340d487187cc9db71f640ec90ee99a316343ea512ba1fa44aa904c7b3241148fe3c1923f20dd46b68d687caa14b16542cb87d1214a1fa27cbc7d903aa42940ad8f970fd1346668c87d921c61f3268cceb30f9a34643f48cd10fc63b0476d8e290ce2404c7b08e4f1aaa184c3f08db303c647946b48cf90fa13d863f18ec10f2e34643f486711ec233f466888571842440c8b887d3219a1fac0f18fbb228a1f543e8815b19c134663f18ec11a321f348a8920f22e1454668c87e31d8245443e69103184247843e88cd1096616547b08e270fa934668f087d11a321f4c2cf87cc9a3334643f591e10fa233443f18ec122a21e5c0f187cd19e6165442890651ec21f5468092491d6a0e8c70f86af05a6482c6998cc5204605b47624cf39d82197c333920b0fae058474a4d1999a21f8c76091510f2e483c3b68d190f9a387e76090650fae47843e885950b3e21443ea87d31c3e49240b48f9519e63cdc09192551c8e378c6c38ef91e2a435c6228fd7204533463f18ec122a21e5c668840323c21fac3e8920f0eda34643eb87cd22e241942ca859f10a21f543e98e1f249205a46798f3724aa391c6f18f151d4a435c6998fd7204533463f18ec1080a1fac9078cd122e21f32668c7e9080a1fac66887d30fc638a468c81611db638447278d55027e03543e885ab0f99334666887e89c5338a47098ff30f99384e7098d6f0fc538a63e68e290fd247042d587d09c5338a48e087d11c26078c6208c070f9a3fbc8978e5d081e0dec793914f0a92153c663901ea29f384c8a785950fa93fbe3838fef0fc538a671487e10f9a37d414087e30fbe3b043369012a3831f348e08edb0fc5470670991e10fd216ac60c4e139c261f32887d10f238131060b0907c9f9345ac7e44db38b461f4a83ec7d902ba3a443e84ec59fae3b12685c4050fd61f8c3b68d0a9c8b1f8c76090291c8a3b748b84f5b8fa61f5c0b481f71eb641f46d98c40a1ff078c87f4d498b2e1f3292ec5970f9946b60b090029d2b3a543ec4f1b8f96013c8314f118242347a669d0e30f9941463f586b120a2334c7884c07a1c61f3280ed01d0fc54426884907c98531f8c66e8c28995b38c42bf8dc7200e3c3274ac1d31d29393e7278caca27744ec603514ba296301a78bcf17180d3e6e7cd8c069db73b6c6035109a212301a824d049180d3c4e7278f1298fb393c63e4d3b9c9e34ea785cf0b180d3f267278fc8a3f7393c8fd520fa41e301a872d0e5180d3cae7958c06a41348246034e299c52301a664ccc9180d46ee72791ba9adf35bc6034d459c9e3512814ce4f20513e467c88c06a26344c46034f619ec2301a908d211180d342e9048c069cdf393c737520b9c9e482a65dce4f205143c672790f09fdf3fbc6034ff19fe2301a7d2cfa5180d3dfe7bf8c069f433e846034eb19c9e3ac274ece9d180d3a5e74b8c069c8b393c7224e479c8e301a90cc44f180d35962298c06a0cb393c832516b88be301a6fbcdf7180d445e34a8c06a2831a2c6034c8b8d32301a847c68f180d3b0634d8c069aaf11646034c0188ae301a610c489180d440e23c8c06a44f121460352558976301a6a8c4bd180d40de25b8c06a47f133c6034edd897e301a750c4b9180d40ae727902a9cbf1a6c60351e18fc6478472f81e30fa6215c3e64e5f980e393c72f8fb91d4242948f08edd1ac2) (ReplayFast.packedGroup 6 0x458473080d51f093d3e65691e9206a0d447a78d8f0fa6441c3e5900318fe31948b08f8c98ff47a46a78c7f1f6241ac3e9902f206a304c1a88d551aae3c5c0a18c251ace40048db87e101ce30ac6c88d1f1b6632746718d2f1e2a1f8a801c35123d232b46c787d31e9e441c3e587eb0eda40d47dc8e23200632ec6aa90a3243235946ab8d670fc21f4421e921d20461f543f18edb1d1a1f7c8f2886f24023ff46ac86b31d9a1ca4652901ea00737f43f14d8f8b3e49727a7cd871e9e4972711c3511c46363c80191e9195a1f8c66887df0cda43943f58dfd22761f843f18e8d1f4237d43148f05027e050c60c91689db744ec3f087e323d237f465d8e8d1aaa18a48f250e59c46363c80191e9206a32b466887df21ca1f8c3368fb906a243bc76d87d520b215943e9910722961f2a872c7e30cda47a43b687eb21de1f5489b8dfd197643943bd8d55202638fc8f287e099a3363c8018cad1c4647a41a88cd10fd63a743f18da123360dec3f08df519163a3465d86670cbe46b476e87d299a31f8c6c79003195a388c8f4903506a243bc3ea8dfd1976355409f8cd101aa16543e84ea19b0e44da74ec7eb0e761f8c6568e9d1d4237f48324f8d9f720d447c683e90fbe3b440e1923520dd32b642b8fa51b0e1f4a801c5ab24b9441e88390029b1f363c7f9925c9b1f363c6c385ab24b9363e7118d8f23d232b462c87e31d8249747f98e2321e21f2c74a87eb0fc61ecc8908e449d2b40d47dc8e9519c241643ea8ca91002429a62cd25d23d240d462c91b50fa932b67118d8f23d240d43bf878d21e21f2c65687d30b3e4972656cfb90b0632b482c81bd1e1a3c0266eccdd240140068008e96a35b46b474b4d679ace3a5a871ce9721c643fa76dd0e31db53ace7598e96a14b429474b4f9783c63a5a74ad0e31d293d6e7ad8e96a493492474b4d039a063a5a670d0e319c1381e7038e969fcf3f9c74b51e5a3ca3a5a87ed0fd1d2d3ee67dc8e9698b3316474b4f939f263a5a801d0031d2d3fde7fb8e969b33366474b4f95a1c63e5273bce771d2d474e0b08e969d03078c74b524383ee3a5a877c2011d2d40d68719034a05f438c8174f9182b63a5a8a0c1eb1d2d41368718e97209a07843f1914102ca3e4487787eb24863a046a78df51d823a328a0d14121c61f8c3e6904d23d2474c6c38f970fa545068718e9722821f343f1904d23d207848609231205235548c3815b21de1fac3dc901d0fc20d7c7cb8d670fa5461e74b91410f9a41340f090c124621f8c8148d5523d2461c3ef92011eea441487891bb0f961f8401682350f8a42147208c8902b6305406b835f21b1430682687cd1b0e1f4c2c68e9721c641348f487d503ee43027cdc7e31f361f1480951419d821f8a8c3d0e50f99490e74b904d23d2059475987d524ba490c6c3858b0fa53a763f187b91d3a461c8a08f14a09b41343ea85970f99413674b815b081a3aca66ec3a90fd144061cf87e89bc30a9c3f450b587461fa2927d24f1d2d3d7e18687e8a20b0cac3f44f9186461fa28f4d1e91d2d44ae41b87e898330c5c3f45051a0a21f8a668ccd10fa5407680e87e29e9f167c3e9514ba2961f3289ac1e71d2d395e72b87cca3c31fa46ae91e09ffb480485d8ffc985330a476e4d5d8b3e1f3285dce970fd2100c1d19200a27b1efc89e4e978fb2438e87187cca4bb49743e991e10fd2168c3e6525d8fc63b048f087e90fa249743ea8e970fb242ec6ae913501aa39dc6aa8f4f18c944d66ae87d11d2e1f640b2925d0faa47843f490bb081a3e543eb81e7226a30643f54f4f8fa247843f4925d0faa3a5c3ec90bb03ce44d43f587b702ca103481a8db31e9e44ac3e64d5d8fa249743ea8e970fb247843f490bb03ce05942068f950fae03541a88d5d1b1e3e4285dc7bf227a346471890a901aa078c3eb8d8f0f7e059489e8d191d8238c485d91051cc149768f0925d0fd147863e88e9723c21f6260cc7b3183136466c88f5f21693a5e87187cca24315143ce516f8fc23b9c160916e984b1f4c0678f01184a05026a8cd55197540de81b8d510fd6448474b4d8f8fc6363c3e985a30f9930667608c191bc1363e6c791010fb1363e6c78cdd0f7e413483e8d451c5244bc7378fb90f960394731920d0fa2426c8f087df0cd63b0460c902b23be3dfc793873f22b647e43ce520d8b561f32815c0e52056483429f8e17200e06f483a4e639a323b04731873f1ac2482a6c7ccdd0f7e363c2068d191a163b0439f85511efe40aa66ec7bf19ba335432e8cdb1b1e10143f58ec11d49363e6c787d899b7336c88087d899b71efc6a2907d1c523ee466d82011a921f5266dccdb19aa33743f5876d226544be096813d06a644bc3f08e631ac23c4a826c7e3209a30043e692271c9d41363e687e3209a18a488087d91c421f2c0728e2d1f0241f43df8d45248240bc7148fc90fc2013c7958d3519e24844677900d208243d4223910f2022418c3e88d7b1d062fcc7d58ecf24b61f52767c7e11826052c6158ed71d9e300c7b74cef99de3b043684f2b8f9644043ec8e2101ca38b47e487e1009e1f8c82686291f021efc6a2907d248238a47dc8f2b06be052c29681c11e1633dc8249164a09b44043ec8e210f9603947168f8120fa1f8c3df8d45248238a43ef87cd1f921f840278cf11e560d7c826814b0a5a070488b8d6110ae))) (q (ReplayFast.packedGroup 5 0x163474080e51a5637f47d28f0122d642843f08e57233638f411a8f1b2262309c88d8f9a9bc33ab43f18cad1d8243c43e592012256378476390a50fae1fac3d9876d1c8a37ac9048d19210a35548b58e110b061f8475c91fd070a08d4641906d1f2e315464b91b09d5b3ab492e50a5a14a478485485970fa942a68549140a14b429468192271a9e44ac6cc90a10faa474c7ca4ca3994640da852d0a50fa5340e68190a58b3e49728f0ccad0fc644f48f04d038f96340c85287d49f231f447c8905c9f371f846aa8f9b050232127cdcd550fc63b046a787c51f364214765519ba3a636848cd4cad995a1f7c65d91e9220e1f5c82687d103c216542cf92430faa1f4c76381691f2a361c8968f5aa48732b43ef8cbb23d2441c3eb904d0fa207842ca859f0faa1f4c92181692186361c8cb9188995b1f8c65d91070fae41343e8866d088e47a40f08cad21421f548e98eb2a28316ac3e84cbba20e1f5c82685ab0fa1441e88385ab24b937f66fe8fa51975441e88387e3228237f47d28d511ace45bc8a091e9220e0d4473b91d3028646b460d80e718963ee47af8f109acf359c3e88d571aba1f4a8d6c7d31ace35743e84d579ace1f446ae87e31bfa31f48f4910722de45043f18dfd1f4a32ec6aa83511aae46b472f4d57a282441c69587cb1aae346c8e98fb89aaf47a4883916f22821f8c6fe8fa51976355c3f08d670fa210f41a88d55184a34cc61d8ce31d6247ec78a8ceb0fbe3b6c3f583cf1fce039c61b4ceb8fc20b1c1188ceb1eaa3b5a68dd1e9220e45bc8a08d2b0f96359c3e883511a36374c6048f0101ce452c3ef85950fc637f47d28cbb1aaa30943ea8cdd1a3e04848e98142a29745bc88391411f4a1f8c3368edb22961fac3ea8f9321de42d46024dd3a20e45046b38dd302da1f542ca87d09a570394695516fa2de44d429f8f4ea26b359c3e891351fe5397e3f183511cbe34dc78a8ee6a2df1f8c883916f21fa3e928b7ce5f1975359e6b387e29dcf1f84773916f07a237d476f4d679ace441c8a08fa51bfa3d3c29f8cba9acf47a4883835122823e947c88dfd1f7232ec6aa813f0286359c06c80cb02421f4c925858d0fa9441e92e91070b56361a883c59f0fa53d3e8e98fb9a3d240d47dc8f4f220e1f4c6c38dc71c461f4c1a881bd0386374c1f4880122c243c43e54e239d0a388c91f90f101ca1f2a6e3d1070fa6361c8f490351f723c046e381bd18b24162883c59f24b948fe91f878f0aa53d3e8f490351e9e43bc3ea858d23d240d47a790ef0faa32b41a887d3220e1f2c7508d4f243a42848a587d1246e3662750c7d323d240d487787d51d420d447d883eb07d2) (q (ReplayFast.packedGroup 3 0x1ecc3f591d324ba3a0467085950fa9429685285ab24b942968528da120d5429685287d71a9e1f8c3e98cad227a3b0461487b30fd642ec89b87d4985332b468c87470b1a30a43ea90bb0fd5353e85287d71a9e32b4756912b24021f8c6f98ec118fa43c47408dfd1f4a419474290a10faa35ac85d80e50fd61f2c3d9876d1b3234ec6b28d191d4a414481187e119d2466c6518f78a1433a047d290a11b32395c3e580e50b2a3e42742ccad0fc63a047d28dfd1d0a35ac8508e570b2a3e426b5cd551d021f8c76087d521761fac3d98d6b1c22474c09f50f19d5a1f8c76090f10f9648048958ec71a9e378485d91010faa) (ReplayFast.packedGroup 2 0x65687cd0b3e4972656c7d30f9a32b42d5925c995b1f343f18cad1d0233843ea8d191c6243bc3f587b31f4a393c6aa8ec1249e474c8ed90a5206a3a343ef8ff71e46154470387e09a3334649248e6b23a640d2877cce10faa43bc8714ce18b2a4972852d25d214a167c3e950a5995a42947188d190fc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000120000010000000000020001000000000100200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000120000010000000000020001000000000100200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000120000010000000000020001000000000100200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 56, 96, 113, 160, 185, 188, 253] 0x2000000000000000120000010000000000020001000000000100200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
