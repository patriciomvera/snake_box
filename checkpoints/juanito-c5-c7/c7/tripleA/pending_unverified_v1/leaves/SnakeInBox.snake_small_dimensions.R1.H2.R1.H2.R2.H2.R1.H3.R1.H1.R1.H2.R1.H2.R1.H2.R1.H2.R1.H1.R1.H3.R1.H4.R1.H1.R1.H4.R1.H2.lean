import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1f22043c869) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb0d5a2b2)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x109e0c416)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xba1340e80d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf3de03be)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x120890)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x121e3c272)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023e4708c1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1298a2)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xbc571238)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x114621440)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d638c35863)) (.fork (leaf 0x13225449885) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfcdf23e2)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd55a3246)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12d653278)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 19 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 3 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1fa1f43d875) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x11b806)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10e615266)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe21a418829)) (.fork (leaf 0x13a23445885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf85e925a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x122894)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x128649490)) (leaf 0x1e23a4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x7f07e)) (.fork (leaf 0x1021f43c841) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x12b826)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc1d7c23c)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11ae2e26e)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822e4588a9)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xf216424819) (leaf 0x103e00260)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13e8cc)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142854))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe05b924c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xb3d60234)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10c611266)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13a2540e815)) (.fork (leaf 0x13222442809) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf5de43c6)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x124e42482)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x60040)) (.fork (leaf 0x1021fc3e879) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12a8a4)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbed7623a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x11762726c)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13225444885)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1005f925e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12fe584ae)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 19 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x2023f47c8f1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe5dc4386)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb9d6c2d6)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x111e1c268)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x19a32c2684b)) (.fork (leaf 0x1a625449883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfadee3da)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xd2d9e244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x12a64d498)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x10a20c02803)) (.fork (leaf 0x12621441803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf15db3b4)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc4d82302)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11e635270)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c2374688cd)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e06262)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x134e624c2)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023f4768dd)) (.fork (leaf 0xfe1f43d85b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdf5b724c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ae0e41a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x19e23c2780f)) (.fork (leaf 0x14e25c47887) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf4de23c2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcad8e240)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13a844)) (leaf 0x1fa3b46686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x54028)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x18210418821) (leaf 0xea5cd252)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x115623444)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1021fc3886f)) (.fork (leaf 0x16a25449885) (leaf 0x2bd))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfe5f525e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd65a5246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1fa2043e86d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x128820)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb8569236)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10fe18268)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1021fc2083f)) (.fork (leaf 0x19a2b446885) (leaf 0x15587a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf95eb3d4)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd1d9c244)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12964b494)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x106181) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf05d93b0)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc3d8023c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x138840)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23d45c8b5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x105603262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdadae24a)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x133e604be)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1021f43d875) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12781e)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb55632c4)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xea19431845) (leaf 0x10d613266)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1422741081d)) (.fork (leaf 0x15226444809) (leaf 0x152874))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf75e725a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xce595242)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x126e46274)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x6604c)) (.fork (leaf 0x1021fc3c841) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xed5d3254)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc0d7a2f2)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x13783e)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232454889)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x101dfc260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x105175) (leaf 0x130e5a4b2)) (leaf 0x1f23dc5c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023f4708c1)) (.fork (leaf 0x1fe2043f877) (leaf 0x14685c))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe75c738c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xbad6e238)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11361f26a)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1a62cc4b893) (leaf 0x158880))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xfbdf03de)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd3da0246)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12c651278)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb21240c809)) (.fork (leaf 0x18a25444885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x12c828)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc758730c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11fe3846e)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023e4788e9)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x108e0a264)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x13766727e)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xb1d5c2b6)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10a60d418)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x12e23c43883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf45e13c0)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc9d8c240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x122e3e272)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x42004)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe95cb252)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbcd722e2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x114e22442)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a43c869)) (.fork (leaf 0x13a25449885) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12f8ae)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd5da4246)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12de54278)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 19 4 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1fa2043e875) (leaf 0x144858))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe3dc024e)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb7567236)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x134838)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1021c420831)) (.fork (leaf 0x15a27446885) (leaf 0x154878))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf8dea25a)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd0d9a244)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x128e4a492)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1021e438841) (leaf 0x14b866))) (.fork (.fork (leaf 0xca15424845) (leaf 0xefdd8256)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11be3026e)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23a45c8a9)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1318b2)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x12581a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe0dba24c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb45612c0)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10ce12266)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x14226410819)) (.fork (leaf 0x15222442809) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d8aa)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xcd593242)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x125e44274)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xc3)) (.fork (leaf 0x1021fc3e841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xecdd2254)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xbfd7823a)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11862926c)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a31446885)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1308b0)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd85a9248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1306594b0)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 4 4 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1fe2043f87b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11c808)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1358ba)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1a626c4b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfb5ef3dc)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x123816)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x13c8c8)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11221404805)) (.fork (leaf 0x12a22442883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x107145) (leaf 0xf1ddc3b6)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc6585308)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x11f637270)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237c6e8db)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdc5b1360)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13f8ce)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdfdb824c)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11a804)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1338b6)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x420740c815)) (.fork (leaf 0x15226444885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf55e33c4)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcbd90240)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x124641274)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5b036)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x18220420821) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11d88a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11662526c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1021fc3c877)) (.fork (leaf 0x16a2644a885) (leaf 0x63e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xff5f725e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x124898)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12f65727a)) (leaf 0x3ec3f87b8f21cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 7 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 3 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0xfa1d43685d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe55c3250)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb8d6a2d2)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x110e1a268)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x19231c24847)) (.fork (leaf 0x1a625c4a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfa5ed25c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd259d244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x129e4c496)) (leaf 0x1fa3e47a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x12622c42883) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf0dda3b2)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc458123c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11de34270)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc5c8b7)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdb5af35c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1fa2043e87b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe1dbc24e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb65652c8)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10de14266)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x620b414825)) (.fork (leaf 0x13623c4688b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf7de825a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xcf597242)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x13b8c6)) (leaf 0x1e23b4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x73)) (.fork (leaf 0x2022043f871) (leaf 0x14a864))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee5d5254)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11e80c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x119e2c26e)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23745089d)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb215424819) (leaf 0x102dfe260)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13165b4b4)) (leaf 0x1f23a45c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023e4788c1)) (.fork (leaf 0x1fe2043f83f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xbbd70238)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x113e2026a)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1a62cc4d893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfc5f13e0)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd4da2246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12ce52278)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd212414809)) (.fork (leaf 0x3105209411821441004) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf35df258)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc8589310)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x120e3a272)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x119882)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x10960b264)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13866927e)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1f22043c859) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde5b524c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb155b2b4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10a60d264)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x12223c0880f)) (.fork (leaf 0x12e23c44887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf45e1258)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc958b240)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x12263d272)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x2023c4708c1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xe8dca252)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xbc5712e0)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x114e2226a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1021e438869)) (.fork (leaf 0x16a2644a893) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12f82e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd55a3344)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12d6534a4)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1021f43a85d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe35bf24e)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x11b886)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10e615428)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xe21b41882d)) (.fork (leaf 0x19a23445885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf85e93d0)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd0599244)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x128e4a276)) (leaf 0x1e23a458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1021f438841) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12b8a6)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc257d23c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11b62f26e)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23a4588a9)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x131832)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd9dac356)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 5 2 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 11 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe05b9370)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb4561234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219431845) (leaf 0x10c611420)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13225c0c817)) (.fork (leaf 0x1922a444885) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12d82a)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xccd92242)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x125643274)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x43)) (.fork (leaf 0x1021fc3e871) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xec5d1254)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbf57723a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x117e2826c)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231444885)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x130830)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd7da834e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13065927a)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 8 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 11 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xba56d2d8)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13583a)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe21b42884d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfb5ef25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xd2d9e33a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13c848)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5209404805)) (.fork (leaf 0x14621441803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf1ddc256)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xc5d84306)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11ee36270)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3b46e8cd)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdc5b124a)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13f84e)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3d4768dd)) (.fork (leaf 0xfe1f43d83b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdf5b736c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x133836)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a624c29813)) (.fork (leaf 0x18e29c47887) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf55e3258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcb58f240)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13a8c4)) (leaf 0x1fa3b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x5a034)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x11d80a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x13683c)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1021f43c875)) (.fork (leaf 0x16a2744c895) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfedf625e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd65a5348)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13d8ca)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1fa2043e85d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1288a0)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xb85692d0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x110619268)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xa213424845)) (.fork (leaf 0x1622844888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12e8ac)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd1d9c336)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x10e21441803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf0dda256)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x11d633270)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1822fc5c8b7)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x105603404)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13466127c)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1021f43d85d) (leaf 0x143856))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12789e)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xb5d642c6)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x10d613424)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c628c31823)) (.fork (leaf 0x1922a444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf75e73cc)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xced96242)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13b846)) (leaf 0x1e23b4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x70060)) (.fork (leaf 0x1021fc38841) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xeddd4254)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc157b2f4)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1378be)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1722d44c895)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd8daa352)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x108175) (leaf 0x13165b27a)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023e4788e1)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x10613f) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xbb56f238)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11361f43c)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23643c859)) (.fork (leaf 0x1a626c49883) (leaf 0x158900))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfc5f125c)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd45a1246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1322240c809)) (.fork (leaf 0x3105209411822042804) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12c8a8)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc7d8830e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x139842)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x119802)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x108e0a412)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x137e6827e)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdedb636a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10ae0e264)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15e23c1780f)) (.fork (leaf 0x14e23c43883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xca58d240)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4e01c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xe9dcc252)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xbd5732e4)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11562326a)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1021f43886d)) (.fork (leaf 0x16a2744a893) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfddf425e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd5da4346)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x12de544a6)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 28 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1021f43685d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe45c124e)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10f617268)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13a2344280d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf8dea3d2)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd159b244)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12964b276)) (leaf 0x1fa3e47a8e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf05d9256)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc357f2fc)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11c63126e)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1722dc5a8b3)) (leaf 0x1722644b895)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x104e02262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12589a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 76 [75, 74, 92] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3dc778bf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe0dba372)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb4d622c2)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10ce12422)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1922a44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf6de625a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xcdd94242)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x126645274)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x64048)) (.fork (leaf 0x1021fc3c871) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xecdd23a2)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc057923a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x118e2a26c)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x16a2944a885)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1015fb260)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd85a9350)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x130e5a27a)) (leaf 0x1f23dc6c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f4788c1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11c888)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x112e1e26a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1a625c49883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe214424811) (leaf 0xfbdf025c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x123896)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x12be50278)) (leaf 0x1fa3d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11e21c07807)) (.fork (leaf 0x12a23444885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf25dd3b8)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc6d8630a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11fe38270)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2023f4708dd)) (leaf 0x17626c4988b)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x108609264)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdcdb224a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x136e6627e)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 18 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 77 [73, 69, 93] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3b46e87d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdfdb836e)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11a884)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10be10266)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1322540c815)) (.fork (leaf 0x19226444885) (leaf 0x1508f0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x121812)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5d03a)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x148860))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12a824)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbe57523a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x116e2626c)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1021fc3e87b)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0xffdf825e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd75a7248)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12fe5827a)) (leaf 0x1141f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 4 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x2023fc708c1)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x14585a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe5dc4250)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb956b2d4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11161b268)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe21a428849)) (.fork (leaf 0x1a626c4a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfadee25c)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd259d338)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x12a64d276)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1201c02803)) (.fork (leaf 0x11621441803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf15db256)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34466)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23a46c8c9)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x134e6227c)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x145683286))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe25bd24e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb6d662ca)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14426)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x15229c14827)) (.fork (leaf 0x15623c45883) (leaf 0x153876))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf7de83ce)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x122814)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x128649276)) (leaf 0x1e23b458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf3)) (.fork (leaf 0x1021f43c871) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeedd63aa)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11e88c)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11a62d26e)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1722dc548a7)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff260)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd95ab354)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13e84c)) (leaf 0x1f23645c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023e478881)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x129822)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbbd702de)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11462126a)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce38c33863)) (.fork (leaf 0x1a62cc49883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfcdf225c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd4da2342)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11e22c0780b)) (.fork (leaf 0x3105209411021441004) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf3de0258)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x120810)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12163b272)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb0559232)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x109e0c264)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12681c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x140850)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38dc51d8e4f147a28947268a1113ee390c4b289771c96261c4cb89aa9c9f28ac5148895139939365158a2913fe22645004e4b9c7238f466e8e37145628a44fb89f913ca279c4ec89c31c8625944bb8987132e269c4cf89a1018e13f44234e4393ce27945158a2912ba257c06484ff108d391e7088e47144d384650c8e111435391e7238e411c8a285450b89ff1402390c4d489c719ae27dc724c9e5112e279a66bccd713b9390e50089ff133e22444d04e459c8239144d74e419c8238dc4cc4e419c8233744c44e419c7a39044bc4e479c72391a71ece391c7a259a71cce391c76254a71cce391c1638d449e893f126a24dc4938913121a21d44874e479c8e38f47208e451c6e33744fe8cd713ba27ec4f389e512ce25e44c48999135e271c4d489ab133e26844cb898712ee25944ae895f0196140c4234cd79c8a38e471d8e3d1c82337471b8d8719ae38fc4d6893d138a254c4ef8967138225e44d48989133139167228e37133539167228cdd131539167208e4512f5390671e8e4112d538f671e8e3b12a938f671c8e3d128538e67058e391251382e4908e0b124538fe71f89cc9c8f391c71b8cdd1c8a390471d8e3d13c2278c4e68d87138a335c4d6899b131625ec4b58955128238fe49a887b126d335e4e6899f111e26826c3c9cd136a224c4db4e479c8e39047228e3719ba38ec71c89c9139626d44db8d8712aa25ac4bd898b133626b44d7899f133226244bc896712a6335c494893d013224d266bc92119ae248a6c3ce3d1c7225044a189371252361c4914e479c8e38dc66e8e451c8238ec71e8e391c6a26c44d9899f1336262c4bd896912d625744aa8941128624d4495800d121a244a720ce3b1c82255a71dc94b1c1a2532723ce371c8e267271bc98f1c2e2642723ccdd1c8e263266ec97f1c1e2602723ce451c8e25f2722ce451c8225b44b7895d12ae252c66e894c9c8f391c72289709c8f391c71b895a9c8f391c71d89489c8f391c71f89329c8f391c721891e9c8f332c664890a9c8b38dc72089589c6f38ec71b89469c7738fc71d89309c7f390c71f891c9c87332466389089c8338dc71e89449c6f38ec71b892e9c7738fc71d891a9c7f331c66289069c7b38dc71c892c9c6f38ec71b89189c77331466189049c7338dc71a89169c6f330c66089029c6b330465f89009c67325c42e8c949c4f389c5c34e319c4e2e12717ce27170538b67138b809c57389c5bf4e2996fa389e4298b7a9c4b0024460800a9c47002445f800a9c43002445e800a9c3f001445c80069c3b001445b80069c37001445a80069c33002444d800a9c2f001444580069c2b000444480029c27000444380029c23000444280029c1f000444180029c1b000443f80029c17000443b80029c13217c42a886c9c0f2174429886a9c0b215442f88689c07214c42e88669c031dbc0054dff8eda002a6fec76b001537ee3b4800a9bf31d140054df78e86002a6fac741001537ce39f800a9be31cf40054def8e76002a6f6c739001537ae39a800a9bd3002c39980089bcf002c39880089bcb002c39780089bc7002c39680089bc31bbc0034ddf8dda001a6eec6eb000d376e37480069bb31b9c0034dd78d86001a6eac6c1000d374e35f80069ba31af40034dcf8d76001a6e6c6b9000d372e35b80069b931ad40034dc78d66001a6e2c6b1000d370e35780069b831ab40034dbf8d56001a6dec0070d5200126ddc0070d4e00126dcc699000536de2c980029b6b148c0054db38a42002a6d8c51f001536be28e800a9b5b146c0054dab8a1a000a6d4c4bf000d369e25e80069b4b12ec0034da38972001a6d0c4b7000d367e25a80069b3b12cc0034d9b8962001a6ccc4af000d365e25680069b2b12ac0014d93893e000a6c8c49d0005363e24580029b1b12240014d8b890e000a6c4c4850005361e24180029b0b0da40044d8386ce00226c0c365001135fe1b180089afb0d840044d7b86be00226bcc35d001135de1ad80089aeb0cc40044d73865e00226b8c32d001135be19580089adb0ca40044d6b864e00226b4c3250011359e19180089acb0c840044d63863a00226b0c31b0011357e18c80089abb0c5c0044d5b862a00226acc3130011355e18880089aab0c3c0044d5380120c340054d5180120c2c0054d4f80120c240054d4d80120c1c0054d4b80120c140054d4980120c0c0054d4785d600126a2c2e90009350e17380049a830b940024d3f85ae001269ec2d5000934ee16980049a730b440024d37859e001269ac2cd000934ce16480049a630b1c0024d2f858a0012696c2c3000934ae00282c1000d34a600282bf000d349e00282bd000d349600282bb000d348e15480009a430a9c0004d1f854a000268ec2a30001346e15080009a3306640004d17832e000268ac1950001344e0c980009a2306440004d0f831e0002686c0ff0011342e07e80089a1303ec0044d0781f20022682c0f70011340e07a80089a0303cc0044cff81ca000267ec0e3000133ee070800099f3037c0004cf781ba000267ac0db000133ce035800499e301a40024cef80ce0012676c063000133ae030800099d3017c0004ce780ba0002672c0450001338e021800099c301040004cdf807e000266ec03d0001336e01d800099b300e40004cd7803a000266ac01b0001334e00c800099a3005c0004ccf802a) (q (ReplayFast.packedGroup 6 0xcc424885b029e05446808d711c0e35dc1dc82b10e02216279cc84d0b5a3ce42fd4f2590c21eac42687bd0db21b2478988570b5a0d242fd8f390a7e14bc4248dcb8066053a798c85b0eb60f041dd88b30e02216278fcf0d044a08741118f1510c2209442687bd1e3e069c79888491b9623143af8f250fde20843c983c10776216c459870110b1372e430884d0f7a212476c88250f561fb46e58e090fde207c390885a9b97218441287ab109a1ef43f688490a92372c2fe85ad10b63c4e43088250da63c4a79bc78907022162798c34b1e62218479b87f11e52382441287ab109a1ef46d685ad1e5e3cf40888f270fda1b4c42d4f278e9a1d3c42b8033029d3cbe43088250f5621343de8e051b961fb46f68df11e5e206a6e5c861109a372c6e385f91bea206a79ec84d10c23cdc3f88f311e52382441287ab0f7a3cf43f6874d0e9e215c3d58033029e3c9c08585d09e4f134426c884705c203ac7934f3f8e02216a6eacd7b1b020f0279ec6d310b536b643088250f5621343de85fd0bf637d42a485511be2206c0ab87ed1ba2044479c8e051b7e1772794c861104a1eac42687bd1c323b642d58f290bfa17ec6d68f391e7a055c0a88873021e21142ee84db1c0a37446e58dd5006600d440d87ed10ae39643ae83c107763cfc78388590cce1a3279ec35706aa1fb442b8dcb0daa381279bcf3110c220943d5884d0f7a207c4108f3710b23cf47048ed90b563ca42fe85fb1b5a374479c8dd906ae0d543f688570db2216a6ecc15702a221cc42285dd09b637647024f3f91660ddc72c83ba9e7b1e3c3ca834b1e770f0445983ba9e6f21343de8f369e73365c2ee4f378f5621346ec87091e5e37d470485ab1b5a17ec2ee8f359ba23cce6cb8e049e632184412884d0f7a1fbc410878d1bf61e4c1a583c106fa3bea797c84d0bfa17e42d68f2d9ba2381278fc861104a1eac42687bd0fce3c7c4308825109a1ef440f872110b53cae3888e049e5321342d5854f0bf93c7e42687bd0f5620943f387e911de215c3f887ef1e3e3c94171884906b200cc793823d01d6053c42d884702221b4c3648e050b5a131c2ee4f2790921eac05681af10923c8c0a74f259db21d3c7044f239caa04440e885d09e3f213436b86cd1c0a16b426e85fa9e2b218441287ab109a1ef4121823f1e2a11943f387e911de215c42d8861104a1eac42687bd0dc21b7c36986c91e3e207c3888e051e4316b42fd8d9709c602bc0148033108a212429685dc9e3f21343f887ef1c0a16b42fe85fb09c602bc01988491e3b3b6478dc5491c113c5643088250f5621343de8f1510921d6423287e89e3301e44234f1590c220943d5884d0f7a3c543ac84650fd13c5e27185fa9e2b218441287ab0f7a11943f387e911de1d6c6f5885710b61b4c3648ee9006639540a781d10baa16b4789ce050e223c463f8881e9e1f1d3c3ac8e089e1b18643038851043a2132785c21d04663a02784c6f510b53c1e352885a9e0b1f1c3df884d07d62182781c69d10b13c0603c81d69dff0d2c1a68849092e159277ec5370a4e382277dc7ab10213be6013807f01593bde1e283cb10213bd6395885a9de7048c0c04ef18a22211c0298077019d3bbe0c48eed82c605ac7034eeb819608240c54ee98dc21b7c36c80ad0066215a773c8470e0e1c040698ee580b22162771c67b04f6215a770c44b10c13b7e2be81671c12388c7034edd83b6212a76dc44910c13b6642685410b5617f276bc4cd0ba13b5642880ed0cb53b4e32d88509da31f9c47c87e49d9f0a1c42b4ecd8f620f4c4254ecb90a206bc12b4ec9997a333270ace1517f93b1e70a8bfa9d8b38545fc4ec39c2a2fda66bccd715a13b0666b8ace9d7f335c5664ebd99ae2b2a75dccd715913ae666b8ac69c8f391c52f4e439c86292a75bce4314913ad67218a469d67390c5224eb19c86290a708ce1114493abe7088a229d5b38445104eab9c22287a754ce11143939167228a129d4f39145084e419c8227d2752ce4113e538f671e89be9d4738f44de4e579cae2692750ce57134538de71b89949d3f38dc4c94cdd99ba261274eccdd130538e671c89749ca339444b14e9b9ca2258271dce3b12a13a6671d894e9c17382c4934e979c16249271ace3512293a5671a89129d2732fc47f4e9190be1f32747c8550d013a3642982729d1721740e34e899b821bc47024e8790b61cac6e088f51c093a160ef884a9d072114007886f00213a0633188509cff004c4224e7d8b5239ec1f0884c9cf716a42da8e7983fe213273bc52b0ba139d610e81fe9ce71864738c7ab0fd139be0ac88489cdb21743d683d69cd7187c734c7ab0fc1399e3de87e29ccb09544284e63811e01e416d80b29cc3150c2a68e089cbf098413f4e5d8f561eb40ed4e5b8342060272cc3910732381a729c84b00f2076a70acbf31c2a2fd266bcac31c262b12722ce4113f2391466b4e419c7a39047294e459c8239144e34e3d9cae38f44d34e419c7a39044d54e57933e268472ac07d108e135c04088449ca7270c4ec89db1b0e26f271ece3d1c6e265a71ece3d19ba261a71ece391c7a25da71cce511c722592728c95d12be392e02d8847094e015c4224e479c86391c5264e43947e38645204e479c8e39147208a3b1452393c72189dd138a271c4da89a9012e267a721ce111c8e38e471e8cdd1c82) (ReplayFast.packedGroup 6 0x3dfc19c83baa1631f8c6e9868aa15f13047024d8b9efe3b826c9cd931b162192845c059211542b609c813110c542ae5c48669171542a65cd8b9d0cfa19dc43250a7804e053a831c08b011a218a692d04b200934a63e287e69a5734ac6948d2520c53ce642b8e051e721f8c6e98688a14b40fc7df5001a0023bfa851c5fb1099428642784f90b663dea84fc3ad076a061284ec25310a1424e427863b2125426e70f8e04a13316bc0e2884ca12f176c4255095996a32da849c5a91ef53ef60858fbd109542463db842f1021423e10c884ea10f16cc2d69087109941d603c9074a11b04ac0938862a1170e1c0c2508984f2218a843c84f0462071410c5085825a04ec70350839096075c74283d10372380a840c1a720ff0df40c4506fa0de218283ec9b509c226da6b2c3bd1aca0ee283dca610a96298a83cc54710c941de1a8876510ad41d601980aca0e711ec422506f8f7a41ba838ce3b1ca14166423805120b141be4108860a0db212c0da902aa0d72e2433a8b8aa0d3199c4225067833a218a832c1b51d09418e42390431c0601d406a5061908e3fa406980852085417e26e84df1c0941760c188a30315416e029905981063fa282bc82310c141563dd87e69e8306a47a08850a0a706b41be8184a0a315f40b6884ea09f20744305035908e01d405d80d4a07740ec81a504d877a0ee46be8d651c0d412e31f8645109e06d4426504983ba212a7ddc52d1f75411e02881090301411642580731db93bfe1a48eff10ad410e05c80c11c05410636f8f050fcd40fe09a81291c0d40f60da81c50bb540ee1198641109d40e6378885aa06f08b411b8851206b191c426503380b2033a818c08700e202d2817c7f3104a3bea816c8310fd540ae0858e849d1b215c422866f1a663a347368275074e0f6a814c12f0266218a813c63f0cc1409610b884ea04713242d985d2a043211c068888d01a5407e422848111a611f280ec84700a6034280dc84d038a07fa80cc29510b13b9e3828ee6a02f050c70350158a16211a809c7f5082a2182808c7711021403e3af8f050fd1403614b8858a0173c141f087e8a01303644235007909a40142da81c5109d40160fe884ca007191431f884d109e07140fe50018a5621227ffc5a90b5e3ff610b884e9cb7043472d4ffb8b3a168c2d388491ff304340c04ff790b209b414a4ff59092046c08f8845091a15927f9c861105a1ef432288209fe3098414a4fef8da21b1c7024fed8302062c6838d7b1c0d3fae3ae87e09fd3033c4234fe786fe06027f2c14f021e3ca26f1c5290b6217726f4cde91bc60e7c7eb88609fc708a410e822b10c2213c3f988209ce318747384fe190c21fcc31f882910413f7e13f88569fbb088c12d4fdb90b61cac37f87151c093f660fd884c9faf1e4c3ca8e089e37150478d4fd58d461a941dc4fd390a2210c7e8c59d0cb53f3e424834b02a13f3611182549f970ac41dc4fc98ebe1d847df4fc7909a08dc7d34fc5822214c44244fc39e0a1ef43248fa69f7b042c7de4fc1834e0df423183b89f7f05444244fbd821a04444228fbb89a617427dccf7f07813ede42481af06a605427dac105022e3dfa78ec84d1e3a17f27d9c84902a2356c19c8e069f63074c3d885d09f5f1eac41987e09f5b069c1be81809f571b947d4c2e310ad3e9e0fc884c9ebf1d7c7af88489ccf20ac7334fa590ae199c24987630d3a1a1a7cecf9d183d3e6e7cd8c689f473e746104fa19f3a308a7cfcf9b18d53e7660d8e1d18393e6e6328e2318cd3e667cc88489e7b15d479e4f999cde22840a94f97845221341148223045a213c2d485fa9e9f3d3c6194f959e9e30d27c9cf4f186d3e46642839f190d3e3e31d863f0c82213443083e103f13e367a085a31cdd3e2e41a8f870fc13e261dc83bd1aae3dfa7c3c7ab0f5a3e160eb884a9f0721240d08e6e9f03388418f4f7f87260e2c7034f7d8c7e198a7bdc635109d3de626384d91c093dde100884c9eeb212c1e281d69ee70fb40e44f718ec61d947b7c15310913db61e188a107793dae42885111082196a7b4c70310b53d9e42b8283115e0a127b2c28310ad3d8e16e82d91c053d8631d86629ebf1d7c3b081529ebb3b443f08def0ea238227adc45310c13d66428882d1a6f19143314d3590c234d469b84489cd320d47344e8b909e21342df8e8a9eaf152c09e884c9eab062c1058e849ea71bcc37e8e049ea3212c0da8e849e9f30bc70f8c309e4b211c28c851701663c9406a4f4d8a2e188432d4edf8af63b7a7a5c22904b53d262228d7d08913d1e6fd8e089e8b10043b387e09e871c5c7024f41834a16944244dd99bae137c6e8884d04523c9e40f88609e7b15c47044f2f909616a42ec4dad80a2211278fc5a90bb13c5641586df0fcd37ae71087791bd53c36111821d044a3c3478a8f1e9e5321240a781511a0235de6b88e069e731b543658e049e4300ac24a88449e271b247894deb8ce61cda792cd3d1a82380a78acf1510c220943d5884d0f7a216c792823d1bd61fa43f688bb0db21b2436f8f131e42215a6f5c759035e2122792c85b10c220943d5884d0f7a3c943f387e90d923c4c6f58f389e4b216c43088250f5621343de8f250ea21fb436c86c91e26215c79c853f0a5e3cc642483551b953c9642d8e2110c220943d5884d0f7a3c943f6875b0eae1d6479888571092))) (q (q (ReplayFast.packedGroup 6 0x44ba861d0c3217d44ce8999130a187430c8605133a2663e7a861d0c31f3544ce62d9132a18731648615139a27244d289dd13b226d431e86390c4a27344e47c9513ba2763e52863d0c71e9d44e689c8c2ca27744ec61550c7a18e30a289cd1391f4144ee89d8fa2a18f431c7ce5139981e44e289dcc0d2275431e60590c69c532dac7145141a28244aa8a1d143227945168a2913ea2af455c8a95159a2b243228a8d151166e45528adcb0f22b5335e66b912c9d833b048a64ebf9d7e453a75ecebd22c13aee75d9162a197432c5568eb89d6328b47584ea994063aa271cce391cad3a7674e8ea09c7338e471b4e9d9d3a3a7a71cce3919b93a7674e89731d3624e474c4e979d2e3a4c4885013a02642f2792c5111e49444e0f391129fcb3f944244f099e123f6a7d9cfb31cdd44968928848a16b42d442551198efa4462811d02310953fd60858ff49b27409c428502ba056212a7ddcfbb1095400e81d90029ec33d844284f4d9e9a214278fcf1f10953bc628c8ef09b6f36dc6c94e959d2a211a722ce45108d47c60ed884a9d1b357c74651ef8cc621427a4cf4910c147b670b806ca3d7086c42751e9842a213a8f3c211109d479631c884ea3c7198442851e18cbe21428efc65d10a14776317884ea3b718c442751d98c66213a8ebc29b10b147561408856a3a7206c43051d1802221128e7c157109147360aa8848a397053c42451c98bf221328e3c637109d47162fb884ca38717fc42651c18bfa21328dfc5d9109546f62eb884aa377388c3a351b99c3a1b128dbc68b10ad46d62238860a367084c42751b1888621828d7c44d10c146b634788569c43388439b51ab83b2212a748cf051d21383e7078064a353094442851a784b221428d2c25710a1468e2b58848a343093c428519f84aa21428cec56d1091466e2b28848a333159c4245197890221128cac0d3108d464e2e9884aa3231744425518f8ad221228c6c0d5108d462e06b8846a3130a6442c51879c360b2a8c2c29f10b1460e14e8858a3030344423517f801e21128bec68910ad37d634388569bff37fc6fa517b8e0a211a76fc1711dbd45e60dd85bf109936c64278db11b6618da8bbc70510b5356e0c2818102d6058c6ad8e06a2eb211c17a9020a2e721442888660a2e301fc01480aca2df1a8c3d2516d810e023c7014e5f90ae0b8415880291cbd439610e8229109e1fcc4304df59bea43928b5c54b025a21228b4c8490696053a8b3ce230665384e709819aa2cb16a48034e0b9c1624ea865d0cb15ad458e8658ad8a2c3432c56d515f964a2ca28aecb251655456e5928b26a2b32d2c5a7515796962d428aacb4b169943268648b5ea2a743245b05151a1922d72863d0c7182943168628c3aa187430c63050c1a18231c285fd0bf18f1453e8658adca29b432c56f514b964a2cb28a4cb25165d451e5928b30a28b2d2c5a9514396962d528a0cb4b16ad44fe8648b62a27b43245b2513ba18e305a89cd0c7183144de8628c3ca26b431461f5133a186318a898d0c118e544be85f8c7aa25b432c570512ba1922d9a85dd0bb1959390e7218a5ca17342e464e50b7a16e328a723ce4714ed44a62ce859f0771449e2bc85731c11449619d813502ad448e08181151c0d34661dc83c1055a3464431512182d2011c82e511f8dbe184c3f3511d87420e94703511b80b21c0442c51198efe1dec772cee50301445e01980350d0d445602c838703014436424809b2219444e427808f03da44468218216a21f212405a910d83ce0562885cecd078a1f82884c84705de030406a51079096075c7ba8ecd0fc144160138844a20714b4295884500a23bca880c52d1089371e4308dc71b92207a87fc53d0a52382287ec6dd10b543ee4258e5300f2079405950f980ee02b287bc8490ebe168c2b250f5909617646ce85d0a1e703ac29a852b108a21240168077015943c63f487bd10c143be6fa8e08a1db08a44304e759cea2132875c849029e045479450e9843a095a873c75f0ece0ee2872cdb11c11438e296852b0a6221140288182a1c337fc70450df90c2102c4274e779cee212a86ecd9f1b463dea86dc0eb21b301e405650d78b52176a86ac4f109e63812869c11b1089434623f8844a19f08ac327884ca19b21347048f1b0b8217f2753c289051a218a722cd431a8e035a74acd411a8a035a71ac0ef0a2a211a6c3c84b0bb623a42e94e4f9b3e381281ac847206a0354708c0c51c0538ee42b811b0216211442484930ec61a22728c1b50382213430887bd1c9b3c6c2fe4e3f9c7e2752723ce471c87390c7268e3d1cae38dc66e8e391ca238ec705893b126a384451b8a291d46026c4da4e4d9c9a39047088a371c9e2752726ce1114723abc51b8e4d141938fe71f8d871d46275a71fce3f1c1624ec71d8e511c72337471b8e571b0e26ea705ce0b1c6a3a4c47e88fb1d2a2434438890e9c2338447228ea513ce279475389ff112e2802865cad31e822b52864d0c9109e432c4288b5b044a2d62864d0c910c22d6c3268b58a1972d6c81d8b58a1932d6c81b8b58a18f304470d8c12a18b431442c870110b54316862884705ee30e2862c70f1871430e62e8e2118bd4306637907718d942fe63a8e2518ed42ee6548cab217642f63fd884ea17732ac8098ca8a17332643d68c9aa16f327c7828ca0a16b06d40ed50b39c0e) (ReplayFast.packedGroup 6 0x213c3f98f271e5616f486e90a2a503216c4258f8700f21c14423527f8b6248ba80dce7b2036213a93ec233203549ee4239043231949e631f904b109e08cc73c4ff39efe39647f95277821e040481f921d1f7d49be0d7926ea4eb33dc43152738afa15ec7045271834e49be231825a9f8b3f1408f884aa4db123424b884524d2215a935c25d230d49a642c82b12481499e19b926585620efa931c85b1e563cb2925c75f2495498681b8860a24f2a548938a92a4bf215c1588fdea14b21cc08b90a4a4bb13042678f2b10b5496e01a810302260454422903f091a3eca92cc59f24af0924769525581463e12929c4cb099a36b44235251926a00d449b524f95c64264572524d990e3964642523b97962f2491d869110c93cb6796885aa49741dc3ae91cb0066215a80bca63026e2982856c3cd2159422613b90889e571c547954f579eae405a924ce191fad491e0518e84a48b041c9228d6d1c0d49160838d771cf1490e04f9004a483216402a8ff0a47f21243a787e31bf2468a91ec9e70186279291dcbcb0d2e2f2291ccb9d04f62e6a91bc09f246b40146b98f769e5b23c477a4ff19fe221626cfcd9f1e59419e3af9077021640a47af91cf0046419a7d3d03f1f4d434642290d111aa465a919c7bd214548be3a6922ea46306dc742522f8eae3822824c1b7209142be26790aea45b215c3a687e31bee45f2915c335067e381a911ce4b00b2014491152299c1216c42b891c6a44f042c0c052258fc237bc3f35223a0e6199c42c52218dc63faa69fcd3f1eed487e424848d21ed48761a3833d1c0d37ae3d787511bd5481e42481a30312481c8e74cd382be334c43150ad84ca461a900c8570dc6215c333875d091e4802846d08d215a381a90dc7b90e9a1f8a90cc74d0f861f9290bc84f1dbe471a90acbcb0d262f22907cbad17523a6490752138f721fa2908d04323d5483e5e08bbd17ae2f4c8a7914d180e30147498ea118a6458a86fc63b0c8a437a902d205109148362518864a417101c206920990c218fc42752079a0e381c19c8d710781481681f91cea40700b442252018d3e37d28ffcf4110923e3443e91cea3fb2124019834f239547ee4288463234147e677a8dcf1d0d47de15c8856a3eb1c0442c51f39baa0dbc0c44fdb976e2f42898cbb717993e565c78b9e9d3b3a745d24e29971e2e928a8d1511c51457657c915ca2b72be48ad5135a26a2ba2865d0cb15d13e7e7cf8a989e9f29fc54c4fa19f3e2a7a89eca7f153d432652a8a669d673acc5364eb194aa29b2897d12f1d613aa67548eb0a2ab455474ece9d219244f47d08f4f1f2a44d689a8f9b9f363e7e7cf90c1a1823ace759912f226138e636f885aa25f38fc89750e9a1d22142705ce0b1c713a8e7058ea29c7b382c71e4e379c1638da8aace0b22a93a767058e9ca193382c864513d9c1644f27d0ce0b1f413d3e7058f4e9f2b382c7ca51359c1644d27cdce0b1f353e7e7058f9ea183382c8604eb39c163aca898ce0b226144be705912ea0e3382c8384e3f9c1638fa85ec7970d0539061f683d89c7b38f47204e379c7a27ba751cea31c6d41c683889ea9c7338e44f54e379c7227c271fce391c7d42ee85d8cb0a16f323485b4eb999163ae2899d1331905458e8b18c82a27344e471b4e93a272312a70acbdd1c2945865ee91609d332f6c8b04e9b97622f1266ecbaf178945065d88bc69c4f389c5cc4e2b9c562e628a3d1472281454e8a39152a25744ac8a94e9f95e62c1a85fcaf31611335e5548cd69f272aa47c94e479c8e2a42757ce47151d3a967528eae9c83390485f4e399c722742838ce3920e1395e6598cb69d2f243474b4e33921a38ca861d0c3190144ee89d8e569c6f44ec6264ea1a276311a863d0c71889395e8638c489c7338e44dd4e3d9c7238f285dcca7217542de64990b69d73324485b513398ae44ca8b1cc55226544e660491389c2b2fc470a516197de3852763cbed1d8d453e5f58ec69d8b2fa4762514d97ce3b12761cbe51d8544b65f18ec2a2ab45545d04e9d9d3a2e428aace9d1719389e5bc8e269c572ddc7134e3196ea38c2717cb731c5d38b65b88e2ca19343247154e2996da38aa74ece9d1c51432674e8b6ea2832d248a05153968e45028a1cb45228544fe5a19142a28b2d048a25159967e45128abcb3d22ad44f689e9158a2a32ce48ac4e9d9d3a454289ece9d1675451e5919146a2572c848a35149963e45227cecb1d2291452e58d914a9f472c648a5515d962e45728afcb1522b93e867d0915ea2b72c448af4e9d9d3a456a7d0cb131d3b3a7457b4f4f95f63a7674e8ae69f2b3a745754cd7957e335a7c9cac119ad3b0655e8ec0a18b2aec7604ebf95723afa89bcab71d7d3af655a8ebc9d772acc75e5135a26a3aea865caaf1d753a7674e90caa26b2ac474ece9d152d3e6e54d8e9d9d3a29f27cfca811d3b3a7453250c194d23a7674e8a529d673a7452b4eb7946a3ada75aca331d6944c68988eb29d6328bc7594e9d9d3a3ac2898ce9d14613abe5078eaea17f28347574ead94163ab2755ca091d5944be8978eaa9d5328147554e9d9d3a3aa2897ca071d3b3a744f44e3f9d3a27b271ece3d1c7d3a8e7518e3e9d3b3a744e7507193a63a7674e89b89c17382c8384ec999723b2285cccbb1d913a5e47d8e969c6723f474b50b7a16e38cc85c5133a266)) (q (ReplayFast.packedGroup 6 0x4a2622d8861109a1ef4867878525123edc4258f0d0c0e213c2d48dfe9f6f1e143c5878710c21ef4867884701d606bc03c8ee90fd61f9c83b86071f6e4b4442787f320de37b496652d1908e216407580791fd2013c029918d19b233e410f82071a56030443191f123063a347454fb7803e3edc66a80b4a3073d8c83a4f3f90a24a9c428822910c20874427822b21ca211c42d86fd0de63cfc03c80771096211429a902325713cfe37e884701d61e141148861043a213c11590e51dd2463479f8fe30fd63c9c6f68f2b25823cf42e291c69af335e48c152cf81d6211c382885aa54f439440852c9a5924a9a966d2c125973cf42dd91c69bff213442788610fe61ef483791c71bfe4702964c7ab256a1c1442d52c79e563c9a962c7e711ca1faa961c851234e22948cf4e6590a203ac73288a5234d4b063ba87851c114a26426861125121f9a95fc7b90fd53cfe42787bb0f723d4c79e84f923b14a9e9538f3f257e1c1442d52bf90a2069c42380eb234d3cfe424861d1e7e1c1442d4f3f90a2211c0758f0d109e069c8d0885b08b63cfc4308859219e1fcc02c8dc7204242847a952a790b61c1495a52bba19e218295ac8511096211c07580791fd2016479f8858a1ab435495a92baa137139484d8e029ee715447b952b590a2068407891a7234222a443090cf10b64ad442687bd254e1eac7868607109e1f9c3f987251e4d4a9e42880f1034246848d388a910b623749534e8b90b20ab41df8d2123094a9e425810b0342211c953911b03154a9e425810b10c2433c4238079231a3a149538e8aa56b218486780f121ca087495a8ee70e464284793910f8f763d4a95ac1a101e2212c08588dd108e01e474281e31fd24ad48879077239d443e425810b108e416495a805900f221148fe88591dd23a1442b910f0d3a4a0295ac84b0216211c82c805900f2211442c8ee91d0a4ad47d252bd8cde37d2866c4c509aa38126cfc85925524054455900ca577435495d8851034e212407891a1234e216c4548861219e367c3d58f0d219a43946e38f5321423b9a6cfd0d510b623746cf50cd90c221343de87e70fd23c4c392874f0eb243347934d9f90a203c46cf50cd8fde433295dc85101e2216c46e88490c3a367e42d8847109601e47f480590e02216295cd2b91c093a4e5d48bbd17b2453c6038e9322c6314c7508c05229a2f4c5ea8bcb17922ee41478ba31c062e7413e8b9a9bbf377c6cf52b7806648748e54f738a9e3822745ccf919e2344c68682391d163dcc11d52818cce445a86ad0d525024adc382885aa56f21440d0884701d646848d388a910b64adc4268607109601e47f480590e02216295bc861219e216c42380eb21ca087495b884b0dfa3b9c8508f5325733cac3dd8f26a56f216c42380791fd201643808858a56b079495150d5a502212430e90d51096214442380eb00f23fa402c88590e02216a80ac8592312406412e92a89a37403480c8ce31a36218a772c0bf22d94ac6701916d0372401286ac70510b54abe0dd81b51ef54aa6046808b1d4e45b288ecc87223a3212940c85125020684954884b0f564abc8d091a711523c34430884f219e1fcc8178dc711e621641c490d503023c8c7de8fe8a1ab392c02c805521aa211a957c0eb108e1c1442d52a990a24a040d0810b2552469c95792b121ca216c40887050e020e0c7728846a1ab1be438590d51089371e43087bb1b8e1f9a86ac8471c0a43542629014a5671c0442c52b1a5024aa495788510342469c8d088a910c2433c085884d0f7a1f9c3f4907711de215c01991cb25134a2442d52af82163e1c03c88470e0a216a955c5c31e2d4aa642880eb108e1c1442d52a79e1a0814815529f90c2088c427528190a22124940929f254e212c3d592a9108e4aac8728efb11e6216402c8fe91caa4ab603b910123214aae42881a7234d4aa6382885aa54f4a7c953884700f23fa402c88590e02216a953c70510b54a961ca838d1c0d4a8e059887901694a8604782d901654a7e42880eb108e1c1442d529d80fe046c742529b8042218a94cc84f037a4a5e0b1908ea52b0dfc42c51c9a392368c8e0529390c21c643c89056a5232e241318b8aa51f2a540b68a92a5034a04428885b251e218486781a7234e03ac3828846a51f214481b81a7251b116c8d2528784c201548bf50dd8fee1dcc4085281a502216c42881a710a246840758705108d4a0694090dd10b62134424885125121ef422d8860a51743d47a952898fd21d643a7845b10c23c4c86687ef0e423c9a86ec85b10921eb43e987ab0f4e437442881a708b646840758705108d4376369884d10c2437494491c11e361fbc3908f26a50b367494252899096070476e80790e0a211a940c84925021d7c3f187e110a21eac425884d0f7a21843d487a70f8a21243af9289023e4a2c03c80eb1cba4a1c73291a104463d040bd884f23463fa42df90d51e361fdc7bd528b90b61c144235287a50e2142944c85b0f56212c7c380790e0a211a943c7bd08b6218283cc54520f14a166cb90a2a503213494087ab0fce1ef4430885b10a2116c0d391a101d61c14423528190a24a0407588470e0a216a940c8511096069c42691a1234e22a4430885b0f7a399c3f390770ec6215c9408107023a2004942837f25054a16426906f1cb20efc15892838e02216286ec861109a) (ReplayFast.packedGroup 6 0x4c3c71b4e9da4a24c3c74e5139a73244e2899d3972265432692890c8a2c74e5c8b150c3a72e430a750d3991d41431e9cc90c69f3f4c3c9288f9ea26b4c3c9289134a797494452c53c9a4a2296a721ce4314e94dfe9bf884aa78f35ec6868e06a78b1eac8c850efa5763c6c877884ca787212429690f6a7830dfc02c81851fce041c9a0d34107714efe380885aa77b18948bc81b5209621343de905f21454eee3be877f03014ee678283f30fc54ede29d811910893c86790803510913c2e81b88610c8a18fc4268f0b109d4ed67698665257649c29d9d1091c054ec642683e31ae239e278bcf1710993b6630e884d0f7a3b629d7c8510c2a364a9d6c07923194eae02982f51fd14d6672584a926b23fa29d4cf050f7a3b829d3ccfd25354e9642287110e2a42bc8cb907309de19c46d08f2aa74721843de91d2a57b215c24992bc9aef36046bb53a18ec6439c42b8703056221629cfcf7f26e94e76269852d0bb9337e1c9833907813a0e5e58695179147468e88e8319be218a707c2b7004a383a9cdc85101d647ea898c101021e381a761d12d1d864c648984ea59a06381a724c34b07713c0e17a8f0310b549a694a92689c8f39542e79304a2f307048bc884e9d5f390c7578a7b14f2391c530889f14c538f69878e3d140227fc7248ea4a6332f7c98c8be0a733309461386e110b54e5e63f8f3718f9390e7219251949e3f14528530f926e4c3c42b92511092126c49a530f926e00dc49a4e4794e6391a752ce371d494a46948930f10ad346666c8cf91a314e5679f91a6a727473c43e8e6ea6434a3c990884ea723031427c8e031c3a3d4a9c7c7bb0fc5346e046808b22da34cc68d538d8f7a447a9c5c07925e2216a9c2c1b927093fc61588ff110b14e265c4826917154446888884ea70f17d46958e789fe3014c7f84cd99fd233648c65385810e40129c1c63b0cc9362e6c588609b87465c8398da11b863caa9bfc0831f09434e02c848d21a6125c42b848d26fd4e066779004a6ff21140418499091a4df6422937b84c245fa918c10724614de680688ab23114bde6b292f707794dde6688862a6eb0ef445783c0a6e7279c27c89e49b4f47646d391c69b4b36946d48f7aa6e321848e492c6a6db4db4427536f80b206329b6cf3d238d4dae0859118a6d33eac05653678fd223bc3f35365820648c29b1c10b22294d86891935f9ada39e2778d2eb1de14d7697e91a326b7215c83b933aa6b30bd442c5357820e3a1295dd03725754d5642b86d910b54d4e179916ca6a34a8c05986e11f494d3e83b875d10ae4a8c01981ed1f7d4d363088e66a6970bd4819534987c639e2983c345260d4d1e1b9816b03094b9e97388470e0a216a9a2c1071efd4d0e0b1810703154bf642492fd23454d066b283bd067e4bda99fc5330ce63882958c84d05fa0bec9584f1d8c0a16a478e5049820e412294bc84f03864a5a99ec84d0c221f548e053378eb24cda99dc2b106fe0ee27e5c3491f9543be872821d21dd4ce66008f0717fd397e42b83491cbd49269248e58a66f18443de87a70fd94cd60b5908ea667434442c5331973a22b45cd532f971209c45c5532d843a467a995cae322f22b92994c525212d4c9e30e9190a64b279c27a89e4a647298c6958a60a6432a5476f8a92a63f3104621931d85fa0bec70150efa1de36c47f18df91c114c6e4da8091136d4c665e588b117914c5e7958df2a62b05a40258184a62738cc2388e96a62321440d0846523414c3e5c4866f17154c363a9930b8cda38827b2d1d511563d92984cbcb17920a4c1458862a60f0cec70353059096042c7c252ed80664bb26f9cdf3209d48a6914884e9be737cc793530387ca4012980ca631cc2298280ad01510ad4656975904323294bfe7738f531c3a410a97ec8d923394bee71984731d2d4be682192f4a31f21248c788df23354bde6c08e06a5eb4024440918ca5e746744719198a5e34b5c380870520662162973d2c910a203ac97352ef89263c8442b92ed85c202b2975c2ed05e2380a94fc7f70fde4a7a877cdb121dd4ba6789885aa5cf21440d3846523414b2696b92c8a53700c494d52e590ae0abc1df92a51a46358c767510190923c84014910123354b8e5e5829117914b868b680b2a5bf1ef48e052dd936a138c4db52db9a62410a953cafd254d4b66426916d200a0fa47014d699ad2381a8ebcaef15fd34861df8d2123ad4b5e383885aa08b06e482251838fe61fbc728884ea5574aac426502d9f4a2162695ce611c4a3d5a953d15f22ae38b2967cfab0da602cc7028e1f22d94b26964870510b54a3642881af25194b269648851108e03ac96150cf8a6a211286ace1d1c094b26428885b259203ac3828846a5ab1e1c3c58859056a3db2964c851259206bc42d92d521aa468422d8861219e1c1443087ab10961ea43d3884700f239748c68207109e1fcc8bc8f7b238e13e479e8f2b0f723c9a96ac851259243540d7885b25aa1df496792a70e0a4684426884708b621843de8dff109e3c3442580791a563ba48c6902d01821d748c18856a5ab4b2442d90d50e0a3cfa969c7e111da1faa966c34f1f9549961a792649bdb044c85352d180663d8c05652b5856600bc70752898092013c4314f3f90a206bc42d884701d6468422d88611e7e4a246ff884f1e1a4ad26ffc7f310213ede620871d1885)))) (q (q (ReplayFast.packedGroup 6 0x21248188e490f0e21643c2877510163e5c22d885b10c24fdc9648705100a211c9c5884b21e64e543f392250f763bf494553958efa1e2c42490311c92202c7cb885b27ee4b2438288472716212c96b8463035e18649ca50f390961c144238861109206bc36c86c90dc23ba439088571ea6395493291fd21e6361c79185b70fae3f5c82b53618d921b4c70252c988c6093496453f790b64fdc0758705108d4fde3be8f9710b61e2c42490311c92202c22d886127ee1eec3dc9360a7ef216c36f87e70c3e4fdc42553618eea1c147a988472716212c30f8efd21e935de08181151b0235dc9b053f790b64e2c3828846a5231b6442d4f979f2e4a42876c84d071643b27cbc0eb108e1c1442d52918efa21240d790310f160ee483b878710b24b3442b880b1c921e143ba92911f2e21843dc87bd109a216c36c87e127ee47144258619235208748729228a38b216c9c58705108d3e5e9488f0510921df40d790310f160ee41a190770f0e216496688571eda202c724838b1efe386496087c3109a08a481f91a91cf206dc42586190fc21b6442d529190921df40d790310f160ee483b878710b24b3442b880b1c921fac36c885aa7ef4aec32991a8a1db3dfc81f81b71cf140c63ba878710b20ac442b9031109a43b4232885b10661b649fb9291108e49fe075938aa5231c1442d53f790961eac9fb50ed90b620cc876532fa65e4a444224e35a27244ec8b1cc5322c543b6818884d0f0e216442d82b110ae1dd487686d9101638d442393f701d64e2a71ac70510b54fde969874d10963bf49fb50ed8f0e216442d82b110ae1b6442d90ed1c6a21240d7927f04b537368b48d611e514b1e43087f3258d4fbe29c853527f744148e550f9804e43e293fd27f10961e1c42c9031109a0ac442b93fb1e1a213a9fdc7850eea202c425860727ea1d343e187eca14f3ed4853527f90b643b471a938b0e0a211a876c78710b20ac442b90ed108e49fc9fd93ef01d64e2a9fdc84921da211c0d780eb04b54fbe95d878710b20ad4402885b0dfa3bd4818884d27de0ac442481af0f0a1dd442593fb1ea63cac6e88dcf1b9a21841118f972452239c8e28f731be23efc01a917ca7f7212c4059031109a4fbc42481af0b5a4fec30180eb262149fe36c885aa1db1c1442d503190b640c438288469e131c1442d5031a0621194424885b035e3c2441c882721da4692784c80b100a3c229fac84b27ea3822784c78b0efa4fbc42481af206211941e087850eea3c24425927f27e246947f192bb043a37a4914527f9e12212c42481af20621864075927f27f211949f053f98f0e216442d82b110ae1b6442587850eea48a49fc874d1de23d4a93fc849206206bc23280eb2576096a778c7c10fd94fee4258849237e14e429a91cb004e21129fcc84f109616cc6d38f7b0b0636648c951779e562182784c0eb271540c642493ef035e40c48e591cf1e1245dc0138844a2ef1e1c42c885b0562215c36c880b10660acc156877522ee4fe4075938b109614d430c87e1232246fc9178e550b624bd49fd884ea7f34fe43be81af0f0e216415a885b10660ac442b86d922ee1dd442585351de2213c93f902301d64a348fd92d71e7d3c2642d8705108d40c6818884b10b64fe43828846a7f303ac9c552bf8e9a4afa9dbc70510b540c6818884510924edc3c3885910b60ac442b86d910660acc15a82ad0eea1eac9fc93f71e1218643f087e71e4646448df90f5245e3c1426991f90b6216e44238e35109e4bd473a93fb817a02dc81453f9a2ee211c075938a9e13216c38287750efa1e1c42c82b110ae216c41986d910924edc778884f24fe211c07587ab035e203c96b9394a06321249db878710b2216c15888570db220cc9f781af0eea044c4398fbf20623bc4427927f22ee3c24423527f90961eac735861f24fd3c260758077234e07b405a4ef19096216c0d78f0d234e1c140758846a063044c42587ab10e64edc3c3885910b60ac442b86d910660ad430c87e71e46464487a91f91c6a145c2889031016a211c0478ef0a49f2b8c572924f0b6a213a93fd27f237d4a3642d81af234e4a340758e3510c23c2442353f790964b4c303922f0b5646fa9facefd27e716c48df53ef8f0e216442d82b110ae21240d787850eea41dc1a583b110661b649f7884b1f5e1eac30386190fd6213440293f1a34a4aec10e822924521ee443053efa7de45dc42353ef81d64e2a724c1af08ca3922870cdf321c2413a9eec69d27b94fb6419885aa7d7323c7c88eb8a7d32e7433d8b9aa7cf21342d491c2a7cb3d5c53053e38ec63eba9f0c21d04b54f7e02888450a5a488a9eec37b10b14f6e72a8fc50b963e129ecc7630dc61f829ebc63b0c7e21341f08860a7ab0ddc19f83b8a7a739547e285cb1d094f4642681b71d0a340473c53cf87760ee41bb8f7ea6833f9c0c28d0326814f3679b83b89d6f341c6bb4cd7a0ee0ff43f0515590a2188c769530fa06e08a48f1520f8b320d2c42453c783164f1c0c05399815a3c8487b537f9096046c9bf5397a72e4e649074e93a7324e5c749513ba73244ea928d251261e45527cdd30f24a23e6a860d251261e4302757ceaf19ad3e4e7578f929c174c3c7054ea3a61e3a8a838d30f20e138fe9878e3e9f434c3c9288fa09d674c3c7594eb1a4a23ac2897d30f225d38f671e8eb69c6f) (q (ReplayFast.packedGroup 6 0x4a646c55259839e0f3c76687e71e0a3b4c332846324b2191431d90df10c23b84427908f07263bb292ccecd0fce0f3c0e787e10ebe3b4c0e98f0519ae39e492c948788c642040d3837d1d6e0f0292ccecd0fc23b4c231927101d6496442d884706fa4e82a42c8191e59520e9c385eb10993b5e76b884aa903009c056546ba8d62122a3fc0eb1da950dea1b852b1d09421612294350c3220b46c99475109e193c119884ca0d321246f690cf20d15176a2e9084a8fb09047a08f0b1d0151ee2698027108951e636586cf0d9a51de83a8856a8eb50d412291e2a6bf3adc9af547390c23d4c3dd871520ad51c67e08f6b10b54f16311884b0a5a4f12a37cd93109d359e1c28373207e381c7d38d67239d51b630687c50fc551ae8919204a7030e6c9c04f618c1a3d82a34cfab0165519e2cc86231d0147de2cc91fc9e0f3c1c8fb546580b23f9aa31c033016134ee7bf8d8b1a7646d29bcc8591af636149bc54619cc22142a2fd3cf1efe22cc1e0545d9c4a3dcaa2dced31e8245a2a2cc8391da5515e7a081a11da55156776818aa8a747ac6c18ffca8a3449481f93c71cf1513e8478d4723d551365da93311765511ea23884ea89734ac97952279e8216742d1884900b2489aa24c84700f20b7c93d4de7909e379c3fb936ca0c3211c83092eb05e201d497c54478fe618fc7bd54459092123c248885706aa472aa21d009041e0612834c03320d2215a6efc861109a48cc3de8ddf1e4d5106a20884ca41310242079208a0d33c84013906920e5510627290a2a733212424990f6a43f487c9cc4dfd9bfa3c9a96fc13b026a4b7aa1fd069222d4d662529358a50321247379393239e215c83b86d9250150f60d791faa8771f44a1cc555238142de05a8d3919dd430e86190b69c87390c54653c99c862a2a71ece3d2791464e0e281b5232550de29d8845024a14e4425543581da211c28980f110a14b3e36492cea1631b2c85853879e0a4e1a8cad195108d49de93b8848a48b3584922539f88aa4e7a9e8d3d110954e4605d9390a6b34d6442352798c8a49e2852d0a510914ade95b8848a3ff168c8ff51298b3a44a2946c079251948a62ce92289e033c044254fcd9f9a21427e8cfd110a14d969b2884aa7574eac4235231a462212a9e1c61927854ad60d892b49bdb37b44245049a092212a880c03322014b563be92d4a5df1234977529da53a212a93ec5e324f9487e312921e9bb34aec6ec4cd78f5a335a9c9d39310914bd697a88469bd714f46f552fba5f62112a19c7e30be646629cfc1a706fa4e7aa18d099211d4bce9798848a85f20cc3f0542da85a3efa7cacbb917763e545da542d83ea1012a15c63f1db5375e426863b1bad3c7678e884ca75f214441493aea85346d445391ae9baf16a46eb5427a84e21427a1c7131e85509e2d186151da542ae99790ab10b15096381885aa8471d8c42b82b110b61c0c42c5421909200cc09a833d1edd372e424810b1b953d6e47787e70f7a3d6aa0fc7ad0842404c40852ff8e0a4bfc423541d87720dfc959541b90a2145ca0cc8510c76478aa0bd03703e649e443054158ec6188c3f054139e0a1faaa08c8510a2e18947694edb90c240dc76d540f90a2182c32291e2a81b1c0442c540b8e022162a04cded1091501e7a081af1da55016571917915c9500e08a83d504d63e02a00d3f920094be697c8846a7ff218476d88c9236134e60568d3901694e5642681b527294ff69fe83b89f4f3e9c4264d2d815a02d46968d3919dd3cce6eb8f33238544a67a0912927fb23241df4f3f9bb63bea946c84b1caa01dc8679190a0471ca442d4ef18a2e216a9fccf0507ea1f9a6f4d077241e1f826a6cd4d06864f3a7f1c38b06da3db27cacbb326623e529f8cbd51d8e3b1499c5381873a218a678ccf127014ce69f59339180a458a96fd2df10994c4683b920f0fc5384605d8e10a4533d042cc92cd109146a67639163180a3b168a68ec526322f3a8e2c7f727e93f5e3dd86cd0fcd36ce6d98e08a46748cc4264d87909e1fcc8e34ee5a026423a76bc5351dad416e82d88469fa320f47e84e478f5a391a677ccef1c053c265418a8514f2405c8644dd7a382375c8e152c98fd623a43f14e61834246826b8cd731ae23b8297ec8291bfd44ee4238fe920120bcc8215133909a11948188861045244cc0d98599234944ce89990312276212c3be87870f161e143ba861d109614ac426886107c208a497e90770696468c73087ab25914bf6425852b109a0f8411488590f564b248df8e771cc2401c72a81a7011e021c0458cd508ca3f2c1e083b910ae0e741cd82b325fa418c784814b108e03ac9759289015a462c16f8ee4a26740c489d884b0a56213443083e104521df4232878710b21e2c3c287750c3644cc3d592c91cc2069c7e58857092e1d8c2b75133a06206cc2cc91a4a277216c93f8705108d4eb642380eb275944b63828846a2730ac41a483c29d333a645eb914f180e2f4c8a68c0522722f3c8968c03227644cc6278c52a51743b41e04efda18632229e5c9b5011226da75aceb527954b2e965884ea72b45b480250f39e4202b2964c84b0a564fde80d91be9f2f37d495e91d784e22112995ca950aee2a4a8a1d13f22862cd47d1932b23ad458e60391391d42458a72fc48d092e397c4224e499066216a965d2cb1c1140c6404877d0f16) (ReplayFast.packedGroup 6 0x3d6c21081cf07a2075476693a70dbe216a9d3c84d274e45b47d5861910b64b3c9c953a7909a45b47d58619286a026c9d39393909e3ff4060917b10b54e9e6c990db22f6216a948cf5b109a108430c81cf03a60f440ea83cf1d9a114c94893a7272607b493090871f56527442d92cf8db24b3c77488570b6621248b888450a5a13242ee549da93a45ec42d549d8c32495ca1a845328fe03ac6c9885b1dc21b641c58eb7293a215a843c6df10b5527683f949ca4c3423c7fe8eb71a7a113a9c9c84d0c324014842930f28d313b4a3453a7a522114c7ad884d078a18640e981d5079e3b3478281f520164d9c42b93a725463eac92b9463016247f40148f210eb22114695852d233a41fc75b939ca5233d6c4268421078a18640e781d307a207541e78ecd2522215c9c988a707ce3ddc9d38fab22da498442d9171259e3ba442288490a5a13242ee90870b663bb44275261909a229c7bb808b011a1864805845324ae49849ce861924ae50d470f907708a60e747bf839b10b61b243698e0519da41fc8438ed328fe420442394371ef21772676c16510c633b41be83b8a74f1b7c42d539388a6213430c8e7928fa421481b930f045208d49c98e8120fe4e747bf839b02ca4e9c28b885aa74f3eac9d352918db2216a7adc421078a18640e781d307a207541e78ecd1eb64a4442b93671e0a1ef4430845323ee18ec81b8edb292a213c8478ffd2752362c75b8d1502e633ec1cd8f710dc643f40594f718c321f8466b94151ee2473c42481b1003e218a8fbd1f7078a3b3430c929110ae4d9c3de886108a61f143e18f051eb610840e781d307a207541e78ef921fa1f8466b94150eae212490393a91b1649bc69a8e191d0248bc7a091cb239e50248f980a128ba04a475b8d0b108a14d484785a927ce3cf42ee8d9728f6136c4238e051a4e1ffc701936d208647b2903c84908a61864a3e91cb239e50246688f21005e21148f9853510b64d64903907320d2465c2ee866b10b236a470286f51a31481ea3d84c91a323a2442c4d19908e4bd417a837b1a3147ce8f9837d240d3be68fb83c51d9a1864948885726ce1ef443084530f863d6c0e983cf1df24f6437187e119ae1d5c86794930a2e216a867c84928fa472c8e781ef28ba216c28b91e30446521c42785a9219e4db42688ddb1e653be60ea8f5b015a02cc8fb929110ae10841e28619039e074c1e883cf1d9a3c143de886108a6216c36c8cd7282a212477c802f108a3c94a3e8cfd239e3da48d7838b0736423496b885b0e0a33627b4c4531a7a11041e0837b085a21647b4918c9e4b2124430845301661864a4993ff1b1649bc2888d3d1e4a3a044238ffd231a4bd404380891e823c0c42c93e722d64a026f0cde123c947de9488857078a18647668feb0db2216aa4ac8610c7640dc76d8d3d1ff94f0e7d593c2a73f144442d4d279c3e349c17791091c0a40d42d691e4a5234a447ad939f2716211a83fcf410b3241fa9cfc51110b54a467ad84210c32073c0e99291273e5254a3e92bb0cca47dc8405495a11e18ec2319492a73f4a447ad83c50c32074c0ea83cf1d9a4e7c75b8d15292a3d049c985991f5a118c1be927119b643c49d092531c721f843f3855d0ab213bc2f385dca7434e9c7d587e110b64e849788846a1e334741cd90e721e152569cf8d1525223d6c2108619039e075433292bb0c8a18ec7fe886119c2216ca4a86df0dc233dc9515495878a186433292bb292933de67b80ad07364a6a9cfd2911eb610841e28619039e074c1e881d51d9a4e7c6778665236a216a677cf4119de4e4a8dad2bb0c8a18ec7fe886108aa4ea48da911f1a7a4a8a677cf4119dd4e7e9488f5b08420f1430c81d303aa0f3c766939f0cca3d0442d9425109233be2d18463273950967a08ee90fc21584a4c539d86fa4dd29cfd2bb0c8a18ec430884f08aa35c477652919eb6108430c81cf03a607541e791e31da650647a0884f29124a4442494991dd2216a7adc61903a6495c7ad8857273e21241a78033239552664248cd729314e7e7ad8857078a10840e781d3079e3b3430c9435210a495c948939f0b5218ec33285991f5a03ac30c8847273a211402a870d10b14e7e30c9435210a495c948824d1ffa4e7c3de86450fd2199483b875f0b323eb499d80c910b25094423539fa10a1864a1a925725224e7c80792989a7b351469e8ceea73f2184847939f109d470e3f485eb23454e7e0b1939ea523509c8f194190c8a213c847886108a63bb494c837d1ada4dd27adc3c51d9a3d6c94894149eb7186492b81d31eb6473c66b86d910b53d6e1e286191d9a3d6c7f586d910b53d6e7ad86d910b53d6e42483c50c32495c84294350842073c0e983cf1d9a1f8466b87e729161d5c7ad91cb1e0a4ea43e2945d1b163adc094908f0b52506431d91c3290e433c6cb885b1d0e4f747ea50cf8bba009c86752619cf2473c78290770fd14d7e9af8eeca4af50d47a09256a10b1864a3a908524c15276424903f2725526e2d985dca93300cc8e553c3815a45c40198f21278621129fcc0b3200a3eac9fc5497878a18647a08ed31c72525693792591091524e33291e31e82096aa48cf410342477aa47c84d205239e47ec822f012a218aa46c849034647f29d3d2a3274e02b2a45c7bd105a1f9aa44c233206e21343278860a533213c430840b08a6))) (q (q (ReplayFast.packedGroup 6 0x38f4537529193ce48f49484ddd9bba45327bccef11fa147fe7a085a323fe35548e54ecd9ae2473aa26c10d23954e5e776884e9a07340c682908ea03b0bd480e4ddf909a18346ef51639a262eb45d48bc317ae453c70a9163272e3014a268ecc9d9721442328ecaa30b461480682ad251150de75b83bea1030ab4159902899db40fc69f5171836a527642580791d09421e08a8f00a4c31b64a0a4fc9a3f63f2273ad03b23bd4b3e0da8e52a8df0f94731808f286a477c81d8d249a7f34fc73c4feb8db23faaa43c079109e06d473c9005272a444c6a180c12301525e42d8c4f1f6e46a29f2d3e514c551a6a1a85171cc64182835c45728bd46a668991a8a65f01640c24ec3821651927edcfdb1d854f2671e9393249e42ac6898a6f150e2a8489b8aef15fe3e8c7518eab1d6a29ac5418a9d1d762bb457e915f228a38bc5ca884f166a48f48ab8e0b1c5a3aa45c990c917523d3c5de90cb17b2456c70a91511c522ee48d4cbd523513abe42781bf280b213c05c8ffc9c9b39344264f659eca215a7c9ce431f2650144278eaf26562aaaa02ce43251e3e4a721ce3d1c8629bca02884d2792405c53c54059c7a390c53793c920f629ea927d24f280a212a855d0ab10ae4cbc83588589f272a947c953559e6e4b349aa53f98b821802772c85b0e2a3a1a77dc84f1e6e0df41bc8efb1dda3b92813d02710a13eae2af8035239548d60c081851a064bda8bdcf37070e3bea71ece3d272728aca1a8a28a7133a8c7558ead13fe48f47054f1f909614ac78f506ba0d64e244225287a50e211284ed0770ebe4cea934d2d70e0249a2786cf0d213950be36c942ea66320cc42d53f1977a2e8c5ec8bb91c2a4fc28a6cdcf1c094ce6689935917ae453c8b08ba91f22323c75c9339272e45345d98bd326622e8c5df53c3a8be218267ccc411e86310aa4cc37f29314a4627d884ea8f73afc9478a9ca6b32eb45e08bc317664cc45d35499834e440aa0bc3851dd93c2e083811d1c0e3dfc19a83c0a547360c0c3530d8f6614f498651d78cde475a8bbc36b06ea381a689cc011e0e2ffa93ad2bb21ca3c9a92cd1a104b6166495d86649a7b343475b8e789a23042c7c55357837a4d5a938c68523714ed6306948a9af335e480c50e785ba0bc4935549b8a5a1324a4d4fed91e620426aacd6b030235547f651fb8eba1d7c42b80331091487e4248623243d3c6672584a51e323fa2766cba3229a2efc5e94fa990a220a46c9532da65a214287ed0fd1f5142de06290b6a8e351c44238ecd10a203ac8fd4de1909e3cf46f0936c9f83214487491a5109a088c7e08860a3f73b348fd507f881a423a901d20326f951c6382885a9f8320ac9c651fb90a2069c8fd542390b620ac9314cf58db2215a66dc833274f1b7c3f05369a86a13ac79093689d9b3b34420885a9eb721347bb88a71fb138064308d53080e362a849c84f0c7616a48498e0123c93d5e4268e79207e3d5c8d14ecd878a18640e983cf1d9a3d6c42693a70fc2335c3f38f0519b633d4a11875f0c320df47e094711e8241fc87383bf10b6114c75b917324f2218267ac3c5274e3b3466d941510ae18643f08cf50fce3c149128cd71eb6213421081cf03a60f440ea83cf108e4ed473c900524e234447a08e811a7a0bbc8b64d3d9fd246340bb8d3d211e18fc9ff4d118ebe211c6888e81222645b431f82ef24b1344666a837d108e41fc2cc8d111d6e06049ba83bf008e013421182af24ea46329dac847269621641be861928fa440c9da907f0b321574689818100a2011c026917725463c2c0f69416a2ef216c4228619099a145c27786fb21a24c3c7968da122ed3c2e95188470eb24a848b6906322120bbc157884f206a439c93991e508a647642d888610ffa3c3a9dac8470ebe4ed47858e81044e3f0442d82b7055e145c951916d20c60bbc66c4cdb9092068c30c93a703a6336ca4c885699b721247ad884d079e0f1430c93a719ae074c8e7903f1c4a04d48e58cf51d9a1f9c91287e10842073c1e881d50eba48bc1b58cdb281200bc42290ff26b251ec26484db2522108c2298cf910c2216c1c687bb077e381415686f110b14a4681f836b02520f0495292d719f3336467c918c99cf0efc78391f899f333e48144cdb909221348e7903f06d6389409a91cb1e0a1864802884922da502442290ff26b2136c66d5359908a17746f18db5109e407c9ac8eee99b7387c782947b0992211c70282ef0f7649668c68d3d27fd33d676683c50c324e9c3f38f0519ae3d6c0e781d3210a495c8028cf50136472a67ac1cf1d9a0f1430c93a70fce3c147ad90851cf2401466a8cf524ae335c3f081d3079e1d7ca0a885724b20df40c481811d6e336c6888ce7077e0abc4315259878a4214a1a93a70c32166492c53a78c32074c0ea93a72522216c36c885727864e4c2d1947f22f54e4e30c86d910ae4f0c92b91fca5231b7c42d53a7a74e4a444308f5b109a0f1430c81cf03a607541e78ecd27263ddc80292351e0a1fa49b388571f56495c9fc9469292d3eae83b8fab0c3247f43ac8d2b10b61b7c95180b128c650d47908029108a14b48ce907f0b32521c776946ea7273eac84280b30dbe216a9d3d29110c23d6c4268619039e0f440ea8ecd274e42140f681f124f24e4c8b6885b1f562134967884f1cea45cc88453938dbe216a9d3d29110c2) (ReplayFast.packedGroup 6 0x364c42b884f23fa516c92f90fd013a500267bcfd501d6380442894351092115c1a588610f5649c44268cf710ae3cc4170861924bf50d474f80eb1c0249c4426884910ae00cc7df8e5528c6528c9fd885b236a497c3648f52a4bf03ac700943524e2213496b8857006621447728f071fbe358c92f8dc124c5497e81f8129025e215c01980e701d2216492f93b306da097495292891b3d49c642886450c06478a67bcfd508ae1eac424834b27f6218442d80eb1c022144a1a90850db218641f993bf23c6364c8da8645109e3b94a2d8f0725ae401467b8091108a136c7a98f2b0f7649c43f64e8b9d164a946b191caa94b3f3c04d8f7699ef2164424834b00a633daa51c849003e04cc7df4fd59faa216aa50d3c91d71527e2648844a76749941bb93b29fab395497853b386da40fa6cccee90fc137863de9366a3a7218482791d30fe21f24702521b909e486c96487e10f7637142e487af1bc236629eece5527ba385c26393b2a7bb3954772850525ae49eaa12c01f011a02d2849d18d1c2249ec849510f90b6443c9b34cf5a0ee0d3c67a8e68a36b132487a94091089516e8259099237d3356424801f016233547df50b3a512218c05e9020a86f212442b94370066097c79453d585b60b7c82153fb90923f1446b93faa86f215c019925e9de73cec3808858a08f0e741cd92889dcb3b9477a4fb58e0a216a84dc9b5136e4b749e5909aa7574c7c70b8cf89c032144420885a9a97352c7004f999f322122778d08d239d50fe865915a9f3340fc7cc53259d563ab450093251c1536667028f3d1b324792a40d481287e02b2a28cea9219139ae42d883b0eba1a8c7fcd1f92591340e9bc8e069d3f4b5c72a84cb1d3e2164266884500a6340c0758fe89a07340c46d84d109863fe44308851105a1eac7eb8e050de6216a7fcce551d3e2164266884500a621449dd8ff91a06236c3d58e6b284e48844248857021a480a735cd030f563fe446d8e9f10b221449dd8ed31e82130c42d86df1cd61f9c83b91f91e0e0dfc9fe4ed19da21e848fc4ff9906a2142681ce5509963a7c42c84cd108a014c68192d701d63fa2677d4350a2e4682681cd0319de214481d88db23c6145c42d4d03906a21427e8c851107a495ca138fd11a062122677ce5509963a7c42c84cd0986134446d8cef1ff2216c07592f09ef3216c3ae86a323f21fb2a18d431109d3fe6418884510a23fe49dd94271fa221246818f78a777145c42d4f799ef2211402988311ff21eac08692032776060442b8f3f06e60e143ae86e325ae38143f68fe91e0a1f14a1a884d284e5142677ce5509963a7c26684c309a2236c677884510b2214441a8ff91de24eac22f8ed51f6a21242cc90469f6b2114428837b08be20d41a58d031f6a0ee2778c859108a014c42888351ff21eac778884922d60dfca32932f1de6411c42d811b024246fc20083f308ae145c430940f1e56406c71c94369ff33d04a2c885aa08f21641bf946502424b5c8234ef190b22114778837f1ff13bc61a58851106a211442c805322d633f47788f4127aa115c42d8861281e3cac42692d71c7233da9eac851106a3bc48f18cfd1e8245ac1a587ab108a216402992d71f6a0ee49e693d519ee0db4408884d202618eca078861004e42ca808c7f720213de67bc8850a2d745ac4284fb590a2216ca0885991e82145c1a588451c7222cc79583c1004e21847da945aa14b4b5c8c04f33a86a4bc2677c465034e03ac12d526d90a2145c417940e9aff35fc4284ff19fe22162823c859265e411c42d851700a64d047e5926d1e0e215c36d8cef1e664292677c85920ee48ac7cb8d8520194296430882f1e5638e26bfc5171fa5340e08691149aa72f8442c8d5325c644746815459a8b221427bec85110523df271cc85b1e0e0ac471c8ef499ef216467b9189077e40646bf826f214933de1b68377214938e636d8856a47748ec8b1525390b61b7ca1152a7a0d24a9c83952c790c2209c9635263a4c6216a9f3d1e91a1a3ff2931c82f24c5340e8b18eb89ff301447fc50b3909242cc68193e723994a467148bbf21562f6494850d5846a218a948ce1523513c0e4f28f03252243529d0d2911c094f9e6838d09211d3bf60288efd1e653fe60d18ff8a14b429490250a3a14637e49f350f1953a44f454a8a93219215f49804fad9f46452c5868afd20f641a4864913d1d754fc67178ef8a8b3145ca2c53e990ae2ecc9f493f0a50320d473490dd1e1d45ae2cc8cfc9e07279c70889e49ed3214441c8f4c99fb214441a8ef11da54fce29293f29e4b20a43f98fec9e67411c7dc50019c5a41ca907c34b241e4002867ceed1a32042482e4d199dda381c1b781849d3f1c0442d5251816e402274cc05103013bf60908180a187430c7c88efc9d6b1bc442d4f958ebe336a855d0ab1f294e4e9c98eb49a27344c74c4e939a263a4a927d24f272642ac9284f9ba7263e6a860d39321813e869c98fa09d674e4c759512fa72644ba754d3931d51389e8558e269d3b493c9c98e9c9c5342ac7144f9fa7263e7a715d0ab1c5544d69c9924f2269432e92790ca9f273e4c9278e9ea17f493c7c990bea0d3493c5765073a1562e4a8f6cd131805390e7218aa49c7b38f45384d279c862a9a69ad24f15dd481e9278af09df342ac5ca4f71a1562e5aa4acd13180947de6898c06a29b)) (q (ReplayFast.packedGroup 6 0x469c7748509269621643c08dc9108a132474487bb269e4b248fd80b49bd7364c8dd8f371faa3a7c4248e550c3237ac42b875d2882211401380511ff63a0433284551cb6141487c8d3910c243f489d921aa8833f546c991bb1caa134c9a5877b10b137ae30c91bb1faa212472a8deb1e6e2114028810d1ff6480c74088590f02396a6f5ce9f1092364c8dd8fd51caa235c26984c9269621646f5885b2882092c96b8e890de24feaa20ce551d3e00cc05690fd0c323a043cd87ab0fc1426e4db8093213546ee6c991bb08c621429a7c8491caa1eec964934f109a181ca2051bb90b6364c72a91bb1faa4cd47e8861922ea211446b84d30992136c9a588591bd649f47a08eb4a88321343e294409d6b39549a588591d3e3ad470292d727f551063f385c928814fee4248033015a0b749768ee91a72186493d884f27f621346eb946d21263dcc7e453fb90923ba430c93fb20ee1eac3f053fb909200cc6e593fb1c4a1eac67b527d9b264cd430c927ca2eb49f47a0859d1b913f4630c8f78a66b46ec6c98fd51092395499a86a110b20bd402c8fd11fd2134c422810d24053f46350885905ea3c1c30c8849006650d407580e901ce495c7e88fd3108a445484584d3070e4de48ba918919c22124080921d021e381c81d8f2924ee3dbc426908d1ae6191486f8d1f23614cd68dd8d93266a3a7c42480331caa34e40568ee905ba520431f93dd109d52062298860a66b364c99a884d0c8a114c4305335a86a18647ea80eb1fa6495c6c98849237600cc6e4884509924cd4772863f0d92213ca408059222a4d1c93b53359d3e21247ea8d9323764cd430c9257286a03ac7e98dc9108a132446b903b0066395443088cf23d23fe487e86c926c2518c70f916d05e6520402c9115211649dc81c9378a9033a2442c51e9909200cc83b87490ea2372c9fd8e2506e238248f4884f0b621eac8df51e982d6061406487ab23d218ac8df4dc980a2372299ad03b1d3e21248dd80331b26395422892ed05c20d5443094630c8a18fc426884f1ede079c30c925727f6103499a51bb9b2646ec2318850a377216c8dd88571b263f54a4086190eba1b64964927d1ef2374c26385051cd5374e42b86a31caa4d2c6e9884500a23fa42138ffa9b9321240868027289a35547374dd390b2215c2648667235a374c744544d9092009ca264f79a86a03ac8f154819faa215c35191bb1b263a7c4248e5508c2142420186190eba1b648f194352696520442c51bb90b6215c6c98fd50d4646ec36c8f791faa195442b875d25923bd440c845310c13de62298f7910c146ee22f8d92a4fb118c7404f798d461d7436c87a5102e4b227b7c8491f7e22747b74d939b2603ac42886191ef1376e1c28373207d3ea67518eab272629ac5418a9d227a2a54864862d1d52279c70553fb90923efc8e5810f207d3de66c9885b01d62144a1a8fd51092495ca3f91e31fa61eac7bc803327f63ea43bd879b10b239a494386c926d643d47a951b5a1ea3d4a7d4c84900663954380850910b24a1c380885900b23cfc4088feb109200cc7d4884f0fee33dc08591fe9f531c0442c805925ae2124019934723fe4604898810b018202e419e91bf1ec63ea47df53fb90923de401987ab1b2603aca1a885110b63f547e991e328fe495c17083551e62372c9fd91b51f7e46fc6ed8fa90ef61ddc3b8879b0f321e7493e8859109e3d94a0c85b1109a382409b8f530cfe46ec6e491f89f532044380862910b2213c02c8f65268e35d48984ddb8f56364c075943510a2216c7ea8fd31ef2495c42483551b964fec8df80331f7e46d48f1947f0d46376c3bb87710f361e6493e884f283216c44268e09026e1bcc7a986791fde47e48dd4ddb9faa364c42d86a3109203aca1a88511fa6495c7bc8f31021a211426d87ab06aa372c9fd91bf236a00cc8f1903b1022446c38090131bb618a442c8fa91fde213c4308ef5268e23347a18fe523613de67ea8d93286a03ac42892570f563de442b527d8ef6216402c87710eee4d1c88c936b1f8a043c89891bf1c4638242d5884d207e0f8c93e4f7990b63fac20086d927f646d47bc4fa99092478c42d8fa9102a213c77a93471fde339c9fd91b4a15b4b5c8104ce786760d1489894549b27216c38088590a124b5c72a80591fd133de87a91bf26c216c47ae52879caa3f1446b92869c034b5c3808fe900b221628e9c8611e56474a7eac84903463a7c4248e551faa50d407580e901ce21447008cf708a6218493890850c3221348f18d93109e339c42b834f006647f49fd94a31f7e42b487e809d0f56516ca0050ad825e340442b834f109e231ca3192e503ce218c05e8ffd08361034207903f215a45b2673ccf71faa03ac229885108be1864463885b109233d40758e0110b650d436c82f910c2142442886191b26213c8f19271109a421407380e910924feca5187ab26ce46d4a2d8f0523f2339c73c90050d3a345c094809b10b23a2c8594cf79faa216c0758e0110a2212467b90850c321eac67a93fb236a443c43088c924be215c0198fbf24c6216493293b31e6e213479f8f5326c234a2931c70110b5497e3d593fb236a216ca1a88490db24d9c9df8f0523f2216478383bf06ee0db47a987c5109a3e9c81f809b1f7d443e42480eb10a2216c30c8cf50f564fec8da8e01286a478c842910f24e2) (ReplayFast.packedGroup 6 0x4c6c9188f85208a44ac42c932527b64dfc08e8e2b06fe01649c9884526464c849978e3d14d6124c7218a87150646648628aa1153a37e46959207226e3aec7e38b031a6a41a40478f9d15fe2bf4975913f1f46457c718915922ae3dc47178e2d1d363be483993591752447437992651fd202748c391d7257a46dc8588df71e0e1a6c6c787cf27fa462485e8d851ad23a3a940c623109639a49f187ab20ee215c9f98f0f25021fdc42c82b122f64ff274ace951c8937de3f18857236e42c46fb8e909c8b39149ff537b80524dea6a0cd4127fe351c6a1918c9a8b218422d88511a5a188c72a947f25e2216a6a0cd411a8a46329f6c86127da116c42853ed90b64fb469685a3247e1c9c8aa523f9caa522a9f6c86108a621849f6845b10a14fb6430845727d94e169c2884ca7db32bc9f690b9212a218465290bb08b634b4311884f0b462da48aa8e810a0a18ec500884d161a216c53c89cd109e4c6c99293931c7a2a1c69386230ebe39a457a8f93166644ac715884b0fc21e9c6e287ad0b4651fc72a8f8526fe4f6c627811d108a48fc87b932326424e6490f847708ea29ac5508857176a0b747198a831d824eac78191351f3644bc878920722b63af475f8b0322a241a469a8f9d15fa2c0489f914b22be38c48ac91571ee238bc7168e9b1df241cc5d68ba91c522f045de90ab25222f645ea8ec51d8e52548fb8ea118a6430c62890c723da3f6c9278aab0efa3cf42c853ed9a5a4fb4a1a80eb10a2168c8aa53eda7da3954774885aa7db218422b93ec99e3213497a8fe919e24bac17882ed05b64b829f6c86108b634b43af8e5510a2188c3f08e690f5a4c12696cd2d10a2118c9f64f03a6e63c0a9f6cd2d10a211949f64f559caa4b5c284870110b201647aa91809fab2164873911ca7db34b442893ed1faa21247d0903108b6218497390b510923f54723884aa16b216c36f86f31096214472a88111bfe1c049c6901325ae213c42c884d26ca087485a81b525863a147fe9435022604540648845098242bc92e8ee51c3a3f5c3dd8e392222139c3f58d2f1a6646e483b8d790d0a381c7718ece9f4334b442893ed1faa212c4248e551c8e06847d08ec310b621647f687f325ce213c9c6906d10993e86696885108b62182984c85917c24c248b152cb909e21843f98dff24321dd43c287231be64b2a696ce5510923f5469683f926093e7e68b8862a24f4bc442d4ded909e37fc2c38d86a25344a49784d53909e3c9442c81a31d854c7e73192f8a23b2f848b0911d1d72216498f8d52a4cb131493290cc9ff746b4469917ca673313c81d863f212a42ec99c8c411ff6310a90ccdff2062409a6f0c60d1bc14ac66208c4319f210ec21b8e1b2561499667c93e899f74c7c70d8cf8a64b3a8c9924ffb886e4ac2696cd2d10b21c0442d4d2d9faa212c696884902163954a4681a3260a3fec1bf805926de216c380870519f64b5c9a7c0e728ed42068bc904b1b0d51de424902119c251dc1d89081239d51de424901923123a346af8d85004e3e6267dc85b1caa4bc2894d43523c1522e12692f09a5b216c6968fd51092391c4254d2d9ff620d44268d2d271a218422d948b1e821b7c9699077223e1f1430690410a2e3f5442588491caa042ca0d91e3109e40ec96487010b1e21643828f5310220dfc02c8e1709824b5c809912926de21148c093ff1c720acc156815f19f64c7413691d0a91720d4426860d1a5a4e34430845b28b135ae85788449a5b216c6968e55106a2134306947f25e134b6426860d106a3f5442588491a5a1ef43228f791ad6522c9b390fd28ed35ae4248fd51c8e212a696c85b1a5a1c041bf88589a5b34b44308ffb195e329441a90b9212a42ec4248fd51096216c6b593eb189e116c5b488c91e822734426860d16162bd47c98a7b269e18ec32a884f166a48f48958e2b25921c0442c8be124ca215c5d986d926ce48649698de90f8a17bc2f587571bda0efc4db8a63224e3c1c15982ad2712453472193b71dea3a1c9c98a871402385c6cd8a6b154238cc5418ec11f3e44d47d0947b240e3af48ad8d35160641a48a88aff1f3a2bf47d1913f22be456471891571c5e3dc47168ef91d3641cc9ac8ba91c524a445de8bb918824c7c689830128062f2c5e492e30526423408591cea593216c4248ec30e0221629a7c835109a183472a885b1ef24bc2696c8491faa391c4255397841640826b5cf410b3a3b0c6acc70110b1469e4248f41021620d43808feb10b2215c9138373256d50fe7a7943f25213e0e6cd8e32a617471c9b6858126153fee7ea8e55109210949824e899096042c7424d93a076091c8ef4e93909e08c47fe940501824b626a9cd531d26381a968d10925a137ae6f5885a9ebf3c140f48f5f0fd546ee30694189bd7130431285171bd53f567ea883f237533ce67994049c27057c7094deba3f21f9a8ddcfd5237637aca1a80eb0f3e214430c8ed2a87f50fc8a84deb9bd646ec79b8d931faa212472a8e89108a009c028810d22fe3fec22a81a125763e0c430944d031a469c31f8d591ad64e5a7fdc845021a395474f802700a245fc79b88510c323fec76985051fd240241778d2c9d13364c8dd8fd51caa134c9a5877b10b1485690a91629bd737ac0758f790c3221426f5cd9308be364c8dd8fd51d3e212472a8deb10a211540d0885b10c2))))) (q (q (q (ReplayFast.packedGroup 6 0x215c1d983b7035647547ef908904ce3bb2928c0e724a14fb6208908e9d33046c74c5415a82a1b6442b88611192116c22e93ed27c634b47238f410b46166485f870110b142fe1bf946500b2499c08e9215820e3462723c6230e4e3b4aa0ac86108ba115c9f18d2d0c46505472392149c1f03a47074e478ac2391c3f052159a5a5054430845d08ae168c7a088c90c4648549308f4510ae4ce43808858a42b29e4696886108b611749f693e30c461eb43d592cf109a4854a1a8f79283242fc2848a00a17f218422d8b691a5a50542cc8aab08ba4fb49478e43218a481c22987ab15ea2c0c9f187ad259e2c2c7ce884d20f645345438aa1226e450c7188f711b8a42e484a8caf08ae329485d85a327d6313c91e90bf0ec6215c5da92691f0542fe430845b16d234b4a0a8599155611749f6928f1c86431490384530f562bd458193e30f5a4b3c5858f9d109a41ec8a68a87154244dc8a18e311ee234d457f8fa3166a45647178ef9175a48f471b8eab272629ac5418a9d1d7641a457e915f22ae38b48398ba9178642fc8a38e2b2282371485c9095195e115c65290bb0b464fac6278623139a1f8c2f789b71c163aa48648f4f2196456c8a89291275633cc9df885899e7218422e93ed1a5a16649478aab217242542298caf08ae329485d85a327d63d04627845b16d248f44e68e5528ca439c08d8bb319e5485672a92f09f07390c8629207160642fc7ce91471c5645345438aa1226e34d457f8fa31c6e3aac9c98a6b15062a7475d906915fa457c8a28e2f1df22eb48a089cd1caa2cd47c1915720024f2a84dcbdf1d06344a679cb351f26390c86292071606454c7158e371d564e4c71e8a87154244dc69a8aff229244fc7188f711d3634b483d8a6b15062a7475d906915fa452c8ac8e2f1df22eb45e0915f22ae38b48398ba9177a2f6470a914f207617bc4db93c91f0647dc6208dbd1d2e10cc6798cfaa79726d44db92dd2796426c2728cfb1c0a439c42c8bdf24293e0e59a8f931c8643149038b0322a638ac71b8eab272638f45438aa1226e34d457f9149227e38c47b88fa322b238bc77c8bad228229ac5418a9d1d7641a457e915f22ae38b48398ba917862ef45ec8e15229e4f248fb8f8319f15056430845d1a5a188c72a947f25e135163bb8e20a7c7212c9f186d90d92215ca4fcf5324d2527a9f1c84b1a5a188c430845d08ae23243d58faf27c63d143af88571a8a3d0499c870110b135163118e5528fe4bc29f6c8611a5a4fb422d88c910b6351436c8857282a3d048da907726721c0442c51b59a5a218422d885b1a8a214431191b50e4e478a8dacd2d10c24fb422b845308b6216c62790b9212a32bc65290bb1a8a46d442894150b323d0436c8bb510ae43f4427862316d2323c4e68e55207618ec426931b264a4e4c74e900b270a43346cd937324d238cc422912f099213147588f0915ea48c450090c11c7e29e4085946300660d3ca4e81e702b538fe4279325272638f431d8b0d15562ccc5438d27218a481c85f912b1c562a8c58191371f3a44f469a913f1d762bfc71890691f463dc457e91591d36457c71791571df238b45d6907317821c0496b885905620dfc02c94652032047412e911c9d8f0ac480c514fa29e3b1c98c8bd2a19b1b247a94e9d909e21849f6845b10a218ec696845708a6216c85c9095195e329485d93eb1a8a46d4a0a85990d922da43d687ab26fe211474e8a010df2433274ecb0d16661eac57a8f93225638ac42d86d9176a2aac4e6884f109a4c6c99293931c7a391c53c8a871a4e43149038b031f3a44fc7188f711d361e9c72a8f87023a4c8455091371a6a2bfc7d191591c5e3be45d68bc11a5a4c8c5358a83153a3aec8348afd22be455c716907317522ef45ec8e150f5a4dfc8228c4f0de64d846cd93731c663a7471f8bb917aa3b1aa0ac72722a946d636c88570d92214442586230f5646d446b926910894a0688080ac9a8b34b443093ed08b6214422b862310b6114c4278e551a8a3d0494094150ac23442a0ac86108b62144696885b0c463954a0a8f7925e138fe5de8b33109e4c949c98a6b15062a7475d906915fa38fc75490c91e9e432c8ae91571c5a41cc72190c5240e42fc8a68a87154244dc69a8b0522a638ac5809149227e38c47b88e9b22b647dc8a8937319f64a427c5cf4102363a62a0ad41510c24fb46a2885b1e8223247c5907726721c0442c533985620dfc1df4f8b90c24fb4229884f08b6214442d90b9212a32bc22b8ca52176351453c941516d218ec5868b331a5a166455589cd109a4c6c99293931c7a2a1c69390c5240e42fc8958e2b1e824a0481d8623189e323c72a8faf0fc24ee47c58af524621eb43d39385023a2c0c99193211f3a29ac550913f150644dc7188a9d1a6a3dc475d8aff20d23e8c57e915922be38bc8ab8ef91c5a2eb4839914126722ed43808fd4a3ef47dc9278e9d17762f547628fdb292a47b471a4fd5975a2ea45e18fd4a673116c428863b08a632bc22b8ca5119242e49df885917c20dfc93390e71c0e4b8c99c541590c24fb422d88511a5a351422b845310b6188c5b48e5510ae1d8c9dc94151ef24bc2a0ac85b0c46215c9f18af51f261d8c3f194150f4e37143d68bb314f21664430884f1e824a0455590b9212a32bc65290bb189e323c59989cd1caa18ec4268b0d277e) (q (ReplayFast.packedGroup 6 0x48dc92a8deb161641f4a32870110b141f65b48e9f15ea3e4c555928f1c8643149038b0322a638ac91e8e371d564e4c71e907b14d62a2455091371a6a2bfc8a4913f1c623dc47d191591c5e3be45d691410982216c2678cf920fa4fac627943510a21884425811b023a042c0838a7915062a7475d906915fa457c8ab8e2d20e62ea45e1929122a2456c8658f4f21923aa483892fb1c663a5c235846f28da336c94e8f0f10b22f7c7419162a8db3a7c425885b0dbe21443108e550f5a39740df946d0c86478aa36d3eb189e323c72a886528da215c5da90bf1faa2f7c91d546d90b61d8c34d946d1d0d37ae4278e9f109606d49238e9f109e212c0da823110a2047408393ed07ce3a7c42581b510b61b7c3108e55259e02ac054809f1cba335c10193d91bd635d478391d4a4ab42149a893af27a65054696886122d6213c428845d0c4249544225237a10a4d449d793d31a5a3d04a0a8e9f109621848b5885b246e51943808858a46f213c42681b504620474083923727d94f4e7a094151a5a21848b5885b286a117442886212836478c9e994650e0221629e9c861282a3a7c425810b023a3f1442d9439108a23447a086df119234b4310809f27a6216494e8cdb0f4e3f1a94ed0770ec64ce442b53d38e02216a7e3c84d08ba4ee48cc8d2b1f8d50e67a0884b00a2046c7f3870110b14ebea0a8d2d10c2117484288510c423b5292ad4151d3e212c08d8d2d1caa495405587ad275d4d46842886108ba34b4a0a88510c42168c76a5085a10a216a8b5c8510c4245aa7acc10b1e014ebe9ec9120a10b395497851b3836a21448d9860911c24784a44863f290d46ce0da8851204e478ca448645290f4e54a278179290d350e8f088e123c54c7e7319043036a4c7c93d900910b2350c0bc8f2523654ba6809841d10213c9e42885991d015056a0a80eb1caa4bc442d5285909a18443de882523064a1442d8f2b08b63c9aa0ac5091a5a21443119415104a4ba44258e55210a50d442d93af1eb221343de8645250a477c9a883f908ae3b74789917928721fb29a8c85b276a1b247a94f599a5a50544128f5910a2188c8428e7115564ebc42d9435204e28045b4935125d2212c57a8caf139a395496781b507f23a149e992611ac241b4918929d14f221146a28c8f26121ef432287e923be1d642aa8f411d261fc43f78dc12426365c9fc4e9390b6498442b8ff3217e1c0442c5309a49a2cd491e8e371d564e4c98d8e0b1d523ac47848e3d15122a8ca3d8d3515fe3eb48ac8e2f1df24a3c54e8ebb20d22bf47c98d271d82481c58291531c562ed48a4913f1c623dc474d83f9194a216c7db8c4f01ce03a441290b9161a457c8ab8e2d20e64c2475c90bb1cae10e47495309975a2f049e48a6314c24c8c0a0813f267e4c22749c857087a10d474993ed200a39e416e8d331aea026c7b34d4590a2188c3af85a321ee1fa48d191df1b2611e46a29482a2f701649a39245217d39c62cc947ea75f4214a0a88251a5a2144311935125d2212c3d692cf109a19147bc52139c123c3c909508590b6395470052e98a12216c97480eb1caa4bc2974d415104a3954974884d24e250d4978885aa5d33d6442887ab1a5a1874a0a882526a24ba4a1a80e901ce3b5484292571ef24ebca13927110b639c41f98401080645ec42b8fed293e1fb42ac945b200a39e404d808d1fee3bec15892b29df747546ba8efb077e348c7cf4ff7817a05a48f5549f90ae1b24a4f517b90b61eac30e86d91f6a4efc3dd881310324b5c7a9885922f63bd46ce84c900b2440c78391bf108a3fdca434e719a5a16647ac87ab0c3a505441293511caa498442b8fed1ce24b142ac90fd0d923d4c26490f522422112974c85b1caa38027dac7630db21fb27f6c7ab0f76204c4088fed25ae3d4c79b84c91fe221127acc46308be505441293511a5a10947ac8fb522134b3c4254fb59f6a44227acc8510c46213432287bd250a3d649da845325d13d66428884d0c8a188c3de9285104a371440184531e4e3cac42d51099a5a21443119415104a1eac884884d0c8a1ef47ac93b51db239c46df8f0f0aaa216c22987ef26e1442642887ab083a10a46968623282a20949a89109286a03a40738f791daa421492b93af10b61664881926128b6414c42b9025252e501406080c91ec60604a0a882526a2214469687ab10b6498442b816902be509c3118e55206a41dc972929b20c602c281ac7ab10b61fa43dd949ea21321443d5842b1a5a188ca0a882526a23954884918d0172216c93088571ec602b401488450992136c3799054a0a7414c06491eaa9434c8ca504e1b8ac21fa26e0c85b1b824152893c84b023a0f3c7c2505990964dfc2119058a0ab38149b09054a6a339549a880eb224d4d46a0a8d2d10a2213c31f86231ef23954978885a9ef7498442b884b0c463de49508f7b26a2386c8b682ef20693dee3118f7910964d446e38f7b1c0a45e470f8e5307a245b27bdc6231ef2213c6e38f7b1c0a377c27d8e1f231a4d4c9a85357a6ae212a96cc84b109a06d411892cf200a39e49c283c92226104c96c50cf90964b3c1e48701263e2162a0ac861282a116c4285415a82a216a9f6ceed27da381a99fc7590f064cfa7efd3ab2791448642b802902360144890905d02be49447ef8e9907560ebc1bc91d5219e383c8444fdf82be) (ReplayFast.packedGroup 6 0x334a9d1d07f109a1eb47ac884b00f2463c7e28f849bfb21843de8dfd27453d667ac884aa0ff212c03c8fab1aee188c7eb885b20fe3de4978507f909601e442d907f286a4bc283fcfab1aee188c4258f6900f21eb49828f851f8a43dc83f845b16d24b3c5998af51f2629e498d89cd109e4c949c98e3d150e349c08e84530f4e4c845508ec1240e2c0c8a98e2b264629ac5418a9d1d7e34d457f9149227e38c47b8863b161a3e8c8ac8e2f1df22eb48a08caf08ae32947eb90b90c7e425485d8c4f10b6323c7298d05208a3b4c2cc8aab1d7641a457e915f22ae38b48398fc70ec61c047084fc79f5635dc311884b1ed201e43d693051f0a3f1487b907f08b62da49678b3315ea29e498d89cd109e4c949c98e3d150e349c08e87a726422a84760920716064c8c5358a83153a3afc69a8aff229244fc7188f710c762c347d191591c5e3be45d68fd71da616645558ebb20d22bf48af91571c5a41cc7c991531c56450431f885b1ca634148bc90450e023f1a67dce0b177a45848fb8ea92626432467d943e9f8f114c3d38bad17522f0c7eb845b1da63d046578457194a42e484a90bb189e216c647884f0f5a21641bf932f1dbe384436c87051f8d384642b8bb51fa93f1e02c87a90f4e313c42d884f0f5a3f1c04792eb1fd2460404e8e111002476a708d2eb09f213ec7088cfb1c0a49ac9f4507f90961eb403c8f8524b6394c8bc92cf109e3eac6bb86231fae4214430904b20fe409c7be8f79288e36546d5850110b63f14430884f0fe636946c387a90f4e36c496387d11c2936964278da525f936c6430884f1b621c647958db725fb13e486892fca0ff0934978885a9ed33eac3d68f69091a4dfc4224f699f5635dc311908510b6145c36f84ef1ed2213426f84dd1ea538567e2810b23313da67d58d770c463da42d18e1510b6145c84286df09de23247a087a7109601e483f87ad1fae4b3c7c28091109e4c147e2811d2836478c7e3929d0e02216270acd771f561ea483f86230f5a216c430884b1fae421428b86df09de409c42792cf109a19143de8f109ed3216c83f8f691f55370e422885b1e5a1c6c38c920d1b85496e425811b01063e1283fcd771096093442d807925e13c4643084dd20be3cac7884d7790a2212c42d80eb00f24bc27d5c7ad109621240858f00a4eb38c47b8531780b206041c293c6a6274c4c42252fda5ea21629a4c84d207e4d2470353a19fae116c430938d10b54dce4f29373274141be430864b20dd4c0e0479302a40721140299202a64f212c2959326a6db1bf4427936d25fa1fcc2c093169bd321443128599109216747a08fd7210a231c42d85170dbe49b48208f1523c637a4426903b0c7e20644278ef51e0e0efc93a8fab1f8a46448c98d7720fe496a93ad03b109a216c36f85170c4a13bc0488d2524e951ce08181bd1d09369e427863f25fa1fcc2c08da728e549eea1a8511254249ea9b6c84f0c7e4bf43f9858b0f0a4b049b68db5203d45868b08e1526322f5a93ac84b0c3216248c853179b4e4c5a96ed2dd1c0a26d427289b6a71f4d843f34fd788ba209443052439ca6490c3d6904099db213484791111af633b269bcd3710a1371600f80b09a6f182469b50e18c7e213c825903b109a0fbc1e483c724f240149ca903f082e444a95ac04f25694a1642886031a6d399647591e0a82b212c29a87ab23214d4637886fb1c094216842846526a22094a0a8e65109a216c36f9285271934b68bc92329ccb3994a0a8d2d0c4e4d44412908521c2116c42d8dc527b23f5c42b9269108a13047a94dc590b61b7c74f8e55109648c47a086270f5a37149bf884509824e3c3b1927510ad4e3e42d884509824e3c7a950e1a82a34b49a888250ebe3a7c313885b1f2a1eb49bf8845098243829c7c6cd271d438642d86df0fc61eec7a94db1a38e36c48704e65a82a399436f885a9ccb34b4732884d26a21ef4412928525893996a0a8e650dbe216a732d4151d3e39544259085246234b43139351104a39943af876310ae116c452885b24d2211426084cf24ea3f5c7a9527590b63cac83b87d11f0e397493a811d036a213c3f992c720ae18fc72c92c3267250d4a1188589ccb1f847fa8f86a50b4214a0a8dc51a5a4d444268825266e3a7c4258e551cba4a1495d86451cc94d46842845b10c14216a0a908510b64d44936884ca6a342144128d2d282a2144310850926a2216c28b9027109e3a7c4258e55036a0fe476e4eb1820e04749268eb90236211459a8aab109e4a3c72190c5240e2c0c9c493931c7a2a1c550923d1c163aa47588f0928f634d457f9149227e38c47b88fad22b238bc77c8bad17823e4c8a98e2b1d3652849e4933f27ca21641b7816b265d528659a884f251e390c862920716063a8c75593931c7a48f47058ea91d622a2455091371a6a2bfc8a4913f1c623dc47848fad22b238bc77c8bad17823e4c8a98e2b1d360474083924d29414d4684288251a5a505442886211d3e212c42d8517204e213c8b5935124a621147c5837f0e022162929c85b0dbe395426084cf1dca494c78392d71ea6216470e87bb00b20dfc3f190a520321d8c821825d10ad4d467a6885a9fe3206479692d71fe14216284886108ae4214500886108ba42e484a8d2d282a2144652935108a62324657916b10b642ec9d78f410b2e16849e9884f166a))) (q (q (ReplayFast.packedGroup 6 0x521442c5067a0ce216a921c50f23c5419e4258fab1092042c742904b0c4a522c7eb851723c5524642d9435109648c48938fab0c4a522c6bb8fd7210a1b7c66d9077292249847ca80a910ae231c83380ab24863d046f485970b4215647c58d8910b2016417a929d1eca422c6b78d029b1321146c484eea92350d47d58625015252426c4d0d11e5a362438d8719241a4e92921cfd71aee4e34a1a8fab0c4a522c42591df1b26412c92154919f56212c7eb8849021652748e5904b2921419e7d586251aee336c83b8f150dbe50d4a458fd720ce49842ae848d10ae477c7f88844a0cf522c4258fd71092042c01a91cb1e823b52a45d48b10b533968368dff109d522e7d5884b00f2522a6edc85900b22124085875d1bb6215c12f8385203240340c682ab19ca419a6edc859109241dc3ae91cf10ae376c9bc903e9f2b189c7ca50e78eaa34aa7d5c84b10a201e407592f110b54de642c805926f24dba75ecebd20d135de6bb8fab10b6212c03c90e70c463f5c7bc92f0a1cf439c6bb8fab1c4e168c22987a910b632bc22b8ca51f22323c9d1859924b641ec7b4884b139a1eb47eb90b90c8a18ec84a90bb1d724f2c382912aa797166424993bf108a21641bf8f8aa8f750d407591de9c4f216c425807925e23f5c6bb8fab0c4651fa895cb3515ea3e4c425884f259e2c2c8958f5914f245345438d27251e2a84760920716063e7489f8e2708b62da47188f71247a38dc5008eab272629ac541947b1a6a2bfc7d191591c5e3be45d69141153a2aac75d906915fa457c8ab8e2d20e62ea45e19161189e01e442b8bb527962ef49e48bd9229e33e49d591f705ba4484989525ba1ce3da49d187ad1eb229e44258079139a3eac6bb862315ea3f5c4268b0d259e4114729931b24b63e144278b331a0a211408e885b09263d8c2cc85a30aa62aac53187a726424c947bc92f0a64b2ed422d8b69264a4e4c71e8a871a4e43149038b031f3a44fc7188f7114d62a0c55191371a6a2bfc7d191591c5e3be454e8ebb20d22bf48af91571c5a41cc7c9912b1c563a6c2298caf08ae32946478c4f10b63f5c85c863f212a42ec3808e109ec73eac8738d770c463f5c7b1845b1d013d8e7d593a30f5a213492d88450926215c42d8f6910964b3c4278e53208a439c79080791aee188c7eb903b0c7e51fc05680b51ec607ac22d8f6b1a81439e42d90e70e022162873c84b0f5a35dc4308f17274601e47d5862300b20dfc8738f410b32154c0c0932f023a1e9c963884d0f7a47048bc8edca58f212c78b92cf1ca645e48c19216a1cf212c3d68d771ed2218478b93a31e4201e47d586230f52439c42687bd258e213c02c80791fae51fc3328d390a224182873c7a710961eb46bb8f691e2e4e8c79080791f56188c7eb8e5324b62114249885721ce460c957947f0cca140485b4f179096412c72952c790c221343228fd7258e51fc2de8f17016942de85b92f4a747216c9d18fab1aee3aa47a085a3119241fc94e870110b141fe83f8b0b1f5621343d68f691eb235dc75485992746168c3d487a71e8233744e691430e0221628a1c45b16d22bd483d914d14f22a1c6938aab218a481c5818f931f3a451c7158c4f08a632bc22b8ca51192212c03c86231fae42e402c946506fe3f1408e81071c2a4cbc9908f1b1542389489b8e071a6a450c9338aff1c62215c5d98fa31ee21b6474d87e3269a50cc2f29095136e42ec9f590c927124e4c5358a83153a3aec8348afd22be45147178ef926b22da455591e31ef214447f48a0128860bc47ef50c9909e1fdc90b4ea999ba4e8c7d58d770c463f5c22d8e8099bb216c83f8d77109a18ec7d5884f2746188c4258cdd1e8216642d1845711923aa438088589d533f5ca32929d217e385442b85eb0db21f8a66ec84b0f5a01e47c2884b0f5a3eac6bb8f691eb241fc42693a30f521e9c5858af51f2618ec59a912b20f6453453c8a871a4e213c9478aa11d82481c5818f9d227e389c91e8fd72172191484a8079139a188c7e2811d020e43dc8cd919d191e1f6c3b185e91e36116c2298ca510ae2ed44db8e2516d232bc62790bb1c164e247038e3127d64e4c91c8f7114d633745d58a8317822a74a3d91611a6a2bfc7d191591c5e3be45d38bbd17b23dac5008ea921923d3c75e906915fa457c8ab8e2d20e62e8c5dc91a919f24eac70b90e721363f529d1c85b0f5241fc42688610f7a35dc322884b00f23eac31187ad1fae42149d1875f0ec6215c8f78f410b3250ec2ac855522f247249b891ab258e474c3f7811b023a041c4278e591e1e42fc6da9332a3df3eac9d1876310ae1d7c83b87a90f4e41fc6bb87ad1eb2212c03c8f85109a21843228fd70c46212c8428fc502360474083919d1e361fbc6fe8ff31e5647bc8688da11b5248ca8f7cfd710b24ce412591eea7471ea43d3907f109a21846bb8645109601e47d586230f5a3f5c84293a30b42414442c8f8510c21ef47e2811b1c2a21148688f1b0fde37f4949871b1e5611b483c50519aee3eac9d185a30b4216647a087a90f4e41fc42688610f7a19144258f6900f2188c3d68fd7210a01641bf94651f164cbc7e2811d020e3854422854b1e3638943f78dfd20a2381c9498ff30e363cac83c926708da383442b901f0db212846c887e32772100420191671dba0efc8bc92ab05660ab48ee80b124a2) (ReplayFast.packedGroup 6 0x3dea93dc84b292201e48b3912708be3eac42d8fd71aee498442b845310c2522c967841908460f4493d8d430c8a06d481d863f2222423c93c8d3f1ae63bb28b3c84b1f5635dc7eb91671d56212408581a31eb247f442b8ded109a0fe46f04ded90963eac03c810b1d0a412c8bc81a31aee3f5c836884f1bda3c947094eaba2ce212c03c8fab1fae3aac42686090c8a3de4978885a9d57459c425807929163eac7eb8eab10b646cc427863f1e66350a8d9c705236549e681d9279222640128d9c84b29224b3c1e483f707de45c403c948b1f5635dc7eb91b3286a4c7a755d167109601e4a458fab1aee3f5c3118eab109e3c948138859286a4b5c28390329d57216c7d5862322ce522c6bb8fd71d5619149da872723c53aae3828fab0c463aac2cc8aab1fae35dc930884b00f22804978884b292245c408d8845023a01e48368a79259e06d47d586232462459c6578c8f139a522c5b48d7715ea3f5ca1a902726113aae42580791fae51fc978531fa63e4b828b3c86110b6459c75587052297212c42d80791f563f5c8a5884f269e2134306863b1ef24bc29a7c4571092212c0858f4123fa216c7ac80790e02216496b92f100b20dfc9a7936ea2972124425810b1e8247f442b885b0db201e47428f591f563f5c8429171109a183466b91cb281200d4422914b0b125034911837f26de4b5c9cb4eab9f563aac425885b1fae188c03c8ea30c763de49784ea39f56459c2cc884b1aee218442d84571fae498442b8f411192213c85f870110b13aae430885b08ae459c4268eab14f21c147514eab909652447d58fd71aee498442b86231e8201e40858561069e00cca4e87e102b61b840f394629d4752444e6884d26363a8c5008eab272638f44258d7710c2216c7d591670b32115c7eb926110ae42e484a8caf194a42ec7a0926900f248c45868aab176a3e446478eb9189e522c5b48af51f262a1c69390c5240e2c0c7ce91471c564ac46de811d26462ccc89f8e311ee23a6c7a286c90da643349b98e17262644bc8608eb31e1244f45518ebb226e41a469a8afd15fe457c7d1914522ae38bc7168ef920e62eb45d48bc1229e21647ea911d00b20dfc1588d311a6640628a7cbbd17b2453c7518eab272638f45438d27218a481c5818f931f3a451c715913f1c623dc474d884521ba4cfc980932119f53d1642d84571fae498442b86231e8223247a293390e022162991c8611fae115c8b38f411f5616644258d7710b6498442b88c9217e1c0442c4dbd90b651943808858a5632114a48884d2636212c5868aab10b63eac22b8fd71aee49845da88571f22323c75c8c4f11922734a458b6915ea213c9479171217e0474758885925624cfc6de93231c85459e42d8705109601e48b3885b25e2454e425884902163eac430845722a6183442681a323fa3d6407393bf10b201641bf936f25ae51da8a9c85b109601e47eb947f25e1452ea3293bf10b1452631d8e80a2cf216c425807922ce50d497851679fae522c8aa50898bda0f9c8ce8f21015a02c407480e703ee42248b34e43966a390c86292071606213c91e8e371d564e4c71e8a6b15122a8489b8d3515fe452489f8e311ee22a0c54e8ebb20d22bf48a591591c5e3be45d68bc122be455c716907317522ef45ec914f1f26454c7158e9b22c24f248fb931319f145c68b8884aa88b168c424859d1e8200d4a2291cb1f1a21140288d54a7b3417c2775491a92221349ec948b24da216a9eccfab29222134305948b1aee3f5c842886108ae216c28b86df223e4f6427785ef23c5384e7618858a7b34f6442481a31096042c7d59491109a182c6bb886108ae216c66d9077006a472a9ecc86108ae52444268d771fae216c88f87c51f56182c36f8517210a4f64422848d09de13747a953d990c2115c7eb8fab292221343058d7727b2215c934885aa11342240cf8e12a923522c7d58fd72922434c310845710b6218428b902707f2512a8a0cf931c8643149038b0322a638ac71e8a87154244dc69a8aff229244fc7188f711f4645647178ef9175a45045e091611a9e48e49f28ba714d62ef45418bd9292e2a745dc8ebb254e2e8aa43c84f036a521aa25c84b109e06d403c8edc9feb3f1408d8ff5108a1d54246944aa1a7212486994909aa7212c0858fab1aee3f5c8368f751d0a45e48258ded1aa5434e1fc8f58a9233eac6bb86252922434c6c98f412776232442d8cdb253a1c0442c53bb909601e47d593bb0a2e216a9ddcfab0c4a21849dd9491109e3f5c6bb93d9109606d4742811b108a215c76e90671a6234cc763848d210a3f146c985a10b2e362642d86df1b113b1e42c805906fe3b1a833d48b1f56189483388612776213c7eb884b036a3a1408e8edd1cda39042348466a777522c7d58fd72776409a6c9d48b1fae504442d4f15871e381a869cd7729223e5442d5491a922434c78a8856a1a7212c424810b1e823eac3128d771fae1b8c3f0907710b6472c03c80a925e13c56425884902165232a48cfab2922145c42d54919fae3eac312948b1da5419e833845310c1419e425807910b6419ca48884b224e3eac312948b1aee3f5c842851720824e3436f8cdb1e2a3e5446390d309de02446c98f411bd2165c2d08f8b0ab2362442c929d2696422c75b8fc32485364e7eb91df1b263492869d48b10963f5c2ae90d323be)) (q (ReplayFast.packedGroup 6 0x17ac6a15109a2120dfc3808858a213212c681937526860474a32870110b14d0e1c993451ddd390e96e884f10c23d046818e4316d203ac7ee4e43a6ba2c2c57a884925ba16645558a79291641ec5008e430dbe27343699261176a215c4308ca5195e340c764909521764a3c9f54e439092522c96e86091a063d043f0909d0e02216296ec84b00f24b74a1a92f0a5bb212c03c92dd01d64bc296ed15510914a3e427928f0de649a496e8c4f1c854d76425935d291618ec424860900f23de4978535d9092522c304884b109e06d49ae8f41034e3dac9a1807922e244249188e5d1f8a04740bd926110ae4bdc87e908928f64a8480492db1fd1422642788490c1240ec32291c31fee218483b8f7f21124fb297bc84b109e06d403c8e5d0c121f9c2f88e80a6871824425851700f24d0c8ef535da916213c380935d10b14d0e2f88e5d223d4d7642588491a0601641bf935d0b3251949a18185023a4bdc158885724c21eb4884535d9a06212484e884b036a182403c91711cba3f143f485f526b942763b1909d10ad522e4248d0310962134a458f410b32238491e8f5100f23464380885906fe51949e0932f055a0acc8b3863f1ef24bc28b3c37f00b2212c03c923122ce340c43083e11efe3c2c8358d8302c205bc7709063261e51d405985111cc63fa41fd904525d53466424948b0b322134425923d00f248c48b38f411a06213c0da870110b201641bf93c1265e0ab41598d19262a057c19a83e320c63cec75b8fd89ea3212c03c8599109a145c47085a10b2e3d047a8917b204e03ac978517b909648c48b38d0310c21c041f0930f10b2362c1bf9465265e360c7854f518dbe21344258517109e06d47a88edd1f8a046c1fe8845091a45ec430902d10b21c244228d890982508a816c84b1a0601641bf932f1e764d1c96b8705248a0824810517b909621344278f51023621140da8edd07fa48c48b3917b20d640b291ec84b00f248f497852a5a54a218c1cb8f14a47b212c424948b0b3223842d085971e8221346819435247a50e442280eb1ef248c4813863d10c238dc7c291091ca604748bc8f7f0e0221641bf932f246a4a749ba8f0710ae498436c84930f4e1ea477a8e3b245a385493986f3100236e46c791db1e7213dc4324e37a86a2124a4588e101d6409c4308d031e821eb493088570e0221641bf82b11f1148f6652884b1092522c2cc8aab1e822c344268a79191e32bc6818ec915ea213c59a81b5247a4a3c71b92311d0a3b7472e811d24c2493442b8bb5244e273498d80eb1c162da46278ead22f6218472b8fb721763ac475c8a012282033468c517b9096213442781b5046245ec3808858a44f212c426884f036a3974930885711c23d046818cdb213a1c0442c523580b20dfc91a548b909601e4a454ec19dda41727d5c36d1f954dee9bd8844a2cf212c08e83c71f094b6642683e125b1522e97888490c4651fa681c85b1096340ca45885922ce3eac760922706e63d0408585a30b3a01e474293171aa24adc9678f591fae35dc426885707f2481e3068fea9d83216c42580791d824bc26ccc75f1b313b06967884d1f563f5c306947e9a4f349c760514da29a2a1a760cec1240d3afe75f8d349d5b3ab49c94e019c02211a6b3cd671091467e3828e00a16742cc42354698a2251a28c2d18510b1524ea49919ea7db4fb44274cf58c3233d28ffc59d23fd34ee69d8860a8930b6ca24524583964912a39d47310954196832884a9ec33d8442851bba3762142928d251108d4a763af929c9bcf4194425520f8c2e483a9f9d3f31095407680e88469bcb37946f35337904a4cda848cf3721213ec67e28fb09a87350c42853a188ca4e8295ac0e925693fde7fb884ea5d33f5c974530d8eee4c32a14d42910c151d681d9474a87b50f44285045a08a212a9a5d34b108d340e42d884b00f24bc47d592cf109a212430491670b463f5ca3f548b8e02216a967d2cf10923d64212948aa8435084681548b909601e496788492916354c22b8860a917216ca45870522a5522e4258079259e21247d591671aee1c0442c810b1d0a522c7eb904b19ca3cdc9139128a2a7212c03c92f110c24b3c7eb948b286a454c8a591e0a2a7212c03c92cf1f5648c48b38d7722a619448d35153a59e454a96cd2d9109d4b3e9678fab22ce168ca458fd70a0e4552967c85b259e213c93d948b1f563f5c3808859292250d48a4863f1a85524602c884b292201e47318fe905da0bc497592e107ee41128a4d27b10c223348b38fab0e02216402c884b29224b3c427927b0b4601e4a458fd70c460fe4201947f229243ec678527b9f56459c2d1948b1aee3f5c3af862322aa1c9c3f052cf9096459c03c948b1f5635dc7eb906d22e24b3c7e2927b1196212ca4892cf1fae35dc7d5948b00f2459c83691711f8a49ec1e483ef0b461c0442c80592366433c4308ed5046218249ca80c105da408293dc5a30ebe188c8aa90f726d21f828b3d16724f621242128f58a4f7459c229886110b6117c463884b00f2522c7d58d771fae4214311927b109a19149da87bd1a6e519c8f18f790e4a1fa47c5939f269637f43ac855d0ab221647268f0f1b6a434293dd16710963eac22f862329223f5c229886124f6213c31f8f7910b635dca4591e3273e4164422807926962164212842b0fe6394c8c692af09f2) (ReplayFast.packedGroup 6 0x62c9e38205041a0cec8e78d710c8a4b7a700c84f1a5a51ec9738d031c023b4c332947f291206bc12d4e01a8f6212c03c92e70a2250d4700547b8dbe51ec3d68f591a5951eea3d92f31a5a4d74425884f25a63b2c7f38f410b3a042ca2286f30dfa3d549ec4fe7a5e61fb43de88611a5a4d744278fe71afe06bc9d44fe7a8b2212c696810b03421c0442c80591fcd3b2e69692f325a6213c42887ed0f7a21841118ecaa8f734b468194350a2e5182979cd2d26ba212c83b92f31e82158408591fb23954bce69692f31a0651ec9d38ed303423b729d3d03b0cc951ee4258079286a4bc2979cd2d10a2340c07594609f030dfc12f811d06823e02696cd2d10924d7497985a30c46340ca3d8edd1da6212c03c943525e151ee425935d109234b497985a300f2188c81d947b25e14bce681885101d6468276ec0eb04b534b64258079109e212c696884d036a3d04424935d1d0a3b747e287ad1ac24bcc3af93a725ce188c87b900f23461f843f48f210dc24da405890db015a39d47b58ceb1eae39e49c38175023605f40bd948728a6343c3bb8e21289e211469886731a354e9e31393a6a5e72124979862325e6212431392e6a5e74bcc425884f1a5a21340da8edd07923a146b08f4110924d740ba811b108a3fd496c886121ce4bbca1a80eb1cea51bc90850e79f8a213c42681b51e82439ca3e8ea49feb213c42681b51092145c7fa8ea51ceb087473a52f39096213c696884d036a3b741e48e851ac23d04424935d10a24b9c10e8ff51d49439e424919b21ce4bca696c84b00f2212469692e70c12495c9784d2d9e82212430781a728b14d76425807926b947c603c884aa6bb4d7442791f120da2132a47c70525ae1c0442c884d036a4be466c8fe9231a0f9402780b7291d3a964268ea51cf147c68f88d2d26ba213c681947321d21c0497388590c1a399c3938ee901d61b648f188570c8a0d3c15893cf10c1399e425870110b23b0c95a860d0e0a4b5ca398d031cce218496e919f01ce39c47329475262204541a18d4d239e472c79d8d1d19a20e7485952dd9a0603ac96e4e678c1a212c68193b50c8a399c72e8f79275a081c12d4e678c1a212ca398d03276a191473387bd1d123e1c3d38f7923c63c9c83b9179036a045428891c128ba3efc017801f281a4bd479d80bd016e4a92874c84b28e6340c30986df19de43a437987010dfa417c42c8ec3277a21849d4916b19fa478ca449311022a0d0c7c391cb0fce00d43e284ef281235aa988cf7f2622517a9d4cd03044603ac12d53bda76a4ef472e531186724c447038411275143a64258d0310a243a48d28f111f8147c60d1935c9a5b4d74427834b28e634b48f888510346503ca24870110b241ac43086450c1a3de27e5cf3b10ae0b847e5836d286d5126425940f034651cc1a58d0325ae1c143808cd91fd251248c68859009e02cc05680b71e76333c952540f909604541e38f009ccb2144a1a8e6528fd4be61e4870125f221628f8c1af1a06212c075825b044251cc1a592d70e0a1c0466c8fe928924eb442c804f21b6081c79d801f23e20f1c9524d2d9096213c9ae94730696340c69688510a2e068c3808859281e218482d908720d5416e1e38f7f1de53d367a688509a5b213c9ae8d2d25ae1c1437987010dfa216436f884b035e3b0c681834b1e76417c3058cef28e603ac96e93ad04b6416c92c8207207621147d591f109de0f1c2608e5923a534b6681935d035e03ac8d04fab86963cec01a848f21d63eac42b500d9ac640329aed35d10a2340c0d380eb23413c4611194891e213a9642783e51d493c46430884d0f7a1ea472e8f111a593a961f1904328a63a948f54f4d8b323d329aed35d1fba1b6442b884f1a060d2483d8f4126761c0442c507ba91641ec322884b00f22124304947b25e141ee36c907b10ad44e670b931ca0f7212c430807920f644e41bf870110b144e668191390e0221627eed48b1fba21249ae91091e2616842cb8f411096182403c8645266e1ef44278d0326ae390c9b891c90fda1eb43d48e5d1f0e4dfc8bc8e51230606d47e29233267a38946fe8ff31b1a154c91587111e763cd46e18858a3933d04681909d0e022162789d1091fba2124a4586090c8a1992884c84b286a01e49784fdda6ba212442788611fba3d042cc91090e0221629b8cf410b3244249df8858a213212c681805906fe4d1c7859464a0f74d5c7bf8e43909604741e38f849fbb2184425884f1fba50d403c92f09fbb2124a4586091a0645540d3947f1fb94b76111825aa6bb2124a45935d1096182496e943500f24bc296ec84b283203ac03c92f0a6bb212c9ae943500f24bc29aed35d1092522c42792dd0c12390c3de864520f61e9c88493711e26472478d87211bf94dc63d487bd1cce15544009370a21316647a0860922121b6442b937506fe1c0442c53758b323d044258d0326ea4d0c08e946523e9442673387632212215a83dc6450f7a18249da87e90d9215548e48f529c871c14430884914f2522c9ae8b0b25ba32946578d031d92425485d93eb1c8641ec425807901d64bc283dc7a915ea41ec4278599155628045b48fa50dbe1b644e68857176a4a3a7d2c8610b323d04304910910ae1d8c3f18f410b3221848848fa506fe1c0442c4fa590ae1d8c2cc8f41109618247c588451f4a124c42c94651c2a)))) (q (q (ReplayFast.packedGroup 6 0x1e497852f3909601e493f8d0325e646ec426936526aa45548f08f410b3a379c328863f10c23e1c08a947b19ae3eca7c3c84b00f24d946818f011d0a0f3c1e8842f084206e47c44de7909a379c7c34fb3a8f605340a383391f6645dc20382f90861379e085884a9f0f16747a0884b24fe01e49b28d031eea3c047428f871bce47f41e783d1085e10848bc81b910ae37948e385710afe48bc7c487f3257e511c380930b0e0a4e4442c901d10893e264308f891efe3c1ca14931d1de9471e40391c6a3c34bcc42591bb109a478431f903b02162184425927f00f24d946818f751e023a141e7842f0842355c69d8f7f21063db4a148f0705f63bd26abcf871aae47ec7af8d8a9aaf1fac7828d8aa6ab212c08581a328ca4efc42c52f3909601e4a1a92f0a8f7517c959527fa4fe3d64a3d51558b32455293fc84b24fe4bcc9aa947b069e215c36c87ad07fa41dc969884d24c20ce46ab8d2d10963d2c79b8dff10c24b84891903f1f323d6c70352e196d21eb49aa83fd20ee51ec970834f10ae1b649698b0d15ea4bcc9308a7b109a405c8a68d2d1096509466b86251e9650d4964932b1542349c5818f9d1e6e37fc43087eb1e0a507c6818d5724323b841188b33227e49d440889cd26361c145008fa91d7e2bfc7d1915927e24d645d98f93228e38ac74d903b23c216542cd8235195e3294764909521764faca1486fd277e2f8442c80e900f24b8c7f18f07055a3bd46e78ddd05f60bf438f93731c2e380c7058d2f28a23d3c75e8afd22be455c8008ba9177a344c5dc8ba32152383467f90631b893cdea3d9355069e0ff43d692f310ae498483b86d925a6213442594251e9650d49648d570fd64efc42c80791e0a0ce49b28e071e6e212c03c8d03021641b42c7858726de52748f08d811b06420481d8ee099ff50a47708cff21a93d2e425807925e14b86a12935507fa41dc3d68d2d25e651ec681884b26d620443f9886125c203ac7a5884d240e4b4c42b86e10dbe41d2970c84b1a5a4bcc970859d00f23d84a1a91e120764554a3d91bb109a1eb4a12936b10221fcc96b941f0e0221649aa8d5707fa41dc681810b00b25274918910d1ace0634a1088570db2504c6c552e1909651eca1287011d8621627b0cf61109550969aa88a128f54d569aa884b28f65094761870110b13d8603c92f0a6ab068ca3d4d998c463662a12d4250b1e212ca3d8d2d25e64d54a1a8f612376213468187ad284a3d042ce8ef30b321c0442c92e11bfe1c1496b886107160e4c1ce839b224601e407380e9281247f490c94a310c63a346ae9047230a338c8c04f6181d64d52914c5170c4a478a9aac84b00f24bc2a12cd2d25e61eb4380885925c251ec681884b284a4d54a1a92291e6e1df49e692cd1de6347415993b710ae4b5c93090311ec24784426863f00f2039ca0494a310c23a34823839d230a218c6719180a4534d54a1a94251a5a4bcc3d6870128f6340c425941f1bfe4b5c430922901d63d848aa91e1109a40ec07380e90216372c6ed91cf293a215c0f4916f073e3b82914c7ad1a5a37fc43092f325ae1c149aa94250e022164970947b1a06212c779839b073a48a46ae8d5f1a9a4b34159885724c203ac7b0884d00f2039ca51904710c646146719180a4531eb46ff8861286a03ac7b0915524314d56425807925e14866426838b1efe0e4c891903f1f323d6e0db809b1eb550960d1947aa5c3212ca3d92e1284a1c047618858a5c34b84a12884b078e34b4979947b1a061c042ce859910b23bcc90c8f370f0a4f349aa92291a3a215c03c905b10c2369c31f92491fc23de282dc7750f5a3bcc1e3905b07160e4c70c946b258248bc42687c30c1a1fb26d3c3c70f5a21843f992491b4e41bca475219a4324bcc68187ad284a34b4970859d1de61c0442c859910960f1ca3d8ef71bfe1fdc430905b07160e4c70c946b21d621340138fcb0c1a46ec42286d9204648bc3f691170f8619b47045219a5e6340c3d694251a5a4b842ce859928f6195c32c921910c247c4a4552e1a84a4b84425947b0e023b0c42c52e1a84a212c1e392f31a5a340c9708f3d1e6e1e143be83c1251621849248f7d1fc31f647f0528ba8f634b497992e10e02216479e877d256a3cdc681942507823d8442683f110960f1c945839d2076504279ecd2d25e64b847b087ad07e2212c1e3947b1a06507c6ff8f3d10c240ec8768ee0a5c3212c03c80eb25e150960d1947aa823212c69692f3282201e43c28f370e0221641ff83c928f6340c8f08e81286a1f743ef90d920ea398c059942525c200d442b935d01164aa4176918523ae37d478392d5208e462279ec84b00f24784a1a92f0a5f301e4742535d8792218431f87f323c24d7439192f925ae37cc02c8f3d23164e448ec548b90960d2c700905aa5e74bcc07588509c03212c0818e851a12473a979d47b1a065182a3dcd2d109251ec31192f3286a380476a94190b46522a700c0eb25e7212c03c92f0a8f7214407588511a06069c8d053a5a74a3cb2696c84b109e34b4a3d92f30c1a213403c906ca6bb14448f052f3a8f6213c681885125ce184c42680eb265951ee4258d2d28f62134427807920d951ee427884b1a5a51ec97392f326ba38047a085a30b3a042c7ac87ad205650bc42b803323fe01643808858a057212c03c902b22f2042c681940f2236) (q (ReplayFast.packedGroup 6 0x42142888f5900a2043403b92ed0e02404442c937d1bc63d743709376a5db10ac7f450f9a1be3c1442d8517248a340c41b8f5921f2211497690d91e82506c9188f59210a378c8de91910b663f1493c911b0852060286ccf7d1e094bb67ac90851bc614b4a4d919122f201e446592ed24f143e686f8f0510b6145c20190f8a1bf3c14842885b0a2e491441b8f591092168c86f8feb0ebe215c7d791010dc243640568077278a211286fcf051092168c7bec46508ae3df2782cd03224d49e680888570d464c343938e0922e21d2c7fd541ba5da3c8c79851718cf23d4a922c7ab1eb1360603d82f11fd1414e02c93472262505a825c18106f23b028ddd195208601bc804523180f24bc29a1c7f710213a0681d82471d014e7637b88589f0b404c2058810a82f01640c5941703013b567ac8e81250a43828bccf592322177403c810b22f2078278bc5b31ea5340e41b8f590c321674a3f8d03233e216a681cf590c321eac9464e6f839e46fa86bc60321ad4c0e981884c9aab3554737534580b20dcc0c04ffb9ff6215aa15d3d72855449e8938851034e4682893cf590c32449c72a87ab00f2464403b88450a5a3f1442d88490346519438088589cd321240d191fca497492c7345127a5e2216a9cdc0591ab64cea7c0cf81056248d293fd3b71fd14e3e30c87ab0a2e336c7ca9457006641dc8e55287a37a4a1c8df4e058b5a38149c75377806602b2702c7c50b5a3812778cef1109147ee8fd91009eb33d6442d4d5582923552670c047031633848c04f7d9efa2182694c3bb07720de47bf5479a8f234a268bd1cf2396345c9bb4f5990663d64424927f273623943af876310ae449c0758851268a340c4308f171ef1340e681884b01d601e476a8f411f0a4e729a2c84b24fe449c07588511eb221249cd876310ae1d7c68193451e8216649ce934310c248c442791bb2076412c3229053109a36049229170a3774e6c7ac8849224e23947bc523190c203aca1a88e5204d4d0e07588510b323d041be884b079e50d403c8f7f268648c442791bb10994d1689380eb1eb221249cd88e51da9449e425807925e13e164258f85224e4d129cdc84b00f23d64424927f1a064e6ca0d80eb10a249e47a085a306fa3c147bc8f1710c24b5c21890df241621347ba9049224e3dfc9ce8857101a4982782cf591092506c075885124f2168c7a0939b109601e493f8d030f5a0f141e792610fd2215c782939d241240ec94c863b0c7e21849e88f7ea4134e6c7bc941aa4f3506c9cd947ea533213c81d83c5079e0f443f48f0525321914825884d24f248249ca4f7590963c2c7ba541b909601e4978539b9eb2212493f862310a2069c9cd4f599eb2506c42794611e02184c425927f1a061eb41e283cf20824e34430840b1f9a088c9378d8b27ce031ca394fcd9096340c93f94611e02184ca0d86df0f5a0f14820938d109e21847e6840b07a22144885885923c62184681884b20763b6c757931d1e59442e681927f1096518436f8f010c26442c3d683c52836213c9c6886108163f341e79041206e3f4c4288cd707a20dec0d1945f27fa48a40de8e3920763b6c17e9110a06f2184427810b2532068c1be903704463bbc8ef87a319bd3f36a1a85171f99506ea0d91f12609506ea308f010c26506c0758f01109649fc1e294610f5a447c3e2938d10c2184c82086df19ae0f3c6818e99283606bc677943d2706496488388591f72040c70080a523953ee643083d1079e3ee47bf841f077646bc7838ef522724d42883c84b1a06517c03c8e009d333d640d1884b24fe0df474c884502160624a308f010c26441c36f8d030f5a0f141e78cd722164e344309221293a0f047bf8d0d248d527642c949d24014886a308f010dbe212c93f83cf0216068c1be81891a0650f49108fb91a1a4be2910d43d0a2e0f143d68f9524415276a1a875f0c26515c6e55107a20e506a910c61328ae1eb491088570dbe335c6e553838b3a4e0a883c1a126c53c06780885124fe03aca1e4f019096042c7809107084249fa883c84b021621348839171109d441e7809107109a5184312884b24fe0f143d690410dbe335c1e785171a0652749b294071dba16648e591cf015240fc0f194930c7e352a76eced30cca4aec76e5365909649fca4e81b900f24d94a3086250dbe442c66b83d1079e145c681945706fa4d8c8f98e9903023e2442c855b0ac6392c9d251079096042ca3085170dbe49fc312884b00f23c048838cd723f61d7ca2b91caa8c3212c085946101d62144425927f00f24bcc42794731a063dd478090650f5a0f3c426860d1cca51d47bc92570c8a437c74286d910ae362c8fe8f051c353a163d687e71e0a362a6ccd0771b3247ec8e554619a06518442580791dd24bcc93f8e850216213c42580791eea3c0483287ad109a4ed443081af25b93a16425810b1d093ee630687ad078a335c9da8fb910c14a9695283c09d0b212c03c8ee924fe4bcc42794731a063dd47808e8520ca1eb41e781bf109a183496993b519ae1f9c4308f050816481c7bf8d8b207651f410391e307821444216918ca40f18346cc920723f6215c8e592d11e823daa979cd0325e621440759460a8c7498442b52f3909601e497986e11dd21b64a1a80eb10ae518c085884b00f246ec42680331d0a079c1a781a302b54bce979884b01d6) (ReplayFast.packedGroup 6 0x3c1c1c98f97237e073498b4f979f8a14b42ac85571f2e45fa8cbcec1255a4bc442d4da9908a13242ee8da9232d39f6430884d1cfa39e48df81b7039a4a8a686c187254634346838e78a8ff3b04956885b107251fc97852ad9eb2395403c92ac9d831eac7ac4d2b80b21c0442c5459a5ae1c148104e9f90b61b7c42d85171eb23a7c41c94591a563b047bc8edf1a853b067ac885b1d820d2442b849728b234ac28b8e9f09de483c9ef903b1cbe46442ee90e30bbe213c86b884ca8b33d040d394589a573d643d9885b0a2e3a7c760834910ae125c277920f067e0cd41a59077107234ac7bc885b0a2e3d6441c8d430f663a7c42b849709de4f7ca498dad233243bc94f8dd924623d4c6d190969b5b3d643da87b31f8a17342e38dad20ba485c87293289a573d641a4885727be0cfc1a590772076397c8cc85e9109a02446958f8f1eee40f44274e5fa0760cfc19a8fc51b5a213c31d863f27ae213495180911f1e34248024ec190b63b047a081a728b13b06760885b0a2e20e49228f591d3e1c0442c8e5f06fe13bc1dc8e391ba23d4c6d191030bb93b7e7ac870124622164a4c9190a1af02448b24ec18f563d62941cfc528ca4a0a6d6cf591f8a14b46d68ec0a6533d64427884d0b5218ec30a932921ae3f14296884500a2417476f9217219247943fc8f1d1c121f2c72790a2a1c70d2442b8f59092e3a7c9ef833f066a438c76088a32429438e1a488571eb2125c74f93df067e0cd47768d5b21c63d0477f52a3867e48ac6c5836f25453c76426863b0fee3c72882c8491f8a14d48829168a65316c499452459eb218649224d819b0246ea922c85b106e491478290f9284e3fac88c88571092042c7345427a1f220dc7ac8f0524ae50d442d80eb284e21240858f3110ae1b6487c8d03106e3d64782943501d6509c424810b24ae216c79888572236062c0c08d7b1aaa007c04d86a326d603a40738f79111a51d49228701276e3bd442c92d726c60e146708811202620544308ef105fe50ac4668fa7236218ec1d19417109d3bc64248ef110c60574983542b90c250ac76d884f07ba515287cc8371eb23c14a1a924510b643e4a3f92e9250e3f1487a8ed10d923d4a768ced11f5d4a1e7ac883710b6491478290f9223221247f5885700664ba4a3f9257250e367492591ff26c201649ce5287906e3d64782885b248a43e488c88491fd6215c01992870e022162974c8371e0a216c92290f922323fac42b91911f8a39a288cc5a328fd43e641b8f591e0a51d492b9435248a216c68190f9210a09348de919123c6509c7e288491e62215c351911b2232062c0c08d5525d235ec04d86fd0e02459442c86f3109e0e1484c8163282e339c9a491cf24e216b475b8d731fde46c47a18ef4a1f320dc7ac8f0528ea495ca1a924510b6340c87c80eb1ef2509c88a8dc9108a235c26d84c9237e3b9408781011cf6213c9a386c91ea54d1e7ac9099284e3724422870110b201649a3905319ce4d2471192710b5621841ee930d10ae0b840198fbf1aea3d92986c8610d464c3477a8e091e861dc47c28eda9cf7040408788371eb23c14a1a80eb284e03a47bc947524ae216ca0c902727ae18a42da8e7b22ca21349a48145025e051c04e8f49285a3d0c84890cd0e023bd442c8f070d464b5c02c90149dcb3d6441b8f0524ae340ca1a80eb284e372442284c91ef251d4922885b1e62446442b86a32236062c0c08d551af6026c8b2884f19ce473c36c8ee50e02218442c8f851ae2505a88ac8371eb23c14a1a80eb284e43e47bc947f28ea495c922885b1a0646447e28f3110ae1b6488a5165a7ae459288ad1911f8a3cc442b911b031606046bd91190d461c0477a8859222a0e148088811109e404c40a8ce71d9a515287cc8371e0a21242d1947e9e0b491442d88371eb23c1487c938f1f2a2124a2b810b00f23ba46cc8fae9f2b4e3c41b924510b643e47f588571eb2168c7ca875f00f23ebc8808daea71f20dc922885b21f23fac42b8d03224e42148c88fc51cd23d64681885b248a43e48939085106e3fac42b91911f8a4e3c2d1852d0ebe47ec4228faf00ee36be37080aca71f20dc7ca938f109143e687c807925e2216a87ccd03106e3c147ac90f928ae491442d8daf210a46f48c88fc522324ba4676845908c2091c430870110221fcc42c92f1109e50c49a2807b2132505c0b192ff1a9216b49a44ceda48a3d646d78d03106e3c1487c9457210a46447e2911925d246f442d91e32076446c0c084290e02204442c92f10c520e1403d884f21324bfc2d68cec9b5f340c8934d559aaa472a808d0111eb246f48c88daf0c5216cc7e288111ea63cc43bb879d0f361b2442b8e0922e23fec8d6917d108a09c401a807722fd43e67828d03106e3d64424942708ca449a782c85b24623d649228f05210a464442d90f900ee21142968fc5106e3a047f58e6910ad43e6978885a9d03216c9188f59248a216c7408f411a0643e44278f05210a14448de919121323f1488d870110b24bc47738d8123763bac97f85ad26053a0642d92311eb2216c922851121f2213c78288371d0242148de90df00f601bc84c870110b201648ca93030b5a4bfa86fd2f110b543e6782908510b6491441b90f921be211491893c51fd6215c84291911f8a523286fd0df10b6145c41b924521f23fac42b80331e0a))) (q (q (ReplayFast.packedGroup 6 0x45e4761922f28e24b049a1524190b61c0442c50779da63b047ac885b109233d4a2688451f8a14d4380946510b13b4e7ac885b1d821eac6ac884f1072498442b8ed30c7e41dc380885905624b5c92088452936336c8c89085213a43347d74cdb9ef248c283bd1031eb13b4e7ac8ec10f56216c41c926110ae4ab49228d59109e2184769805905624ff483b834119b63ebc37086c926f63c5c84292350b3239c49404f179eb21eac42d8f170bb94dee7e2852d26f53b4e42d870110b13b0642d88391d82495c0d188491da64ab49784ed38f563d62760cec108ae218423288c3210a216c41c8f591da64a1432293f7204e21246c0944d22d23c848fe92cb1a3a519470e91050b1a36a47a952cb9d8247f402c90271092216c9fb8d5908ae2184769864508be20e442792cb1e5d47f642d870110b1409e42d8ec127ee20e422b88611da619147bc92ad25e14fde3d58f589da73b0422b886108ca230c22f908510b620e47ac884d1da635649fb885900b2409c424944d1b0247f442b9125220a46448bc83c721c23b540c6920502d64db2892ced310b63b04842884d1186409ca2688451eb221246c086fd224a4fdc42c845710c2117c41c8ec320a646448de884f0b6618fc3f98f2b1022413c6f98dfb21fd409e9fb88591da621347608465210a216c41c90271cee3df47388f4d1cc5409e7608ed3204e213c9fb885900b23d64922885b1ab2213422b886108ca230c84288392506519499793150bba46448c9811d02be51a477691e307c640ec80193b1011602341df82ad0566218a813cec108ae2184232845f210a216c41c8f590c7e1fcc8138f79102248c4391919127e6413c6f9852f1e8d4fde380885a9b033f1408591909da71eac7ac4f7d9d820164232885b107216647388f7d1da6213c2888d809a430ab46904d1d80b23de48b98d80a81b0164a064ec190b63b0402c870110b1380e72a807923213b0676088490346216c6ac8ec110920d2c7018d1d27ee34ac42d88391ef24b5c8b64d2ba48a0f04424885b10723d64a268845030234ac7e2810b19be0e648c890f509b6474a797c1811f8a042c79753f7a7ee380c68e885b10724b5c9468f7924fd4fde426885b10723d6468e8f791c064914760884906964fdc42793e122e635b40c081851a563f14791810b026a40248df820920354fde7608849248a0d2ca26884507823474701885b10723d649fb87f32262429c0c08d2b02160e648c890f5209e136c79550a790920d2c66f8d2aa2633f140c053f79d822124922834b10c2337c6954d1d90b6356481d8e03248a3b04424834b10b63d641dc83c11a3a4fdc31d8645109e218466f839d071644c488290a7108a412c07380e928b237341ef843f1dae448c7578d17017a50347ff92eb0bba134c8104ed781d2039c7ac9105251a213c424834b07720f0468e8ed7237e335443180bd1ffd3736a2c904b01ce4914760884906960f049fb864510c218ec427838b080a373400f8ce9017a4edc96b9020a8b34fdc31d884f28b2216a825d2451d8221241a583c127ee19144308e030c76213c66f838b22624b5c8b650a7a14e2122898d13120954fde9228ec110920d2c1dc83c11a3a40ec701885b1eb221349fb910527ae213c9ea8e6f07c22184a2d940b01ce03a4a529029017a1c1496b9020a8174b5c8b64e6f909e3d649228ec1220a2134424834b07720f0468e8e0310b61014737940b011645b4074809b1f9e373481481e71baa35f405e91e6a2db4a3442d87051fd14f569ea93b725ae40829ebcf59248a3b049fb91051c064a34424834b07822134a51903b10b64f5c31f8861071645b42028e6f1b9a026ca05808b19d24edc66c516d90c20e2c1ce8f59220a4a34424834b109a528c42d82df05b64edc8b6940d1d2a0bb495a80e7014e3a9c9df91cb201a3ca29fbc84d2076380c9228ec110920d2c7ac8d6d030234ac7e2810b026a4fda701c7ab1eb135b61e08d6d1a5706040c28dd522613b0642d8ec1107234ac7bc92ad25e134ae42d8d2b00b21c0442c4d2b9a561914430863b109e3b0442d8839248a380c7389257256635640c2818102d6058c785922b21ea3bf4a2c83c1108a3dfc7dd8d611ac64b5c9569021230e410c70e8f5299d30ee41e08ce92701380e42d8ec1255a4bc2823d0471e75502e047808725d6502a8b6c84d22da380c8039385237d34ae42d88391a5639c476092ad25e134ae42d8d2b1072495c76092ad25e134ae42d8d2b232e0cd442d8d59252a356c4275295a32e491442d8ec11ab240ec9eb863f252a39f26acc37f1ab139f67ac8e7d067e3434680922b1b1641346c1909ea52b3f1468687012529465e42d919700b21c0442c5197a32e03a4073903b1d824ab474f885b248a51fc4279459230139be8038e6f2009460642692d70e021c1442c918106fe3cec9a082ad262a061468a906310c6082c0588cd11eed4ace7e29465256551669ea9458a8ff465c07480e728fe195481d8ec110b649149eb863f10c24594202941d1e0e3bcc42d8839248a3d64380885926760dfc42b86d91f6a3bd46e78f5321ea526c7c588449de7216c9228f59283a4ab47e2852d1de60ea468e839d030e47446af8d3d1efd459631f886127ae465ca3f903b1eb23b04956885b248a1b8417080a7013a45947c79005277e342442c8d291e76) (ReplayFast.packedGroup 5 0x1eac769928d10b620e4738919e9ab346447698f5910b63b046ac91030a6a21244228cf5281146467ac8ec10f563b4c87a908510b64644a0a8e771f8a2114424802719ea472a769ced321ea01647ac924510b63b043d58d59210a4e6c41c909d1d862124a32818524c2440c08e810710ae17742d485ad109e3bb485f83931fe621849da87f10da6415284ed1911f8a519287aced327363d64760885b1072491487a909d19ea4ad479d8edd1ef250d407580e724e25064430884f07160e6c1c990eb2246007c68b9047017a4edc8564f799d8249147ac885b213a33d487a8edd281221147698f3b1ef21eac9018e03273620e47749479276a21841c590eb1e424b5c7a98f191b513b7684e8ec1248a3d6442d8f790f56480c7018ed3107249842cc8e7110ae3b74966851125ae05fc7f4509d9ef23d6476087ab2406380c769939b10b621242cc909d0f5620e47d791c3231e4da433250f59ef2216c41c90f5109239c473950f5a7363d6476087ab240646fc87a8ed310b620e49228cf5279a0dec966885726ce1f147a953cd8f5620e47c0885705624f347a98f3f1b7638127c0c83926ce1f147a94e739eb21eac9018e03233e216a7bcd2031da64e6c7ac8ec10f56216c41c9245224e51947bc8e730bc246fc76181d310923e04a314e738f5639cc9b3935aa4073b4c9cd8f591d821eac42d8839248a3f14a32928d0a5614d4424884519ea480c029802710ae45fc73f91cd1bc209bc68593c29da7216c3808858a73721349cd88491d8249147ac885b19ea3b4c3d588391ab2513442294a327de503495693151e4650d47bc80e728ea40f484284c926760ee442b8f0726ce1b648fc503d90924ad4a268f590bba464481e8d8122f218ac6e58ff7239e51c47468d2120513c8e7ac87ab251a4bc442d53158e02216a956c85b0e022162a51ced31eb2491442d8ec10f5635649cd884d109233d4a5192ad00b24c54a3292b51e46360408781011f7a421492892a4a55b216c3808858a7373d6442d87ab27364ab441c8e7125e14e6e7698f59248a216c76087ab1ab220e49308857273621641588d651eb2491442d8ec10f563564769939b10b24cbca3291031072498442b92ad109a464481e8fb126be3e0481d824728ea08248b992f4a7371c0442d4d65a10a35949cd535fa8ca42fc08e935ea7df4fbc4244ed3909e3d6476087ab10b620e4769907727fa218431f87f31b8e336c87a8f52a7fb3d6476087ab1c06491442d884919ea51344228d5910724ff478392410562215ca1793670db21d5c6f793b71bc6421426491f9286a449c9a5923127ea47143ba88109bc73d643d591911bc6)) (q (ReplayFast.packedGroup 4 0x449c22d92c310b64aec10e8ee6a1cb3d643d590e524622144818938b264d43967eb923110a23d6407590e51e1a40c43c287750a5639248d08f410342421442787ab0c3a3c7c8df93f5244a44cc8cd508590a203ac842932ca34348c442880eb210a4682786d23110a203ac8429126a1cb48c442880eb27153f5e918885101d63f5c0d391a0a33b03ac0d392311eb2467440890e51fae3c347e250e5a1ca4b0a8cec463246246828cdd19b233a37c46d94fd788c63f5c4268f5924621eac9d092e69f8b48c44288fc51eb2213442785a90c0e1eac2ee908501d6069c8d04fc59f8a48c44289499273621627e2cfc5251a212407592311cc13f164248fc51eb2213442785a9034644b49468f5908c6116ca32886110b223cc817512da25a1614428845b10c2213c3258d86a26713a48998e5521e53b9e47b8ee6a93352647ac4ee790c2213c3f986fd0de63b9c85092b8a7371c0442d51338dc2216a896d12d10b54ae695c8860a25b48c48965225a0621d3c3f692250f7244ca946c85124633d6430c8f590f5648c4946885b10724e6c92b92f0a463216c41c939b24ae449c9188f591d821eac42d88392736068c424926110ae42149e2926910894e6e7ac8ec10f56216c9cd90f5210a46446ac85dd0b5a3b4c4248cf51b963e0442b4ed39eb2) (ReplayFast.packedGroup 1 0x10b61c144238f591fae48c4428933123393d663d58f589faf48c442880eb1eb23f5c918885121ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000020000000100000000000000000020001000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000020000000100000000000000000020001000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000020000000100000000000000000020001000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 96, 113, 188, 221, 249, 253] 0x2200000020000000100000000000000000020001000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ false
    have hv : Q7.OrbitH7.ext p d 110 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
