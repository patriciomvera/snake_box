import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b23244c889)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105603404)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x12581a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x1408d0)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc0d7a2f2)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11e635468)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf05d9256)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14e86c)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb55632c4)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10fe18268)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe45c124e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x150e9a28c)) (leaf 0x1fa3d4768bd)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xce595242)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12c6514a0)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf95eb3d4)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x15226444885) (leaf 0x18ff182b0)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 31 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023fc7c8f7)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdedb624c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x145e84286)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc758730c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x125643274)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf4de2258)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x17aeee2a4)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xbad6e238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1368bc)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe9dcc252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14a864)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd3da0246)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13e84c)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xfe5f525e)) (leaf 0x1d63346588b)) (.fork (leaf 0x19a27446885) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 57 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 10 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3d45e8b5)) (leaf 0x13225442815)) (.fork (.fork (leaf 0xba15429815) (leaf 0x108e0a412)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdc5b1360)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x142854)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc3d8023c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12163b272)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xf25dd3b8)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x1706d95b0)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb8569236)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11361f43c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe75c7250)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1488e0)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd1d9c244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13d8ca)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xfbdf03de)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15226444809) (leaf 0x63e)) (leaf 0xc21741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(prev h 18 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(prev h 54 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(finish h)⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xb2d5e2ba)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10d613266)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe0dba372)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1458da)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xcad8e240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x128e4a492)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf6de625a)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x1558fa)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbdd742e6)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11a62d26e)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xecdd23a2)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14c868)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd65a5348)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x134e624c2)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xe21842884f) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1a625449883) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 44 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c236450899)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x107607262)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xdb5af35c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x13be704de)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc1d7c23c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11f63746c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf15db256)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x14f86e)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11b806)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x153ea028e)) (leaf 0x1fa3b45e87d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x122894)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12d6534a4)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xfadee3da)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x19222442809) (leaf 0x2b9)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 46 6 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(up h 68 [66, 100, 4] (by decide)),(start h 4 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb0d5a2b2)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10c611266)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdfdb836e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x148e8a288)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x120890)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13b846)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf5de4258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x154878)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbc571238)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11862926c)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12a824)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14b866)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd55a3344)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x133e604be)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1005f925e)) (leaf 0x1da3446688d)) (.fork (leaf 0x1422444788d) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023fc608bf)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x109e0c416)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdd5b3364)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12363f272)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf3de0258)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x151872)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xb9d6c2d6)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x129822)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x157ea8290)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd2d9e244)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x130e5a27a)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xfcdf23e2)) (leaf 0x19e3346584b)) (.fork (leaf 0x19a23445885) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 47 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb3d60234)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10e615266)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14685c)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x121892)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a64d498)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf7de83ce)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x15787e)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbed7623a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11c63126e)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xeedd63aa)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x10117b) (leaf 0x14d86a)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd85a9248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x13766727e)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x131832)) (leaf 0x19e32c6388f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 1 1 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba3344e88d)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x106605262)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xdadae24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x13ae6e280)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11e80c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11ee3646a)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x16c6d129c)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb65652c8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a268)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1288a0)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1478de)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xcf597242)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfa5ed25c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x13222442809) (leaf 0x2b5)) (leaf 0x3a06c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(start h 2 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x119882)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1338b6)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xdf5b724c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x144858)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc8589310)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x126645274)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf55e3258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1538f6)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbbd70238)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11762726c)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeadce252)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd4da2246)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13365f27c)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xff5f725e)) (leaf 0x19a32c4584b)) (.fork (leaf 0x19a2b446885) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 3 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3ec5e8bb)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10960b414)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdcdb2362)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x141e7c284)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc458123c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12263d272)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12c8a8)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x173ee02a0)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb8d6a2d2)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x113e2043e)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe7dc8250)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x1576a7290)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd259d244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13065927a)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xfc5f13e0)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x15626c4788b) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 47 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11a804)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10de14266)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14ce9228a)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xcbd90240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12964b494)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf75e73cc)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15687c)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11d88a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x11b62f26e)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xeddd4254)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1656c3298)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd75a7248)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13f8ce)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1a625c49883) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fa3b45e8ad)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x108609264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xdbdb035e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x13ee764ea)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc2d7e23c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe3846e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf1ddc256)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x16fed829e)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb7567236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1358ba)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1546a128e)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd0d9a244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12de544a6)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xfb5ef3dc)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x2bd)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 46 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 21 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(start h 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb1d5c2b6)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10ce12266)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe05b9370)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x108175) (leaf 0x149e8c288)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc9d8c240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x128649276)) (leaf 0x3d03e0780e91cc39054068))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12d82a)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x181efc2a8)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbcd722e2)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13783e)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xec5d1254)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x161ebc296)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd5da4346)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1346614c0)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1015fb260)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1a625c4a893) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 34 3 (by decide))⟩,(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 23 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1f23a46c8c9)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x12689c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1438d6)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xc6585308)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13a8c4)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf45e1258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x152874)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11c808)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11562326a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe8dca252)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x15aeae55a)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x123816)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x13165b27a)) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12f8ae)) (leaf 0x1b63346588b)) (.fork (leaf 0x19a2744888d) (leaf 0xe21b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 16 2 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb45612c0)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x134838)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14fe9828c)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xcd593242)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x13c8c8)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xf8dea25a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x13222443885) (leaf 0x18c7112ae)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbfd7823a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc216428821) (leaf 0x11de34270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x168eca29a)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd95ab248)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13866927e)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xe218428811) (leaf 0x104e02262)) (leaf 0x1a233c668c9)) (.fork (leaf 0x13225449885) (leaf 0x15a29446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 1 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d232454889)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x105e04262)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x12589a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x13a66d280)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc157b2f4)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11ee36270)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf05d93b0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x14e8ec)) (leaf 0x4c018))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb5d642c6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x110619268)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x128820)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14785e)) (leaf 0x1fa3d46e8bd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xced96242)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12ce52278)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12e8ac)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2b3)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x119802)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x133836)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xdedb636a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x146685286)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc7d8830e)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x125e44274)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf4de23c2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x153876)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbb56f238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x116e2626c)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea5cd252)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14a8e4)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd45a1246)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13e8cc)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfedf625e)) (leaf 0x1d63346584b)) (.fork (leaf 0x13a2344280d) (leaf 0xfe1ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc5e8bb)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10960b264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xdcdb224a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1428d4)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc3d802fe)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x121e3c272)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c828)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x1508f0)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb85692d0)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x113e2026a)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe75c738c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x156ea6290)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd1d9c336)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f125c)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x11e23445883) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 47 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb355f2bc)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10d613424)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12781e)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c69128a)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xcb58f240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12964b276)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf75e725a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1857032aa)) (leaf 0x3a05406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x11d80a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11ae2e26e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14c8e8)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x124818)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13f84e)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1a626c4b893) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23a4588a9)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0xb215429845) (leaf 0x1328b4)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x13e6754e8)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xc257d23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11fe38270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf15db3b4)) (leaf 0x1171bf)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14f8ee)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11b886)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13583a)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xe5dc4386)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x153ea053e)) (leaf 0x1fa3745e87d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd0599244)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12de54278)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xfb5ef25c)) (leaf 0x1d2364688c9)) (.fork (.fork (leaf 0x15226448889) (leaf 0x2bb)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 18 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 46 6 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 9 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(start h 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb155b2b4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10c611420)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe05b924c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x102175) (leaf 0x14968b288)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xc958b240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13b8c6)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf5de43c6)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1548f8)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xbc5712e0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x118e2a26c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12a8a4)) (leaf 0x1fa3045e83d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14b8e6)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xd5da4246)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13466127c)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1308b0)) (leaf 0x1da3346288d)) (.fork (leaf 0x340580a012223044010) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1a2334648c5)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10a60d264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12681c)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x143856)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc5d84306)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a844)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf3de03be)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1776e72a2)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xba56d2d8)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1298a2)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x157ea854e)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd2d9e33a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x130e5a4b2)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x12f82e)) (leaf 0x1d636c668cb)) (.fork (leaf 0x19a2744688b) (leaf 0x15a2ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb4561234)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10e615428)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe2dbe24e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1468dc)) (leaf 0x1fa3ec768bd)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xccd92242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13c848)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf85e925a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x1578fe)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbf57723a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x138840)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12b826)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x102a03) (leaf 0x14d8ea)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xd8daa248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x137e6827e)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x1318b2)) (leaf 0x1de37c6788f)) (.fork (leaf 0x13a2644a893) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 1 2 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1422744c895)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x106e06262)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xdb5af24a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13b66f280)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11e88c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11f637270)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf0dda3b2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x16ced229c)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb6d662ca)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11161b268)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xe55c3250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x15369f28e)) (leaf 0x1fa3d45e87d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x122814)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12d653278)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xfadee25c)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x2b7)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 46 5 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 21 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(start h 3 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xb0559232)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10be10266)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1448d8)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x120810)) (leaf 0x3483905a0ac15029451024)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x126e46274)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf55e33c4)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x14621441803) (leaf 0x17e6f52a6)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbbd702de)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x117e2826c)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd4da2342)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x133e6027c)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xffdf825e)) (leaf 0x1da344668c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 0 1 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 82 [81, 84, 86, 90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 58 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023f4608bd)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x109e0c264)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdd5b324a)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14267d284)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc4581300)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xea19431845) (leaf 0x122e3e272)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf35df258)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x173ee05be)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb956b2d4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11462126a)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe7dc838e)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1576a754c)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd259d338)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1306594b0)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xfcdf225c)) (leaf 0x1d633c668cb)) (.fork (leaf 0x15a23445885) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 55 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 47 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11a884)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10de14426)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14d69328a)) (leaf 0x2023f47d87d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x121812)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x129e4c496)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf7de825a)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x188f0a2ac)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbe57523a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11be3026e)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xee5d5254)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x165ec4298)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xd7da8248)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x136e6627e)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xb215429815) (leaf 0x108e0a264)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xdc5b124a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x13f6774ec)) (leaf 0x2023e4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc357f2fc)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x139842)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf1ddc3b6)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1706d929e)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb7d68236)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe6dc6250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1546a1540)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd159b244)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13d84a)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2bf)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 46 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 9 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb255d2b8)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ce12422)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14585a)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xca58d240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x128e4a276)) (leaf 0x1101e9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12d8aa)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x15587a)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbd5732e4)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1378be)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1626bd296)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd65a5246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x134e6227c)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1a626c4a893) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 10 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3b46e8cd)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10ae0e264)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xde5b524c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x145683286)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xc6d8630a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x124e42274)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf45e13c0)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1528f4)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x11c888)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13683c)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe95cb252)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x15b6af55c)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x123896)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13165b4b4)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xfddf425e)) (leaf 0x1b63346584b)) (.fork (leaf 0x15a27446885) (leaf 0xfa1d41e835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 36 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb4d622c2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10f617268)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xe3dc024e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x15069928c)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xcdd94242)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12c651278)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf8dea3d2)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x15226444887) (leaf 0x158880)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc057923a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11e635270)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xefdd8256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1696cb29a)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xd9dac248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x140850)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x105603262)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16a2644a893) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ce1428c1b051134c625684b719cd34be3c981c703e6078a696c6e30dca056a693c2ed05ea3392679caf319e62bd25edc9db19e22772690cd1d122a34845ed4d1d9a3234746934d219a3a34844764d199a5634644674d1d9a3234744694d2b918e2324694cd290f0a102c3c14d2980b21e0420887829a4f23a447988fa9a33346468988be9a3334645ee88ae9a33345468c889e9a2b349468a888c9a4b22144438d1b80821e141f1803d0f01348e62c8d2312cd31664ac8cf712b5348e6918d211a3a25544a288f318b223f447588ed11be234446484270f0531666778d231a2a34645ee8d1d1a2625544798957127e347c495891318b2223444f8d1b115e22fc4694d1f928a250c48d87d31239346e68a8d1917ba344c4a2894312262454480890311f623a462c888d113e22bc45f88cf118e232403f844d0f0931664818901128a250c44288870102113c3c24d2399de348c4a04cef926633bc49a4d239a463474690892f1262246c48e8c5911a223b45ed89131a2f24043e7890297b723cc47e4c59923a246c46387cb1191348668e8d2111ad347668e8d131181347668e8bdd1161347668c8d1d1141348e68a8d229a33345468c888e9a2b3454675887a9a2b34546748d1110ca219c42e885f109e20ec41a87b1106d348e6918d191a3a34846898bdd123223cc47e89171206240444788a11162230446b88ed11a2234c46388c9117e22bc44f888d110a221c04184510f0934866908d13118534866908bdd1165348668e8d211145347668c8d1d1125346668c8ceb10f9346668a8d1910d534566748d1510a133a64248ce91095348e69188f311fd348e6918d1d1a42344c5ee8ceb1a2a23bc47888dd11be316443e8893114622cc46188d511ae232446088b11142223c43d8bdb10a2219442f84290f052f6e4248bdb1095316668c8d1510d221ac42f885118b2212a691cd231a262f746908d1d19d6346468a8d1111b2236c46388c31166228c4488893110a21f4434886b10ba214c0088835107534766758d1d10fd33ae4398ceb10e9348e6898d231189344e45b8cf51171348e5ee8d2311692f764538ced1151348e6908d23114934866908d1d112a225c442887f10e62f7443a4d239a46348444c4d239a46344c4414d239a46345c4384d239a46346c42d4d239a46347c4234d23979e2f344194d219a2634744404d139a2e344c4374d179a36345c42c4d1b9a3e346c4224d1f979a2f2c4184d1d9a2634644364d139a2e344c42b4d179a36345c4214d1b97962f244174d199a26345442a4d139a2e344c4204d1797922f1c4164d159a26344441f4d13978e2f144154d11978a2f0c4144d0f97361e5c5cc4d059a0a2a62686cd05152d342e6828a949a1334145494d07952234163c78a8e9a0700243fb800a9a0300243fa800a99ff00243f9800a99fb00143f8800699f700143f7800699f300143f6800699ef00243ea800a99eb00143e3800699e700043e1800299e300043e0800299df00043df800299db00043de800299d700043db800299d300043da800299cf1e643c887a899cb1e5c3c787a699c71e443cc87a499c31e3c3cb87a299bf1af40054cdd8d76002a66dc6b90015336635b800a99af1ad40054cd58d66002a669c6b100153346348800a999f1a3c0054ccd8d1a002a665c68b00153326344800a998f1a1c0054cc58d0a002a661c6830015330633f800a997f19f40054cbd8cf6002a65dc679001532e633b800a996f19d40054cb58c96001a659c649000d32c63238006995f19140034cad8c52001a655c627000d32a63128006994f188c0034ca58c42001a651c61f000d328630d8006993f18640034c9d8c2e001a64dc615000d326600386130009325e003861100093256003860f0009324e003860d00093246003860b0009323e2fd8002991b17e40014c8b89da000a644c4eb0005321e2748002990b120c0054c838902002a640c47f001531fe23e800a98fb11ec0054c7b88f2002a63cc477001531de23a800a98eb11940014c7387f2001a638c3f7000d31be1fa800698db0fcc0034c6b87e2001a634c3ef000d319e1f6800698cb0fa40014c6387aa000a630c3d30005317e1dd800298bb0ee40014c5b876e000a62cc3b50005315e167800898ab0b340044c5385960022628c2c90011313e1558008989b0aa40044c4b854e0022624c2a50011311e1518008988b0a840044c43853e0022620c29d001130fe14c8008987b0a5c0044c3b80120a540054c3980120a4c0054c3780120a440054c3584860012619c241000930c611f8004985f08f40024c2d84760012615c239000930a61128004984f088c0024c2584420012611c21f0009308610e8004983f086c0024c1d8432001260dc217000930661098004982f08440024c15841e0012609c20d000930461058004981f00141048006981b00141038006981700141028006981300141018006980f00141008006980b07bc0004c0383da0002600c11300012ffe059800897fb02c40044bfb815e00225fcc0ad00112fde055800897eb027c0004bf3813a00025f8c09b00012fbe026800497db012c0024beb809200125f4c04700092f9e022800497cb010c0024be3805e00025f0c02d00012f7e015800097bb00a40004bdb804200025ecc01f00012f5e00e800097ab006c0004bd38032) (ReplayFast.packedGroup 6 0x1e143c58ec11e060dbc0be4f0784d208a41464f038f0a3b047814f058f0a08bc7728f0399c201440494f0184b2096c40887569dff08a41434edd85120a141178ec69dbf3b7c76e4c21984239f277ec78b026601b40c24efb83f63b941424ef98f163b04670813302f93bde028805b1d8d3bd63c28e630122016c7604ef388323bc62108ce29ddf0dcc6704eed8de21da2775c7dd02213ba601c8ee780aa398a772c229045e3b02771c7670f393b8609880b702ad378e08f8de30f193b7e3ca87ff0bed3b762f887949db71d843ce4ed99cc63b5e02a87809dab1aa408c87869da71e14028806f01253ab621b87829d673acc7564ed188d21e12767c78709220f1c2624ecd863e0c5c3a94ecb8aea15f43c581290f113b2602e80531d8f098c1338ce09d8b14e43c44dd5864e0d446ea4ec38f0e0f3c35484c49b6f0af46db87929a8f351c12c80929d8301b403a8ce09d7f1e6c31c8db90e313af63c5817f17de060a75dc0db01ae339275cc78d1a8e168275bc12902b93ad62eb85e10f413ace0d985770f153ac623482591cc53abe0d781b70f1a3ab62bf87889d5700fc0464ea98c5618c46714ea78c8218fc1ac4ea5848a098c1474e1580f638546704ea3831602fc0af4ea183be0bf41964e9f8aa23a762ba85a09d371e2c0c781809d173a2c37e87889d331e1401c808e9d2f07a43ca4e9581c63392749c4630f0939b63ce86fd1cb239b2748c72506ea1e72747c79b0d4a36e438d4e899d121ebc6a04e8d8e361e6a745cdb9067a1e6a744c78117ce2fb400a4e87812e1e12742c43d0f053a0e5f38bed1a861e0a740c7130f3539fe30487949cfb05a43c44e7b86b21e6a73cc48f0f0d39de0c0878a9ceb1e540ea81e89ce71e1c06580cf0f0239c61e084c49cdf1e743b786f11cdb15f43b24e6b8f2a07cc734c1c703d1399e3c284610ff6117a732c79b0d461c4a731c08d0f0939863ca86bf19b617da72fc79d0e4615d43b687649cbb078c3c94e5b8f0a118440284629cb31b543698ce69caf059c3c44e558dae1b646734dc38956370a729c78107c239462d683aa9c971e240db8e4a9c9f13542a64e4d835e069c70f84ff0f15365e3c48d970a71392e0b287889c93197c6f34e3f9c7e2c7a71ece3d16d9391e71f8b209c8b38fc5914e439c7a2dba720c44308bd38fe58d8cfb163938f65b48d0116d5377626a8ddc9c7706ac3c481ab034e06bc3c584ff0a6d37de6fb8b329c7337dc59a4e379bee2cda71acb4304de2d12719cb8905f62e2a718c56f0aea15dc3c4879d06660592717c6e30dca0552716c19f1c3538466dc86f11c221e72715c3131c4638a667f829a9c4f1e14223865108bd389661a8ce09c470bbc1738ce49c4315d42d14e1f8a961e2a70ec16d0f11386e18b81549c2333ec7084e198f3a0e546f782ef19c9385e35486ab01ce1e1a70ac44500fa1e2a709c78d08d21672708c267044d383e3ec83129c1b07dc1444e0b8f1a11b43bf859c9c13154c2b785a29c0f1e343b78e058afa168a701c79d1836307c1cc4d378f361ddc69b4e01896a03843c44dff88d215a42ce4dfd81e20b5c0884dfb99fe0b8c14d4df98252057a6fbcb2f19fa2cc26fac787078212242664df388e216726f8c55701e21e2a6cec4dd1b3937be1ca8c51073137b6094818b02c137ae2b585630aae056c094878a9bd31c643cd4de78d9a1d326f2c6510cb6338a6f1c11b09f61e1a6f0c6e10cb218726efc7630f3937762688ce69bb718e46e94dd99a521034203808d1baf00dc3c04dd58e2e20843894dd38c7e190c3c98dd183f60a1260bc03500621e7a5f2cbe51b9a305c1424dcf989633926e6c287050a309c6158ce09b971b3c17087949b93029c235878498cf319c6714dc78cca338a6e2cce30a06106429b4d979b2e370e2598ce69b831c843b14dbf8d2e1a7c6734dbd834a06cc6a24dbb87621e026dcc6f70de61e241a1879c9b6f0afc16087871b6b0f3c2624db3850a096412a878507ce1e526d8c4a10916339a6d7c6e30ea936b618b831f0ea936ae249848519cd36a612b82889b4f0da4397879c9b4b03a40788ce49b471e2c395844b0a95368601f87949b3f0e6c3ce4d9d89be03b46738d0119c9366e118822b19c136661cc879c9b2f1e2425585010a7136563c68d470b39364e05280a91b2316743c64d8f814a1e326c6c1e70f25362e5e08bd099e733cc57e4d8999e62bea6c3ccf315f136166798af697b72f6c4f44d8397b6279a6c0cbdb13c935fe5ed89e29afb2f6c4f04d7b97b6277a691cd2312f1316662c89649af331644b14d7798b225826bacc5912bd35ce62c895c99df33bc49f4d7199de24f26b7ccef127535b667789389ad733bc49b4d219a4224b26b4cd211255347668e89109acf34744874d199a32239a6b2cd1911c934ae69588cc9ac734ac4654d139a2622f26b0cd1311752f765ee88ac9abf2f744554d159a2a2272692cd2511153576692888899d733ac43c4d5b99d621da674cce9109d3566674884c9a23344441e4d579a2220ea6aacbc3104d354e3cc86fe9aa31e442e34d4f8f2e0dda6a6c78f03b9352e3ce82ef067e0e6a6a4c78100261eac00a4d4788e61e0a6a2c5a30f19350e1e083d11a83005c3c04d3f82d61e2269ec7970f361b941944d3b9a52015421a8d3987861e0269bc6e30e2534d63cd86f10e29)) (q (ReplayFast.packedGroup 6 0x3bc677887829e0b08a47824f9b9f361e1a758c4731d61351e6a387849e6b052c79a4cf999f23cb276cc3e71db141de2038782a0eb0f3c3c14e73817e39ca74fce9f0f1937567948dd49bc333e46f04eb9814a3ae2780cf011ecd3826704878c9be737cc3c650739e521ab2838c3570f3537be6f7879ca0df06143c5506d82fe1e2a835ccf7016941a60b18788a0cf0e543ce50658a9e1e2a831c5a10f1933c667884eea0c316943c6505f8b3e1e3282ec5470f15416e2a4878aa0b307943c9505786ae1e6a82ac75f0f39414e2308784a0a300543c0504f8e2a1e6a826c54d0f15412e29d8788a09314e43c450478a6a1e22822c5f50f29410e2f78794a08317443c9503f872e1e7281ec17d0f1540ee1ce879ca07317dc3ca503799fe1a026a9cdb91aa540d62658786a0670d7c3cd503186ba1e6a817c1c10f1940b62638786a05713343c35029898a1e1a813c4c90f0d409622f8784a04711743c2502187661e0280fc3af0f0140760488784a03710d43c1501981261e1280bc0950f0940560f58794a02733e410a5011811e1e12807c43b0f054036009878099db33b41f5500b8baa1e4a804c5cf0f25401e2e98792a00b17343c94d9d81ea3672801c12f0a1a1e22800c78b18fa31fc2a64fff9bea1e0a7fec3c50f053fee2f687949b4f3a446d3878a9ff31a8434c8ce69d1733e430e4db99b723a2a7fbc1f705093fd61898e0f1e5239c43c34ce999d2218a7bdcf7b13d93fce7bd89ee9fe33dec4f84fef947a29027f6ca3d14853fae51e8a3e9ef33de45314fe99ef229927bbcf7714e13f9e7bb8a729eeb3dd458a4f739ee62cf27b8cf7116c93dbe7b78b749edb3db45be4fe59ef627ca7f1cf7b13e93f8651e8a449fbf28f45234fdd947a29227edcf7914cd3f667bc8a689faf3de45354fd59eee29d27e9cf7714ed3f467ba8b169f9f3dd458c4fcd9ee62cfa7e5cf7316813f267b88b669f8f3dbc5bb4fc59eda2dfa7e1cf7b13ed3f067bb8a789ed33da45d94c5998b225da7a5cf4b17413d067a08ba69a47348c4c84db59b6a1e1a7dfc4d909a6339a6d0c6c91b413ef605b80c519c936e619a8db90f353eee3cd86390e313ee636386c31b4204427dbc3a1073e1e827dacec103013ece19383170e253ec63c2824d00ea024a7d7c1551c360c9c3894fad80b6056a7d5c35b0f353ea63c384c718ee13127d3c6410f053e963c386a51f4713e42624ed98f0a346c1f28ed89f430f043c04f9f87960efc3d04f9d8f061e1c263852908793e6e26284cd0d2e31f46734f998d861e526e8c0a51ba13e5e24b848f09361e0401b81109f2b370c2664f938886387a7c8ccd919cd3e3e3ce83670f1531c66368c711c3d3e363c4850b083214da7c5ce1b17f6056a7c4ce710f0d3e1e0288ce09f0b10fc2218ce29f0304c47c04f8381961e027c0c0b902b93dfe1d687809efb06b42c387889ad3125424781549b1f1de46c74d21886a3ab42048ef29aaf1e4c3c28ee7007e1e043ca85ad07861752769c7851da6024c688c07919c1347e09481350f121bc4675cdc30a713496763879c99df23cc47c4d239a46316662c8cef1a3234ac6898bdd1a2a34946758ce910c6217c68f87871a221e04012885c9a2333bc68c8d2b1a262f7468a8d2519d633a4431885f0f060f1442e4d1f99de34646958d1317ba34546928ceb19d2218c42f885d07a21e0a677ccef1a3a23cc47c4cef99de254c6b889511a3e249a674cce91a22355441288231aae20d43d6883699df33bc6908d67120624046b4891b0f9e24727bdcde313d53de67bc878b14be15745304f7994be06445304f779eee1e2c7bc878d14de06a45364f779eee1e74537858514d93de65378eb314d93dde5378eaf14d93dd65888cf916253dce7b987851676096c59c4f739676198c59c4f7196c233fc5b14f6f96e63ca45b84f6d96f2340c5bd4f69975e2ec47b48f6b8e5a1e2a7b4cbb11d222eba7a5cb9d1e961e6c18f8b9e9e972e743728b9e9e832e8c5d28f411d173a2c3ce4f419e823d2c3cd4ecf8f0e1aa47674f6784b2096c3a84f658262055a7b1c715195217427b0c3fd19c53d7e7118d9e982b1e14048808d0f8a0a141448d33182a30c46704f5d8f0e13cc7614f5b953616bc54e4f5995522aac2e285bf0f413d5e0ce808c98131e146078c0d181206347814f558f12309c61281629cf339e46db4f538a6e1e227a8cce1184a0d827a1c78b0ade3d0a7a7ccfd19c53d366558ce29e972e8c19a8ba49e9302ec0688e229e8f2eec5de4f4580de01e46cd4f4389fe387a7a0cba31b722e9279fc1830f153cf65f78ce09e7710e43c14f398f1234a421381570a6e143409a878a9de31e041d9843918de3bc2798cf310f3539fe0fc8e7e9e6f01440498bef02ad3cd6082814d1cc53cce3c48707085a14da798c31706ad3c4e789879c9e5f237421188de9e5b017410a4f2b92f612d44be4f0b807e3c2a794c2c1058a1e6c35587929e4f1ecc0484f258f2a17c440d85ee9e4709241298ce09e4309a477f4f1f87561e0278ecd2900aa1e0c3c0841f077a10e2789c6f11e253c6e3ce8e8b1e253c663828f129e2f07943d78d8c9e2b33ac6924ee78f0a00dc7734f138eca1e72788c233050937862db8de09d4704a47514f0f817e0572786ca9b0b762a72783c1fb1e0d3c2e3ca8d1b006e17cc2d687809e13) (q (ReplayFast.packedGroup 6 0x1e1412c90bd1e221e4c8518dd9219200dc3c083c321954326234878504b242f48518473062e43246db8eb1203a2f9c61a8d9b20ad432e68d803f006e432a864c47108e611a43c28259217a3c443c990a3219139467288780a17b378c85e4cc59d0233146f450cb9e3e16b43ca50bd88e211a43c282590f361b8c85e878b0aa2428c2398dd91dce14943c0900309fe432c3be90bb1cca1e4c85690c30f3a045c85450c38f120d8c77b838f0712430c85c50cb8f021e6c86490c70f25432608c8ec2a18f11c4234878504b211cc85681fb023a3fd4862d0a9071a1e7285ecde3217939963cd863f1cc9430e1918ebb1a7d43060fd8792a17f07ec7828284a17b1e6c1b790a3023242f2728c3c31ca142f6239847108d21e1412c8ec30f2607ec7828284a14319b485050bb8f0e0f047d250b9817e058285bc1190f0d428e85184970f0211a43c2847304b23b9a85ac28b071240ca859c1d71c5142c61458c25206542be1178ce0a15b0a2c3f38288a157073c7144f2788d21e1412c84731e4e351a854c575215133be5fa806519dd42a63b78d44a1071e4c31f87930b5a1a8c1e19082a14f38843c550a597de2fac83450a382321e1a850c66b19c5427e5ef800d0f3d42763c2825903f6305284dc78b1b3a413284ccc2f19c1425e56885df159d2f7655b8ab51ac22f7284acec70515424e376871ca1131e1401f90890221424667b8ce497bb2b1c5618ad915aa3f0c7bb8b07160a2f746bd8b551fc93e3e2b7857d1f1d423e68d84e5022142361b1836d21171e742ba878aa11303f40bc901ca10f07dc60a50858b0215c47c74f1183f63c42841c603200942061b28f4a9ffb00947fe87809a2b013c02b8ce09e2b0cec7d54f4b9d8e33be6cd828a9aeb08dc31d879a9edb0f743d04f898f0e12747c44d07953e2ab2684ca9f1561391e7238d089abf357c6834feb9c8e341a7f6ca0f1fd93dce7b98fea9f8f283c7f54f7b9ef627fa7b7c99913653f364cc89b89c6f25bc4c04d7392de261a6b5cd6b1ae5357e6af8e371ee73dcc7e68f6f1f8e3db47e2cfc51aea33bc7a54d4788d2351a6e9c6391ba533be6778f1499d333a468a4d6599d2359268ccce91a31356e6748d5a9abf33a46af4e3799d238da7b9cce91ee53f366748fcc9edf33a47b74fc799d23f1a7b6cce91ed93f166748fc49aeb33a46ba4f4b99d23d2a78acce91e2933be6748ceea0ff1634381507d8cde172283dc7310951355617e81de9a3b0dec1bc4d199a3234726adcd19121535966b28d5a9a2b34544834d5b9a2a2432677cd1519dd3da67b48bb69e832e447a04d5d971e3d027f8cb911fe134ae5c78ff09f933f245c34fe59fca2e1a7e7cfcf1a552f767e78b4c99e72b7c6794fe395be3f8a6b0cadd1fc5344e55c8aca9faf2ae45664d059a0a2a9a7f3cfe7154d3f767ee8fd69c8b39147eb4d639412287a6b6ca0914412f6e4e08bda9f9727047e54d239a4626aa6b8cd231351359e6b38d709a3b34746b64d159a2a23da7f9cbb91779356641a8d589a1f20d46874f719ee22e127e8cfd11fe534ae7e88b4e9af73f445a44f759eea2d1a7f9cf751695345668a88e29a33345468c4f69975a3da27a0cb971e813fc65ca8f409f932d6c7e44fe596b23f227e7cb091f9d33ce5788cf29fc72bbc6794d8995da36227e1caeb1b11361e5748d869eef2b9c6c34d8595ca3612682ca8d1a093f9e5458d049a1b2a246864fd5950e3432685ca851a153f4e5418d0a9a132a046844fc194fe3422683ca7d1a0d3f5e52e8fd69fb3296c7ec4fdb94b23f6a71fca571fb53fa652a8fe89ef3294c7f44d5f9abe3de2723ca4f1ef1357e6af8a509fbb28ec7ee4e4594723f727efca371fbd37de51a8fde9fc328cc7f04e3994623f827f6ca2f1fd93fbe5168fec9c6f38dc7f74feb94523fba6afcd5f1fd538de5158d5f9abe28327b9ca111abf357c4fe4fcd9abe28025edc9d717b53f2e4ec8bda9b0727546c14e3d93a6360a6c0c9d11b01390e4e78d809aff27346bf4d7d939635fa7b7cf6f1af93dee4e38d7c9abf357c7bd4f6f9392357e6af89b09f8f26d46afcd5f132d3db64cd8d5f9abe25fa7e2c9831abf357c4b64d759abe25c26bcc94f1af135de4a68d769e973d2c6ba4d73929235d26afcd5f1ae53d2e6af894a9ae324a46b84d6d924e35c26b7c9251add3c5678a8d6c9ad724846b64d5f9abe35aa78ac9231abf357c4824cef9abe242268ccd1919dd35966b28cee9abf23d46af88e099d333a478a4d8b977e362a6acc8231ab1343e4128d589e833d046878f4a9f933f247e24f719ee23db27e4cfc91f8d3dc67b88f6e9f933f247214f719ee238f27e4cb5f1f913dc65ae8f709f9f3f3c7e54fd19fa23f327bacf751ee53f3e7e78e369fa33f4471c4f759eea37da7e7cfcf16593f467e88b2a9eeb3dd45944fcf9f9e39127e8cfd11c8d3dd67ba8e3e9f9f2c3c7e74fd1961a3f427bacb0b1ee93f5e7eb8fc09fb33f647e94fdb9fb63f527f4cfe91fcd3de67bc8f769fd7289c7f54bdb97b63f0a6c1cd831fc536066c08fe49aff35fc7f84d7d9afa3fca7bdcf7b138a35ea6b9c9471ae535ae48f8d6a9a2b34546954d5f9abe358a68acd151a25357e6af8d609a2b34545ee4d5f9abe226c6ae88611ab535666ac8d5510713dae7488f6aa0f308d47d3cfa70f253cb60c8855d0f15) (ReplayFast.packedGroup 6 0x199c6e34ddba01e4166031805f19c13a567008e94989f1e1c0718c45189e40b41e890589e6f33dc72a4c4981de03a43cf8ce51897312c624906917a641627a8cc4719c93d8e0fd8f62a1031e5401d8e689c5b1e6c373869f1d0143563c3879b0d2e413c66790349f4334a402a8fa120353cc648180771201433e56885e5159d437655581e11551313673e8c4d1c3939a67348794a17b42f486e8317219e11c4234878504b211cc79880bf21aa38b402d90810f3a1dc48678f5109fa3cda7a8c47308e211a43c28259217a3b9c3c090dd062e3cc486a80bf1c5a3d443c983c300b642043ce8ddb219e436c73f8d291b4e432483c822b2152389468d803f0f2a16b486f8dbb1e5232ec63d8e59206143261458c2f21913cde238847308d21e1412c90bd21ba0c5c79890d5017e38b47a88793219e3cdc31f86a3215d3d4611990ad058e30bc7a84f37a17a437418b8f3108e211cc234878504b2435405f8e2d1a523b9c3c090a9051630bc6db8f509e6311c4867847308d21e1412c90dd217a0c5c7988f370622436a72cce591e353cc6239847108d21e1412c8787219e13e486e8e730d4e3c443c950dda19e1e6c3be90bd08e211a423990dd1e620c9c73281fb0f253cc6867879b0efa3cc4841909509fa045c6a24f3188e2433c2348473217a1e6c3be8f31019e1e1c35283111c9d422624884950f0201540ab50838ace3cc4234878504b211cc06790830f2a0b9484485570f15420e85e847308e211a43c282591dce1e04867879b210607ec86ec78504b23b9c3c0879b21ba0df486a4e4f8f0a09647738781050a437483c8fb31e6d41ee63c8c77209141ce63d8dba9e630df479850d18f0a00fc0f98c149e631e6c867847308d21e1412c8ee70f0242ec3be90951e6213f408b8d449e631e6c867847308d21e1412c8ee70f0242ec84a8f310f2618fc35190d09e6311a42388473217a433c3c282591dce1e0485d90d51e621e7405f877d1b4e42b4617815500b633841348ddf0de21e2475b85570f1543763c28285051234cc60a8c2f19c200fc11790830f293cc61b385570f154256234847308e21e1412c90bd21aa02fc8678ddb02aa1e7402d83651d5e3bdc84a8ce10512307c18490669bb73b2c7874f7f8f023dfc3ff9020a1c31bc47a950cfa17a11c4234878504b211cc6d390cf21c21e6c18b8f110f26376c15f80c721aa42c479890dd02aa057486d8e2520f2366c3c58d2900aa07fc0fb8d1b06ca400c3c087950f3a0f0c86f85ad1d9632ec261900b1b76331c63d8ce720e61abc83d84a70aa6393a66bcff91e17370c8164ddb88e211cc234878504b243843cd8787217a0c5c86780cf1e6e436c6ed805b1e1641e41458c2f19c20c3c8584f0ba17a11a43c28ddb1a5211c4239825921c21e6c78887931dce1e0418b90cf019e3cdc86d81f70f2a16b40ff8489079e11bc23390df20163cec79484bd1ff2130462e90b10d7e38947858cdf1d6a335c8428cf09bb742f486790e10f360c5c06781549e6f3cdc3c250e1823211c423984690f0a09648708f110f2642f418b8ddb219e1e1c35490af9e221e140678ee70f0242bc7b1c1ff03ee3d8a857d0db00a205527b1d0df0f2943861bf81190f0e13ec3c3847308d21e1412c8ddb21c21e4c1e786a91ec607fc0fb90050f2a16b477387809ec71e1c87087930d520f3c7d4902d08e211cc234878504b2305468d8ddb0f261aa41e790cf1dce00fc3c087950b5a12748208cd119ce1e4c3ca87810b5a1ddc35f8e811ec61d143708f250bb6338c7b08dbb18de3cea868c59921a14386870847108e611a43c28259215e42f4028901917da2fbc604878b213a42b43c38ddb219e033c77381570f020c8c1e090c51e520abc6ea902d0f3a0d8c67280fd1c0241aa862c1fb0626047486250e188e211cc234878504b242bc60485570f15433e86790e108e211cc234878504b21e6c7888793217a0c5c15f90d521623cc486d8e251b3607dc68d8c350f2a351c79387810786438e2d690d2a1c311c423490bd219e1e6c23990e103ee07fc3c384fb08e211cc234878504b21e6c78887930f2a3b9c3c085ad0f0e0f3c18b8db7205240ac85890e31c4a346c8658c5f0862355a712c4690f0a09642398eb1203a014402d8e2498bf317c238847308d21e1412c8f110f261e5477387810b5a0f3c2378467203e434c6408e631ff21afc7858ffb1d6a1cfc842811d1a89438e2ab874b0e921e2c7fd8d1b1de943863c28259062e436c028901917de056a86fc793078616b480250dd8f0a096418b90d506de366c1458f51203205dc0ad50db850a0a246178d9aa19f11cc234878504b2433c7738780a1af1a5486b50d98256057a867c2dd219d435e34e8ce6a15f42b40fd8c2f050a34cc85750d58f0a014480c8bef02b5434e69480551e3d431e095815ca19f0464867878709f611c4234878504b211cc7618793215a30bc85f90c70f153d862078f60a19f046486750d18e8e3a02867c59708e611c4234878504b23b0c3c990ad185e42fc2ab878a9ea3016c7a850b1845642c2866c7930f361a548278ccd201142e62fe87a0a17b0b7485e50a988d21e1412c847304661e4c1e190cb1d62407461a8be71b3542f66f190bca1870ab415a8ce4a193016c7d58c2519c136d63c386a71b69428e5c58e55171142f6238847308d2)))) (q (q (ReplayFast.packedGroup 6 0x38cc69550378d421ba481b4f4f88363d3a8fdcbef203147e601b8781092e432a8fbc25323863b0437591f11de5479e20791e6a3eb34a42038dd9215e477e8ef8e86a3e708ac1338286a3e31e2c27f8da2a3df10843c451ed8f3608ac1988e7aa3d704b47638e18a3d3370c81351e79de63ab28f2c79b0dc6475a8f1cd1b23c3095c73151df84a63b028eec7211de5476e69480cf0a3e05527a7c4251e9e41628ecc56f0f15475e3cd86a90c7e3a028eac56f0aea1e248e9c3330f39386e70d81552376197c3a651d19a52033c28f815ea39f10143c24bf78f1204ac0af8bf71a7d447e3c2864f04b6447a8e6c795083e107477987a10c9e0f642ee8f249b9f2ff46e751cb9e520d4474051c99ce21e1a6bcc4f3057e1e1a5edc78d0aaa418a7e2c79d0dde19b472cc7231bbd2f76131828aa367032c8cc4c9f993e46cc5ee4fd1a3663f428a3d1471cb23f126b8cd7117b53f2e6b88fca99d339646744d659cb235926b9d1471ae5346668c8d789ab739646ad4fcfa3663f3a7e4cc9f1f9138de8a38e369fcb327c7f24f71993e3dc26bdd1b31af53dd68d98f749ee7451c72c8f729abf39648a38d5ea38f451c4b951c5a28e25d262ccc59131d3e6612b8f992387096c12c874ca3833bdc3ce4c6d98da32cc67151bf846e3e9a8ded00302523b2c3c486f11de63d4a8ddc6e5063e1e6a8dcc4a501921e027a8ceaf0f3a15f42ba87891b7a1e2a628cc511ea145c63c985ad22e146de3c28f8520a546d66dc86f11b3d359e3ce86f120a9373e6298dce9a471e0c2028d229a2f1e2c82d880f20b9348e1e0901aa1032b442f18ace97c341446a48be10f3d42ae15b90aa980716a47454bd797ae300c3cf4bf997f23392873d0e72101400e09a90030f1535c662c8d71132a264c691897b0fae25f268cce591a32247448d8d171acd35665708d5915c546ce5929079164d327e5c18dcb1701316662c914792d2033c4b54e598f06217c42e8e5907a21e1a691c98d1a45359e6ad8d669aaf355c8a387929943328464f8f1ea25f346c89751b18f0e0f042489028a0e734a483990d2a29b317c8a6878aa2933ea481691491d1946be1e38f1ea35b15d42d351ab8de23eea8d4c7e9206135a631c8643232139a673487949daf124476b8d68a34f2a6c0e88a9ca34b034c714519f9b86467a8d1c787206a40b487680cf23453ed67da878aa3471e0401c9192a34314cc8cfd1111a7d466e0a2919aa33b20343a94e69807239a28cdc31b0292050c7b58df902be1e2c39191649ebf3d7c3ce519980aa05528cbc03f07823e0c8c9c3cf0f260f048c9519597d639f28c9c78100aa0f441e08781038e403286cc0b921b131ae80f8c6b1e3d46460f982570509463e83c9188a31b09646e9518b97aa1e7a8c4c2571fed461e37c8ce6a30b18f431b9057057a1e4a639cddd20b631cc82651838f26180486f51819de63cea8bfccf71c4545f680184ff02bd45ee746881d1bd145e62469106a2ef09843ca51758172057a7beceaf1ef945ce6e18509209145c61e39004a28b0aec8a2516f819a45b605c8e22a2d31e7418d8e2322d145ae09880bd02bd44d63c39135206945a66cf9167868a0c4a8b2c79d066604ac7af51639b3e0c1473d4c69a04631a48124c9d993a329c7c25161893a16e481b515f89fe365a8aec3371cf5431e05c90c6a2b70ac48acc32f1cf543a63c5813921d1455e6dc8e7a9e6f3cdc693515595561f9455451539536076454e51519f8e3faa8a7c1a5205d45364d78d9d1359452e0888dfd01d23392899c15520ae033c8995149999e339a6accad10fd62b3a687cd0f074a35628a3ca9b0b662a726a6c7950f0216ec6a65145856633928a1c0bf02a9332676d8cc91bbd45067ca8786a27f0cec73e513d8d261a6c673513b92fa34c44bd51399a36444c8975137823a1e3289ac803205540068008ce6a2673ca481451319a1e0e9c6ac512b9d8244aa897c45b1cc544b673187cf013144ae74387bb203144a63c3902b20521a6c6e15127a056202c81351259d8240f2891c03300e23a1a890d1130caa195c88fceab0f294476125825d19c1446e394871f21e9446624c848719cd445e24385249c2b111c70a51158e9a20543ab51138cc619843c282570f2944466988d031d29385670a8441221f33ec671510d8dea3a32885c55b0e461d52884ce151ced441e36086cb19cd3df67be879ca20b0f1c3c9507f8b1641fc6a95103880210546715101984a39f287fc71f19cd43f65a18b4504ca09a467050fb825e04a482e50f9825e04a470f50f7807e19543ca50f58f3a069c3c550f3823a1e32878c2f105d23392877c11d0f1943b63c390350ff240b2875c78b026243a60748f3ea1cf0b7c3ca50e5823a1e326abca9b03922a7262fc9af01e626b2793c7290d7e1d52860c6a9218143368278ccd0f26433440d90409a8f1e1476090189bb3376420387849bab07fc86f50c58aea3b2c3c581b31a7d42767118d271cdd33c60e28e28a10b137c26e8ce69c9f0f041e7878121021e4a84ac1c320253c5e78b8792a1031e540fa9080a1071e7475790669ccb3abc3ce4bf397e601843cf4f1b837e3642857c407081a375c3c24e5990ba3ff442f4c7b9716349c5c44e2595a22b3c86785d90f4142a64be80dd12f543263c08d1b007e3c7c2dd87949cff0c840e58e289b8f) (q (ReplayFast.packedGroup 6 0x3dac3bb8567238607dc7ab8f511d963cfc7cd8d1b1829434e2b387770eaa1c7c3c291c30c7e424c8698780a12712342519093242d4286734878b232218fc23884690f0a11cc3bb86cd21421e5412b922f091a1e04869c18d1dd148be366879503ee1e1412b86d10f1606349178d1b182948be3c58795245e1e043c2818d078600fc3c28e6321a63a5a917c78500aa00e466c4e698eee159c2ba811d1bc63512850c6c1220e424e86b9092a32311c423984690f26464432182330fce08a411790a10f3a39a4917878709e6442c91287850f163b0427987770ace1b9437086e32436429c7918ce11a8e407467e8d2900aa346c8de878121120f047788f9b0f1236f483752258f0e13cc3c287770ace1c8c2ba8f671ead48be2348785033a11a48c886430f2608cc114822f21421e74734922f0dc61b7c3728567244a1e2c2ba8cc31bba47748018e0899871e743bb86ed209e330c72f52258dc61b84372879d08d21e1423987770ace48947818cfd237a382605f815ca45f378c8854d1180de3442885c7770ace1d546f4910b1ed61d6c37887890f0a1e2c7608d451b7a06240948e76a19348543c44ff58eb637a2734d0a10f3a1e4c8c8822908d21e1423986cd0f2a095c6f185670eee1e143668795023a35142ba878b007e3bd2850c79308e246443f384690f0a11cc85086cb0d8a1b4436086cd0f2a095c7068edd1cd21e046f181190f0a01443c383c1092240ac7fa803f1a62370c1c88393214a405a850c79308e2464411487e708d21e1423987770ace4284864922f23863c8c37286e31bc6014405f92290f1238240cb8154a45f11a4238847323221e4c3f387850216067460a50d580d6405a7abc785021635140cb8c149b5736247f28b051b0f3ddc6c38d5915a543263c287770ace1e2c8649225a3863c8c37286e300a2063491250c98f261e2c6048edca1431f9c11986430f0a1ddc2b387872142470c3a68755198a3a0434f8edd219230243c550c98eee159c8e1878709e61ca46ee90c91b56139c0ce9138a1431e1c11487e70466190c3c287770ace1b9436f86e321421e2c7ab82571ece3c8c3ca90d5092248bc3c050d580a21ca43c384f30eee159c86a8c731f7d48be02880d51f7d3d5e3c290c91ead48b63c2819d1dcd3d5e3c2810b1ead432677b90aca1431e1490d8f231db9486e3c2818d00a2486a8c8c79308e211a43c2847323221e5485090c923761b7c37181fb050e3bdc9168fbf833a05527c1c26304ce338477b86e3237648a491387890f1638240cb8e2ea45b11c4234878508e61ddc2b38de30d9a033c91684e707ca3e0a916c6cd03f60a147b38f6b04a60a1c1338263245a37747df878b031a3be2916c0bf0f0e1a5c7394c7399ce377463980cb0f01486e90d8784a4571ca46735227831a489a914c12d02b1486e099806d24363a1a913cef71d8e4896099815aa44707ec1434c7387ca12342734cc98f1215bc779904aa043109c2159020a1931b343c287770ace470c0fd828499b3405c3e68e62a1431e4c0fd90a108e611c414350a1a3221e543c990a108e211a42398de319b13c1e377862d1bd133663bb85670d9a1e148e1879d22161e2c3aa874d196219648de8f6b0f2633647a88dd11a8933663c2878b031a3bec73b4f9b8fb6139a90dc10f02ad42863ce86cd08e211a43c284730eee159c8dd86e10dbe1b8c6f190a721423d442ca857d0aea3b2c3c4878b242a486c7b387511db2193c2738ee71e1e1e043c391b107821c147cd8cd91dc63c1c336921f1dea3d8402d90c92025486e23487850ace1ddc85384731ed639dc3bb8785214e1b8c8dd8d2d1f5a021490d50a18ace1ddc3c2879d214e1b8436690a10e3e1c84391878b237a34b4664805507ca1e02664c6e30dbe46ec696815d00aa1e0425284e7017e3e6c1e08786a143159c3bb87850f3a429c37186df0dc246ec3668f670ea2193c8508ddf19921c1437786f119c61e247398eb718e61e2a850c7852142487c02d901902b6400c8de8e1f08921e2a910c15d0f9205628c8c79308e211a43c284732321487e134921ea1c343843c4521f84ca428467a8ce09deb1e140c68ef4a3bb1e2c391904c9e671b843ce87891e661bc479d91dd1bbd48763908ce29dd33ba43c2521b8f0a429c6a28e071ea215d4765921b0f15429e0cb818d214d486e8808f031d8248666178e76a203309c8805217a20e339c38f8754a42b0634844878723723ada909c469080a406a8dfc79b237e415a65ccbeb19c1331e6638cb919cd31de4ce899f132642a471b4cbf997e31dc6734fc9a09232b4825510b8eda442a7e8d057183e40c260dcc7f1b7d48263ce8333025a04ac9048ce1183638627e7c1f5057a0c4a6b0cd6115b23f0c5838ad51eee2c147e78ad31b0a2c0c7e88fc916ae38d47ba4cf9863a08c412781d519f148465a991c79ee22e326bbcd77238d45661569158a34b0ad418d91a4a41f3fe463f9134a34b075c8d2520d9a52101c0af520b856a0c6c818520982561e741999165185e3862903c9af09ae26b27f2cb071f9e35ec7f25205863a3382901c0c32331355e0958d3ea2a7454c6ab87809fcb2d547f24edb87060c7c3a950d38b66434a89fd059227d3e466648f911db548062988eaca3ff1e0c75688071e753fc65aa8ff116a63dc275ac4af09623ad46e151fd9726) (ReplayFast.packedGroup 6 0x435c7149090a4071e747ae8ee70dc61b9475787850eee159c0ce80cf24063d9c7b591a3050e380c791805102a9468e37186e51dee0552901c785033a042c60a4db19ece09c4781cf6b1b313026820881b20113b3e3c28257033a421a773c785033a3b9a8cacbef23293b9e3bb85670f0a470c773878102323b3a843c785007e421a7aec1191eb93bb6916878099631e1401f90869f071e747b3825323863c8c7b58f830682366276bc7810786438a869ce69232211a423984710eee159c8698ed719623bb43c2879504ae1e7470687851dee1e5412b803f033a398a658c79d1d5e3d7467e87770c7e1e142b38cb10e5632d43c5818d18121d3437286e31e0636c490187809e071e143c5818d0f3a095c01f8e631dee3832604c785031a3dac3ce87770d8a1b4436687390f2a46240fb82571c06383c6048f0305de0b9c8d18c1318223ef46628e81220e3ca467b8e2a9daf46448698f5d0ace1ddc6f181231a8936c63ca83e51e49434e67e8e690f3a464431f847108d21e1423987770ace434c6d88ed718f232c4395872717d21e2c3a681330262063409486e50f12378c6a281a7228a1e0406a919898f31e146d890030eee159c776879518f21d446598e1f031a3ba43c084910f0e378c0918d4498f31ddc2b38be89b631ddc2b38db117d2159c3bb87551b5e1b9463c878709e642240cb8d4498f346e49104db199621cac3c58be90e9a1b94371818d21121e1c8dc922097d3138c08e8d44a1a733f4734879d232218fc23884690f0a11cc3bb856721a61b8c24f848b0f023b5c5f48cb10e561c9c3a6878b1b621b346628795231208ac118825700723454760901697d31b8c7578cfd0c7e1e143bb85670eaa1d4c77686c1220e444c3ca90d7198a468c8c480390e3a0d3402790170dea465276bc49f0f02122c3718cfd0f0a1ddc2b38ed70eaa1d4c776910722261e5466291a300722fa45f790169daf122c3718cfd0eee159c658872b0e4e1d343c58db121ae1b34662871d0f2a1bd48d1813b0f11434e67e8e690f3a464431f847108d21e1423987770ace434c76b87890ade1e2c0c68c79026643ec658874d0d9a45e287dccfd0f0a1ddc2b387551dda45e63ca8ee923461e04662917898f31e2c3c287770ace31e487d90a098f31e2c0c68eaf0eee159c7b58cb11cee1d3463c90a09daf1e7475787850eee159c76b8f390f16063490a90fb1ed632c473b874d18f301b43668795231207dc63c8da8a1f71e143a98eed22261e5460491891c1a31e66098ec69e73159c3bb8ed719fa1e1439587550ea63bb436084e1222632cc3ca918903ee34cc79c818d242a304c7814f398c7e3ce482e835318f2435c7404ed7a00604a43c5872b0eaa1d4c2708cb320b9434e2c787771cd21e748c8847108d211cc2b386e50dbe434c3c5856f1e721e243958eed0f2a3b5c8dc878504ae43ec0aa8ef71c1943ee0ce8784a347366c8c44ed7825a1e1412b8cfd0c7e1e1c76786a91dae1e048d187c90072405c22590fb1bba07dc66782851b36413a79cc785019e4882869c47308d21e140c6858f1cd21ddc8c8856721a61c9c77687951dd21e0408c8ecea1a71e140c686e50f3a3abc67e87770c7e4284099813102521e248a2878101aa46628a2c6df0dca12342528ecf19ce1bd48a28e2e9dd31e1412b8ee8a28b1e7402d80551dee33843c0848d21ae413c1988d9b1bde45141b050a1831a42243c391b9244139a68c884690f0a11cc734878b21421b9437086df0dc6434c79c8cfd1a721c8483d857d1d96432283dc18d20f61e1c68f9088a0f7063431f877723723adc3c486f120f6435c6738d35244205545f4900300b6366c7628ce119963c4c19882bf06c134e63c286e3031a1b943bb85670d821c7c7b387510c9e1e547748781092212943c38eb70f1215f409181271a893ce62348785031a18fc8de9089242a1e1c3c491b902b615f43788ef31e72015469c8f3aa1a739a43c584690f0a4284371818d0dc21b948c887770ace3d7486986c10e3e1d4465791bd1e1d32be2b3877708d21e1438f86c11ece3d74371818d0dca11cc32787951dd21e041e18caf1d9602fc9104caf8c9e1e5465784690f0a0634239911f0dc611a423985670eee1e14238871f0d823d9c0c686e51a52016c05f8f571d6e400c79992271c193d5e05f9220a1a71ddc2b390d30e423d5c3ca8eed8d9a193c3a84f57a1a64644734878b08d24284238847308ce11bc7ab87770f0a18fc37286df0dc63d743908257031a3ba43c083d71a36398c787805b04ae3b2c80181290f121bc478e8ec51dda339c25c87a10cd2377c9138e0c9ddb12ec66587a10cd23bb27abc46908e611c43c28257181206347748cfd0c7e1ddc7ab8ecb200604a4870878920421bc47628c8121ae34d46cd91889eaf11a423984710f0a095c3718cfd0dca056c02d8ce103ee34ca869d1911eba39a43c584690f0a4284371818d0dc21b948de8f0ea1c701543c083e521c542866f185670eee42843aa871f0e9a11c42348785238639a43c591910c7e11cc86987951eae424c3c0818d1dcd3d5e32c871f19623dac3bb856708d21e148e1863f1eba3d5c38e90d70f1611a43c284730eee159c0c691bd1db2139c7cd8c7d190632149168f3f20423d446de904a9eaf1d6c0918d44a1a71ddc2b387550f16434c3c58785031a))) (q (ReplayFast.packedGroup 6 0xc9c6f48db920f615842a885190f0a1e2c66586f10f1239f408e905f1bb6422c03a8e7699971e2c3ce8367219343ac7af507b823a364269cd11304ae09646f38794a2ff3ca46df917f0625312e625848f02bd36a60dd8de31ea23512732c1bb1bc6364483088191cc948566e481bd20c53ce608e8e130f053d363c186391e99473e68d803f239e408a850d1d51ea545e66048792a1f7104c601508987ce408a66fc56908d2169a66dce231ebe309481f4fad9f5a3e1a663c2330f260f3c3c14f6d87b63db284ccc25213132166388ce2a1bf1dec6c851e39e9e39f278fcde3022e3642729d06f18ae39da658cf3f186a41ba630cabd22aa2aea8ccd1990f15365e8889126a27344e408e878ca273372489c87951b2e318465884710f0532c6658878498c3365c0ce8784a25711c43c1511d8f0a3bd488e825d00a244aa6cbc11d0f1a11a43c14f938f161cac7c95139a272365c0ca878c9b2f44e43c18469033a1e128e9c7290e46474c6cb4c659b6e1e0a89bcec119c21e2c03791998e4615d470f5139a376148429186e30dd644e46f191989e2b1e6c1158f14a33346643cd913718ca415c6db878298cb3724115878308d21e14065922d006e05847918bef1d0d44e689b87812376148429186e30dd646646e48de3227231943c985ad18c2394c78f91e30f0931963c091bb0a42148c37191390f26318472987850a461e048dd85210dc6372428d85150dd6466489c87930b5a1e6c6308f1f1ca63dfc8658e871cc6094c63286bf0e7217a43c18db720ae3f4483c8f451d82437c805905d190a331a632cdc90f0244e43c9879b18c2394c8658e6304923a1c7bf8c6519b6415c6cd878317de058405f8e730f0e44d46408ff899b73ca415f9028a2731e6c11990571e520b1c3c38be9205131966e487810f3616b46308e5321963c7c6328e871cc644e466d8cdf04b2094c3a88593209a1e0c7608db71fa131861e1878298cb1e042d68dc90f363dfc8658f1f1d0e398c6328c612272094c76f85fd0f06119c6db90571fa241e47a28ec11e761e2c62d87290f4215c470f4cb38fba0c4a8cccdc90f3646643c18cb300aa1e142349136996708cc3c98783045641e43c083c30b5a3dfc7298f3b1e3e1e146378d1b00a23c8c6cd8cfd19c632ac805860103fe30528ccc79b20ae1e0c6f18db69e833c8c77a4dc99b921e0a845c36506de422a66accd51bbd31266008c489ee33dc47a04c5998b2269a8e2cc591349346668c91c49897129406a87809b9311cc6e4878c989f036c6274c419882312a8d0cdb9234133be1e08782a41f483c3c351858c724612862c57d21892fc65f88ceea16342c43cd4c938b52324a8c8d1910f393b867708784a417482c3cd4f079e0e1e6a81bc499206d3b6e7968edaa427484c3c1507380aa41ca8a2c3cf0f052fa61e08782a2b7456c3cd4fb98d8a3ee265fc499197d469616c91a4a3971b948e5519da33a1d5a847c0cf211d44c68988780a35f413c29890269c571e042028e2aa2070dac1c24c93992632443c083e1220646ba715c3c11c55449e893878698f30ce46724e2b8f020f8478f4d07957e2b046838abca20f09d481d4fbd8aea480a651d007194640128afd15f0f11304637191bb1f5546460d891909c071e343b68e9ea34740fc3f0903aa1230dc46724f83858e08cc82b4e619cc21e3265fc6c90b5640da730c4f91b21411e1f090229eb7454c7ad87949dc311a420390229a8f351c3c25229a3760df47b58754a3731e342b79062a4131e6c3548e809e0736e47b5875b2405486e3c684711b213d36238901aa4071e747578d98a35746ac3cd4ee784661e4a7aecde302463642825c9f9200627ea895c785031a44aa633cfc918ce412a8c8c3331b3d336666c87849cd336e41a68de8a1a711c4869847308d21b347678794a1ab1b9437192209c1f0b9c1688e0e9963095c6584ed780aa3b5a869cde321a5341e55d91551a0d351e0c68d46982f1e143cf8c1721a9434e86985670eee04746a250d3a1a639a43ce919108e211a43c284730b1e3d7477386e50dc21b8c901870d1e9a435c90d878b0ade1e2409680cf2441435e8f98f23050a0a241318d9a9e9b1e74757863f08d21e1423987770ace07fc0fb81fb0f2a37547a6878101aa435c781833306621e24791856f24361e2a86bc47108d21e1423990d70f1215bc3c5818d02a9435e0fb87950c7e07ec0ff879d0f0a488409690d7079e40142d7920906aa2f748098f4aa4131e741998eaf06c209d4118920921060bfc71450d78f3a0ccc3c382bf06c209d41839082a40711c4734879d08d211cc8c890d30b1e3d747738eaf0eee1e142b3920303ee07ec86b8f0308e611a491691b90f013c0e7b382731e0546e623487850c7e1b840ff87951e9a1b8c37284a5033a05527a6cd2900aa1e041e187fd1e99435e0fb879503f607fc370858f0c7e11a43c284730eee36e482790d7237234a43e480551db21e041e18f4d8b5a3cec6dd900b18de3d328dcc6a90f0e46e437186e508d21e140ce8154a1af1aa43c391b90d2a3ca46dc81f70f2a07fc3ce86e30dc21b9475787770ace444c7b382731ed640fc62382e705fe435c3fe878100aa48a43c4856f0f160634770815719ca400c71490470b5e398465f5229a4523e0a823c7891de6411a86bcf290f2a3c947fd8cdb0b5e) (q (ReplayFast.packedGroup 6 0x1d443a691bb0a261b8c01b879b18c237242138e631d0e092412991370f3a41ec3c58db11b720ccc850507b8f3a01b483d4db39d8e3d5a630c5630ef2378c6c84db19b623eaa89bc721221e44da8efd1df1cc53d0e3c585511e85327e3c680a5205d48be0408c31245e3502724c56d1c913f9685f8ab7156a2b2456c8fc319e63f9464f8b0518c236ca707c1f71c1d3c361998d3ea413482431a879a9f473e8c3c34fad9f5a056a854ceb320bd47163198ef2a40f2abc7c6cabf1b5742fc6d5500199a2400272cc7890f3a39642c18f8d1b8d35c668c91a720963d6c85f8989134226ec7218a05142e38e46b28d6f1aee26144ce89b71afa280c5098fef1fb63f4c551878b149a3cc47bc8ce91f8235ac5508e37156a3dbc5618f7b15b63f1c6798feb1a122afc6d5cad71b55454e3c581331dbb1e2c0368e769dff3bfc7918edc9dff099c77f511d9a360f9488e879499d733ac3c44fcb98b23f2c8a9878b1ae2481c4e1515398b2317c7e54c599a3231644c491530f1247148548992a2a7346462c8989238a3cac4ca4f5b9eb61e4c8a98f0d0f293f2e4de8fca9d3b1e342ab8e9ca34b0b7c052878d234a429e3bc84f91b2546960fb879b031e00fc3c182571bc604643c391a50f02429c91282ad056a36dc067914aa44b489418950a78f060f046e49079045608c4691901b1d8234a48085225851e0e4473d51a59bc607dc3c191a5019e3d246db8312a34b063c01f81f7022237f407490c306264694711510b814a1e342b384f31b25346668c91a7928a37244a14f0d9e1a469c3c0522f97da338290bcc010ea6444c87351819a52055a64bd1fd1ed132466488c97230136f60cd80a504b23762641c199014a095c6ec4f9b9f361e1a842c78b0ab210343c08413080e0ffc69480371bb242147434f9b9ff247a28aacab7158e2b2455d9155156546063c18ea92301421e12b90869e67176c81c4e5b88923aa26f2cea91bca338a908cd7b1eea2d54908507b80ea3b1c6708f5786623662842c06f1b46443c79150f58e561c8487a4ed39a523b4a716c4710c6e34ea7c3c05b1f0d352e1e192129df73b1c81d4f0f82523c3a844c7850cbe422285fcb0103fe2bfa787c18b1e1d3ec63c691d520c13d46763903e9da7101c0aa4e17826245d272cc79d0b063962669c74d19a61d4a913c4970806489a600c753103e1d526d9caaf1eee2b1456a4e9f8f1a1db474f514fa29e1e32849d0931ebb04743c64ed18f361dd4747c6391d0132e63c58e152079424e18b879b0eee424a6f2cde5180543863c48e1d0fc2395a810d079051e07ec3c9863f0f053ce60d5906099bb1e2c2b784ff1e86337483250938ac6424c6f18f38a1270c5c8498327204237a46dc90e106fa158c3ef8149064a054c3c28da91cfa04746f18d4504b2398c80c80fd184e3cfc2ba8d98a043158c78d509386fa158c18b87df02920c940a987832126408478d879b19721e0a849c3170f36424c19390e10ac605248108e7d1d1e1e1c78d8ed11eb940862b18da8a127158c18b879b21261e0c31f90790c721e4c6d481fb21c2158c18b8149064e387473e8db91d1a3ca478d87df02a20c8c142838120420c4c68d8db31b9e3baa849c5631b521e0c1be8563062e1e6c3ef8149064a054c78d8cb98c7e1e4c31c81fb0c6641e4316918d1ba632e46e6911308d2101c5f591b71ced3b468c68ed0a2f70e4418950e186fa0c5c3cd87df02920544191832721c21e4c8bd8db90de21e74849856f1d5e480c296878b1e7e39dc8da8f5f1b9e300407b8bf505ee385c31f87829c2f1e6c74092091c2e1e1c092879f00461e043c183c9081a3cea849c317064e43843c985630f06475c3c381231bc635128bdd17b0f3532e63c282592032309c14550e1a1c232e43c284690f0532e68708cb906fa158c3ef814902a6424c7698de30f0e048c6a24ed39da6163c2b78f510f1639dc3c18fb108e23ac404390bea127424c870837d0ac61f7c0a4832506463bec2c7857d0ade3d443c58e771d82352c6d24efba1c23bec769c4690f0544363cd869722193bee8708cb9064e0c5c0a983250fbe158c84987830f3611c40fd8259231a406477d8d331da63314716878b09fe42148325093a1c232e42b183170f361f7c0a4832502a60c8c19390931eae1e143c1847103f609648c690191df634cc7848ed31d023c4c27f856f20ca387c3ce8cdd20f60b748bf507b82321e1a7abc4690f05424e1be85630fbe05248498de31eae3512849c37d0ac60c5c193879b1b52048c1858787236a1a947464f578ade3d4479f50e186fa158c3ef814921c236a479f856f1ead43866f185630b4e438465c87df1efa15f41be856f029239dc3c590930f061e74191837d20f6480c6238da4a0f7158c19282671d8e3b0403d8785080e414c889907aa127438465c837d0ac60c5c3cd87df02920c941938de30b4e3df42be856f212639dc3ce878b236a367c81f8de9184a3b1c83c8ec10f0601ec3c284071cb6414c3ca91131e65424e3cd8f7d236a3eec3c15021a226096477050e18ac6378c6c84cb98ac63c6a613cc31184e32e278dcdc91bc63c6a913c5070a493cce0f98284a0f70c5c3cd8de31ba641ea7abcde30b4d447e6f1811720bd32be6f1905e9e271e6c378876f1bd1376e0d98eaf0f12161c3ce507b8fbe052419283230f36) (ReplayFast.packedGroup 6 0x1db43bd8e4d21ea47d473c82b5061e36dc86b850f09323e5c0378bef17d63674832905d1d663dac6334e799bb2094c88983ff082643d43c68e4d243a1dec3b691f502321e1c6948407081a1e0401b911b1bc6469473c8ce319f63c8c68890510e9e1ca40658eeb1d123a0c3c98ea9197e3024282848709ba40ac8a090651a623acc8ea90a4a0a31e1c3c086bf0e6a032c7758e891d061e4c7548c090a0a137482e4e799bb235dc87a878d1c9a48743bd876d23ea34a4203840d0f0200dc88d87dd0232378c8d2872b226e112c7a186bf0f120ccc0658e79060e414403290d69cf31e1c18981fb04e61e4c84183cf1cf141463c4833302321e1c6948407081a1e0401b911b1bc60c1c86b8e891d06462c3c98eb31cf3368c287920f20512f7e039806b17be33846cd8e7920a148be13b903318323b1c9178bd521492fc60348bf098131e4c65f8c08a12f3d7c1978ce49c773f0466151c799c63aa48e350e98e523fe2633d1d50ade367c6e7906898133fe46048ce6a34b42bc87a878d234a35dc90e8c671c9a0ffc209876d0eee10342038d2921d2446a73ccc19206532d6183838d051d43a63c5807500da366c038878d1b92399405080a31af21b3408c87dd02121e1c8748e910e9e193c6718cfb1d8232d418981fb04f21e4c7548e78a1d31e2c03a806d1b3641ec18e9056a34b1e3490e878b1c9a1db43bd91f498cf378c3c58d771c9a2ed41ff841321ea1e346c5876d1e8e1ddc5d58f6923fa1dec5a88a7b080e247420687811a5200dc6338119024204543ee911b0f0e264c8fa8dc9234a39948308ae121d20ab415a8db71b4a3e5a874cdc9006e270c3c590e906e205e47758f49017603441898e3b19c943a64798a4d0f16317c62c8e3d1b6235b47988d5b1ade469c68c89a11376390c8508a1d1fba3f9c03380711c6a41ec874878914463cbc795857b0af237dc67489851fb235ac4ce8fd51c6e26dc64f8f6f1afa3dec7048a19142a38e47f78e3f1ef23f4c7e08e6119862adc7eb8fe515a22b3c86790970bb23e7c7798ead1d521e4c0fd81cd06263c5c5eb8e5ca3eb34a4203840d0f0200dc88d806d23ea435c1988267060e419c652c7e3207532d617b82f9070e1e7c8198c191a9139e63c684f320c20f3c8418ead066647ba6bcc2bf1af239e26d9d11b00ea01b46cd806700e21b343c08e6321ae46248898f2303fe07ec0fe81f104e61d3c67d83310f263dac6718db3207632d40da90390f3e16bc7a48d489c770cbc6a0c27920cd487672690f50f1a101c2068d2918023dac90e87231bc636a478d8d911a8a11c48ea856f1b3e3664183826d21ae462e17c82f70f0200dc0908f4922362fb403590a5231635025e9d06917a6350290ec78b243a43d46008f6b0f1a10343c084071a5200dc88d806d1b523c6c6d98dd8a1d30ccc83890e906323d7a90ed0f5180239341ff84130eba1c8475c8ce319f647d2726c78d21ea104c1ff879d0eda393490e879a9c9b1e343ce876d21ea39348dd851d0dc6378c6a28db70aea41c4633878aa237446c7434c7d884e3d4a633c40d0f0200dc2038d29045608c48fa8ec122371f448084e4d8f1a1e743b690f508260ffc60087230e421e2c6718cfb1e3647d2842c4071a5242bc8858e62a43b1b8c783921d18013df67e68d7d1c12284c7f78fdb1fa639847f28cc31f823de47f48a4b1f8e317c7b78f7aa1eb158c08e878ca26f1cac327874e9813170460451c78f263ab46558c089aef06746bb4f719a122b147ad8ad51b0e2b4c8fb8d851af63bc45aa8f7516a63dc471991c69aef35dc0528dd91aee44dc87a879d0a32069c3c581ab0f1213fc7be80a5081a1e04203841307fe34a401b90851d0e39348328da32236338c6338ef319f631f471d8f23194a333c6548bed19ce36d40678499198232ec7448d410f0e3ff48204db58f02032c08b8de31d1236d43c950f58d8635dc052876b21ea1e2c3918f011bb143d66bb86c3014a146489b81a51bb21e243b58f7d08260ffc7cc8f010a2643d46718ef31a0d35de89b878d1d6614643bc84fd1a89341e37d8f529eb73d6c68351a7a34e35da85fd0bf1ac1451e8d391469ad7469c6b54d059eb63412684cf5b1a11412e8d3904b1ee5357e82591a71abd3f9e7ad8fe69ef7412c7bd4fcb9f96412c6b14d6da0963f2c6b64e09a096280a661cf5b15413bc685f8b0298b331644de4d199a32262a912cc59137d42868258a049b63412c5034e619eb62a8a64fcf5b154947de85f8b04a05f42fc5834d8f9a32262289bd1370ef2363c8175137a15e34a4203913704b2398c8fb80a50f1a404464f840d0f0239846d885511e3547de052878d0abe13d46c94db18f0e03043c5817906fe0442730cd29080e096473180a50f1a37242b18e60a26f327c2038d29226e444c73180a50f1a158c78d4f8d95b63e3289bcf6b0d861d4428b8756a35346a47d54db38f3a094c6d98f2298c30cbc15890329d131e045f68e889993370c6644c9f993e1de48578c6104b2327c2038d291cc6158c78d4c61993e1b0c63080a5226e444c6ec51378ac61de42068781080e104c1ff8d290ea21d348dd85130dc600dc3cd8e631d0e0924129913720f61e746d8878b1b720ccc19891d50f1247dc7a94c61993e158c36187791e3631848898dd898c3158c3bc840d0f02101c20983ff1a52))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c0aa501f893a1e0280bd0190f72405a7dbc7810bce17a42ff8fb7203d42ae06890aa9e871a9c1e39028a45736949158ce4a2c31a7c3649160a4570dc479f4c31806e3a1c0b98eeaa0ff41fc2c44c2b985630c480c5041833a05526cac78d1b923654873c81320bd3fc66b791a6a3bb400c76591dc9d47155c751878aa0870ea48214cdd9d961e725eec24917b9417601b905ca1eb35ac71b4f2d9e5a10343c090f50f2a00e42038d2903323372735c7950072095c7354f2d9e5a3fc487a840d0f021e5412b90e702321e1a873d1e521ce1e4a796c78d1fe21ddc3cd4ff19fe210343c090f50f2a00e42038d2919ba065c7f8cff11e5a1e342b18da89f1b3e346954ff19fe21de43c64ff19fe23cb43c685631b513fc6796878d081a1e0487a87950072101c69485631fe235047324ff1a1ea1e543c6877b03ee095c3b6879d0ac63cb4759840d0f0200e42038d2902321e1c0c782df21ce1e2c74b8e4f03b23fc46e484310b36405c8c48e0d1e8a0e4c1898f291b6e3ea481690410a1e1264668922b1c3d3fc63c685631cc935066e48d409e5b3cb47f8840d0f0243d43ca8039080e34a47a18cdd814a47827a1c7810f2a00e43c685630eee1e3478d8d4184ae398a796c19702323fc4796840d21ea101c694818f0f161e5416f87870f1a1ddc37187810072095c0fb90e71c9e1e4c31f86a91bc63c6c38e902d21be38846a2852b1a821e728fad1f50f19320e32687210ead3fc67f890f519061e527abc79d06ce3d5a66ccf291b1931f6618919519c135de8188c131cf546b623891ac9fe31e34206878121ea1e5401c84071a52158c7f88de31c421e7486f825702321e1c6bb856f09fe41846a28c7d1b9210bc66c901703ee3c448c487931e8a3d0c66e8f6b0e6a367c1808e9703ae07647af903719ee335a6bbcd29081a101c87a8ff10f2a1e342b18de321be095c710879d0f0200e43c483331aee1de478d901703ee33e26bbc78d0ac63fc46f18e210f3a1e241998d29081a101c87a81190f0e437c3ca82570f0200e40fb82df1aee405473a8e4f1bb23ca415683051b6e40b48338d9f019e12648888ec718aa4294672911b027a003c07d906a9bb3101c206879d0f0243d43ca803903ee095c16f8d771c9e048408a8d290626376471191e317e1305e46e8f4f11bd478e6e4879d0826478a5f8c7890666405c86b8bf1214a037c60b51e38f120ccc8188e7b20f208c40a491e31d59437e86f878c9c4338843c64d418f120ccc80b919521ad35de3ca82e303ae3a5a67cd19521ad38863b68e209d3318dc3c94ff18f161e342b1840d0f0243d43ca8039080e34a412b8cd91fe21db478d4ff18f1610343c090f50f2a00e4694840704ae33643c685630f3a3fc474c807500da366c78d877b03ee0a3c67c8ec69fe306343c551ad8ee646b27bac33b045a39ea6bdd0790c7239ea7bbcad715a63ddc6c291f71de235ec7ba8ff09b7b41b45ff8e76a1eb43d46de8d76a0bb02ec0748eea9bb30bdc0f883129b5734245628f5b15b633cc6d54eb1903241826bbc78d1aee1e743b6856321ea09647588f1b1bb13ac60d090f49aef35dc79490f50f1a158c2068781080e104c1ff8d2904b200dc0d182dd1bb23ac488d81190f0e378c78d87370eee1e6c15682b5057a36dc3c9850f09323e5c1e78da50f16367482e844b238d35de87a8d770f1a158c20684071a5209646a081a31bb23c6c3bb879b0f1a158c3c081a31e361ddc01b8eb11bc641845f18e6522362f7c3c58e9f1f6215bc73c8be097bf0b740d1825906ce0e1418a8bdf1e35350687a82590f1a158c6948d412316421427990af0eee3ac43cd90931a921e2c7d890309a9309641b382dd0709462e08c878697bf39943b6907a9a83068c87a4c97992e3d1a903cfd31cc13d663c98abb1eb2481a86fc47121bd43d60ce90f4a3eb13cc8fa4be38f1a1dec6f952079586481a8fac78d0eee434c6c84f499afa382290ecfc1157e330c5574e4d8eda1c8c60050f5823a43d43c68e4d243a1e6c3bb86e318023dac3cd86e30f1a1ddc2068781080e34a46f18da91e3636446a284310eba37a46dc8f03006e04646ec8d9f04ce446c3c38f491e46475c7448792a43b148c90e4c7d8f1a36e419991d518fa3ec28d2d06520ba3dac901521d9c9a0ffc2098d7721ea1e34203840d1a5248743bd876d0eee46946f191f50d9a35e489b8ce317c6372473290611f6215bc8578cfb223639e488d80a101461f4408a87dd021235045ef830705ee462c3cf8d9b1a9248bc1474be388260ffc87a91a523ea1e34726921d0eda1dec203840d1a522f8c85786cd226e338c67d8db31cc6444c1298f230e9e34443948beb17da378c08c87dd021203fc3c38f971d12350c81590290f261a64350920f1bba34c4718906497c7101c69490af223547d66f191a50f1a48743bb876d0ef639346bb90f5081a1e042038d29006e046409081150fba446c3c391f51b92028473290611f6215bc3c48e7917c23ca415a82bd060a36dc3c98d9f20ce033c7cb83cf18ae09ac5f1902d21863a543cf909f17fe2f4a5f0c7dd0f0200dc6a08f4917c23baa73ccc31186a480a6a0cd4106252f863c0803722362f8c05087d1022a048418382f723162f843cf8d9b051e099c91751f582321e1c6948407081a1e0401b911b0fba378c8d2878d243a) (q (ReplayFast.packedGroup 6 0x378c8fe4d2d9f421e0a8fecc83023a47f42be905f08e21e0a8fed1fd08e21e0a8fec79d17522ed46c58f471ed247f4641879b023a382c6968d910ace482436f86e10e861d048da86390f0546d68dd89c30f0e047482f8eb30af615e448e8a7b0fba1e2c511879b1e5646d418282e7229630e40668cf1209e14b46b74cf1819a46ec7148c3914461e1c48e89c30d521a5c3c990ab19e21e043ca85bb0f2a15ec2bc87871e561e0c6b78dd907823bcc2948ce71e9a40ac2ed9042a36b06743cd87871f76413c29591b5206a43b40678781006e0154775817502ad3eee79486a91f760c4a8a5c78b033a388c17780b9026203a47b28cc5010641ba904c79b241218e43c152098f0e48243c98c83023a1e6c6c8856720be3acc2bd85790f3a2ea45da8d8b1e8e3da48fe8e0b14f61f746968a231bd23a046dc852d22961e1c795891d0f3a159c4e18c37187203346b7c8df0f16317c7988a4d0f063ab480783c11bae35ba8a5cf290f3a1e2c0ce8c830f0e43247b5914b0caa1e5401f81f50626427417780b91989452e794819d0eae07ec189917f213a0bbc35f80b922961e527ddc1fb0f2548061e0920121d93d9605c8f649a5b34b46418de3023a478a696c78719061e2c094818d1bc604743c1879b08e218e47d0905f0a5e34b47dd4c839bc6320a73ad0f10f3e0bcc73a4d7b8f161e740d890c899071e243c38c831a521f2402d80550f061e0423883c11c5a3e847a6879320f21e6c15e90571af63dd40a2831b06660ce43ce91ad0f163b046d2906f023a42a2662cda51dd5320e6418557023a37cc3c1522b819a0c6c0aa4c838f12067464190d90f0e1e2c0948df902b6032c3c08be9023a48ac3c14d8382023a1a915c0cf2056033c6db8471063a03343c4878b0252067482f8eb32456360c3ce8ec10676301c6bd8eac9da33b046c1c7890f1604a407c906ea4571e24915833301c634fa641cc831b061e0a641c19d0f12320c3cd878b025234b26c1c557023a37ca641cc831b0606743cd811d1c1647826c1c7830f0e1e6c641819d22421e546c1878b1da21a7c31c8de9198a11c43c48fb7019e032c06687810782406c756902b195a469c7b0905f1d6631d4644907e9b07155c08e8df29f6f06743c4878b0252057a641c78919063edc0528d949f6f1e6c0ce878b025234b28d0c1070625320e3cd87830c7237243c3819d0f123b446f4869f19061e2c094815f019e032c0668781078240ac8d390a92341320e08e8d94a0ff41fc3328c830ce63edc7f45225a44a360a62ccc591c79346668c89a29ae734644d04d8f9b1e26826b5cd6b1ae5391e7238cc29b1336248174d0d9a1a327a685cd0b1cc1360e6c18db09c7b38f46d84d819b024282721ce43214134463c28d112031314e6298c489f6f181c7db4c3198621e128e9cdb923a5343e6878784a34f06948d3522ba4561e2a665c19f1995466e09f919a988f311c6204f419e821e12603cc07227d35062348d4099b7336c3ce51e3a3c61e328a3d1470f0d3dde7bb878ca3c347843c24e0b9c161e327a1cf430f0d38966e48e249eeb3dd43cd4c919932324288ec3df22393186630879aa1f718c487d4de1881e3782855c2db2155428e851878aa02f405c3c24ea38ac63a8a88dd11b0f0946a68d4879a97cf2f9c74451a3a3461e7290aceb3242945668ac879a9d57116475551e38ade155c6a24c81990236fa8a5c03f05be452a687cf231a8d33e63908cf89bb337643c34d599ab2406c3178f4ea28f1a6c24e90289b2f033c0658e730f021a6c1e08d969c6f15d42ab8d449efb12241d18f7e98ef34644d089bb1c86428450b8e3919d235ac6b98c771efa38dc8a3913b1a1e1c7c35f8cf919c536366a68d8ca14b12b46fa4dd9895637d273ac2eb19c933e6327875699af444c3ab4de18c66378274bc79504ae1e5401f81f31d2d3dde2348bdaa43b1e24704c7831ab2406c3178ef29aff35fc70450bf81f241ba89fcc0b1d6615f4765913f0f1146b62ab91aca3c300fc8f04d7d8f16155c394909a9c1715a47054cd58f3a1bc466a8d66a423033c05f90269b830674065805502a9371e3ce84191de6371c6e04ef1a10236fa8fbc789019e03348fb9111204d47de3c4805b02823d3c72b4fc39f8640ba7eacfd5193d3c7e88f88131e3d343e68787809ab33cec4048e8499e71e1c35291c89fc73f8c6798d5915b1361631f8d3a9c0b38143c64d879a123d6c5628ad715a6361c6c291f71de2484286ece050f1940365f487809c4b346c22b8ef4a3271e2c0c98eb319c2422c7da4fd38f363a047398e2ea34f04a48d0512fa22644ba710c78d0aae38826b7cf2d14163f2c62c8e3d1b62286c7ee8fe71bee3f647ea8c9f1ab635bc8d38d19130a268c4dd8e432142285c71c8e3f1fa6398455b8fd70f0234a41e783cb077e464c4798793157a1e545708ce9004e2b1c7128d6b201a38dc0e7899f19ca26dc86e8d7d156638245618a13217e3fbc90e51618dbe45827e0c78d0ace47d2873c47121ce37ca8c3d18719d53fa635f86c919cd357e2ab8e4ca0971e3427985671a8944c619c8da4a147063c03880ef20dd48767bc921c9efb3dbc7bd89b71afa382450a8fed1fb63f4c7308ab7158e2b647e1902f1efa34ac5c58d2b1712428c36b91312276412c6af8fe91f82330c55a8d0915862afc7bb5037819a) (ReplayFast.packedGroup 6 0x8a46a78ef7051d3afe8088173022148964dd92249a33261468c4f8b8e521d3a6f9c72b0e9d320e641877b023a1e327d3cdbd1ebd320e6418fa7034237cc3cd831723661e047c58783078234a475f8f5d230a46a462191030f163e048b68ce505723a6480d51a99f4e37cc3cd83171eba3e2c3c191a91f561e4c6ba8d3aa20736e47d38df30f360c5c7ae8c83034246cc3c08f8b00b601443c183c11a52440c670833b06623964317901aa2073e9c6f9879b062e3d746418ebf034246cc3c08f8b0f0646141e08d2919fa440c86190c7243946163cd918523053e2e6f18f8aa2db0b541b68384a30709843ca8f29057a460a7c5cfa71be61e6c18b81a102aa3afc7948e730f053afe7d38df30f360c5c82b8d7519063d746968ebf1f4e0b746f9879b062e415c81881a102aa3e2c806916d070a314413f91a0a2db37cc3cd900d1f4e0c5c0d08f8b02b6055475f9057206236e47e8824d04be09fc670811d234204cc3c6916d1a4e397c3c54e8f879e1a9c8144ebf9eba3e9c6f9879b062e415c6ba8c831a5a3afa881c2d522053afe6f18fa71be61e6c18b81a102aa415c64187831be61e6c73986a704661e4a641c1190f0d439e2a991d51a893d763c18471023a1e32877c1a102aa056c0828e631d0e093412f8f3c9be7378c7d382dd023a1e0c08c87870c7237cc7d090ef1eba3e9c0d0878d20be3b2c0ad4bf397e641a26f9c78308e204743c650ef823a1e748778f5d0f063e9c0d0878d1be6417c8738eb30f160d9c3a3838522a6093412f8ce119060cc475f50ef8f0611c48774f5d9bc63e9c16e8f5d014a1e0c7d3831702321e1c8dd8e8f0c723ecc1918ccb23563d746ca81a10f1a372482f8eb31d96472c75f86a50506028414080a306260df4878c78b21d63cfc8788c52a18b3b2c759878921b2431473e8bd91ce9332e6f18f5d014a3d746e4878323763e9c18b8ebf06461e3482f8d951d66332a7aecf5d1bc63e9c3c1863919e6443c3c4914f08e246b43c5811d215204a41be8fa70f0604643c386391f42068479f8e0b01fa398a8d6c783235a33ce6f187831f4e11c418b91bb1d7e0c8c08e905f21ce3acc665514f84b23e9a8b6c155206e45b28b9c78922e6339a641c79d1d66480c8a98ec69d1f1aa4747510fa3760c5c7894c6b98d6443a7adcd091eb53e9e08c8fa6992f325c3ce4fa79f4e320c8a74fad981e04b47d6514f823a1e327d3cde31f4e453c2ab856f0b4e11c43c1514f823a1e3289ed13d0f0d3e9e08c8fa69fa747b4760911aa2570b7c0e280cd056e38a289ed13d1e153e9e3c38fa70f16378c895878902523f4c02a87810f06453c3cd86a519e63a3c06790d4a29f1e1c7e9878300aa1e041e0805b1a521e2c89587890252378c0c6914f08e23d346ac90a91cfa0cec7608e53189a41ba8a7c78b22561e240c6878d014a453a626c7830f12406c6ac8d750c6e313470e879317fa339415c831b20ad3f4e3c5912b0f1204a43c38fa7031a056c8dd8fd30f361a943c18e8f9d1e1e6a7e9cfd30f16063489587890252056c18e815f187e378c7d387830f161e240948787031a11c46cb8bf9215306948544fd38f16063489587890252056c18e815f187e378c3c38fa70f1a1e0c0d28d9717f144ae89580550f021e0c694878707823f4c2388f4d1c5a3e827e9c11d0f1944ae3c1878722561e6c7d386a51bc61e2c0c686391fa544ae3c18de30f0e3e9c3c5818d225611c408e90df220a417c6ed857d1c2e403489483c1232e1e043ca80cb23661b0c0af91bb063a3a42894c11d0f0e44143c5912b1bc6437c2b4847120be15f4806818d1c2e376c7d39129019e057c0aa90f71f7205cc07e911aa1ef0c748dd878b1f4e0634748c78b061a37c474881750eae43dc08851298afa1e743c39129224e40a47d28d030a521a9c672879322b635d47564df18f3a425c6f88cdaa25704743c64c218f121e6c19d8c211cf53fd67fa8d4497f31e245fc8d3e9c131f8c81e4ca58f3a388c6528e189f4f04647d35105a20a1e327d3cfa7023a1e325fcc78b06760ce47608e5317f241ba7d3c7871f4e38248958d2ca20b159c2798df29c13378c7049105190647f43c5879b0f06410413f811d0fba417c189857d236a1e72820cf29069e39cc82051059bc638248fe879b201a1e2c0c68e171906441418e8dc7023a417a6e3c78b1bb615f43ce915919ca36941b88cda9c1311c43c1501f806e407a7d3d1fd19061e1c7d38e2d9aea1e6c694805500b601443c08783078211c4716862f1c123a143c98cfd057a338473d8db906621e742be8dc69f4f378c6ba91fd0f361e2c0c68e17201a3e9c3ce915919ca36941b89105063a336c75781a70ce2417a66dc78b20da336c76051058f361e1c8d9905722661e0415e91049f4f19c4641857d1bc6047482f4d759aea3e9a8fed1fd0c721e0a8fecde3190647f4904857d023a417a8fec4710f0548266f1920908e21e0a904d2090ace47f43c38c830f1606346968e2f1f761c746dc8783240239cc3c080371dd61e2c0c6900d02be05d40b790c89f7747f43c38d2d0f3a1e2c8da8fbaa4031e0c9008786a36b063470b900d1c453eee3ee8fbaa01b033418d90409c5f1e2c3c38d2d031a38ba904d20908e21e0a717c78723761c3471791b3019e40348145209823a36428fed1fd1bc6320c08e91e2a3fb))) (q (ReplayFast.packedGroup 6 0x1aa486684891fd1463e6418ecf231e11a408c8d230f0d33763bb811d1b9646cc3c0815502b6450c85d87870782434c3ca8be50d7e1b249088de3217603347398d4522fe3372908c0b9019a37ac39d8789213a370c8d08f292421434e6418ecf0ad2378c70951858eee43ca735d0f31cd61f440528dc90f061ddc8c2831d06360d248dd90d3019e053405f80cb0f0e1e04891879517ee2f943c580bf019e1ddc6f181051bfe3b0c6af905ea2471f440528dc90eee07dc01f8de31b2a37fc761905f0f16357e88d91970f25434e6418e6b0fa202946e487830eee46141a9831d21a634a40288055028a01fc6c287810f26378c08c81fb1b2a417c3c3828f1d660f047638e9b1d0a1e746178c071f0d434e73580a51b921e0c3bb9185063a0c6c1a491bb02be30fc3ca8bf70f16385c09990d30f3a379e7638ca4a1a71ddc7658de320bd30fe01f8de3187d39ae3c18777230a0d4c18e91bb190646243ca8e6b0ace434c3668e491a72379c1458f110cb21e4c6c28e632032357c087815e9abf1ddc68e8bef1a4939ae641918506a646243ca87830eee0d4418e831b069246ec735814d028642ec05f80b901961e1c3c08be51bc20a1414391a1222645bc693879d1abe487c3c591230eae3dac6f180f91ce63cfc3858eb320a9448e85d80cb0f0202fc3c38be5234245bc3ce80b91a4e45841e080cf0eee047435f8de3024204147398dff2056446c38591231b862fd486290549cd7320c8c2835323121e543c1877706a20c6c1a491bb1cd634a40288055028a1e046f0919b078245848048e970f162f9414290d72226022c791879d0eae331467d8cf90e3e34046718f7d19cd2f960ff81fb218245c431f8792a013320c8c4879500aa1e048b080510eee372c361811920120a141438be521ae0c4c0458f230f3a3cdc77582691b9e395c2be8d66a33704643c34e6b990646141a991890f2a1e0c3bb831d2376057c735919b200a0a1414391131a9e44543c9878b0c7e1aa46fc81330e3a1e247918dcd18463842802c15f1cd6466c641918506a646243ca87830eee0c7418d8349237607fc0fd90c10f2618fc1e78f63200a1e042d480371a3a3bac3ce8fc117fe388a8cdcc83230a0d4c8c487950f061ddc1a891bb1b96047436186bf0d920464804831323361e2c8da8e1b8f3a347e7658d1ea337378c8dd855723c630046d4919b0f1140263bb81ff03f643043c9863f079e1c748048ccd1bc63ea47f44e6b82321e1a7e0c15f1f8239ac0998bef0f1640642ab8e1a9d7f02946e48d9520be1e2c76581331a4930fe0528dc91b2a37fc82f878b22363acc765817720f542ee06780bf019642ec3c04fc199061e747358bdd1e953a5e18e91bb1906155c8e18dad05161c8c69251858fba46126a7c7772226470c88a85690f1607ec3bb8d4f186237843c05229a452155c3c5856902ee4062735d11304e61d5c7b5903aa30b378c8c24bf79b92155c6af8c01242a46e47b58bf71ebd46168c28777023a1e328c2d185023a1e328c2cc83230a39ac6e480a50fa2417c6ca8eb31d2e051403f8d2d1cee40846178ef71f0e3f043ce4e978f0639ac0528d950f16372482f8eb3230a028c05091bb23ae1e4c0fd8e171d2e30fc0a18e7321463ca4352831301f245bc79f879d18a215f48624e979b161e0c8dd918523ae1e4c64181fb1cd6442c3e880a51b92417c6ca8dff1d2e29ec5268a0b1f96270c3c58c5f18b2286c7ee8fe7123a3cc46ad8ff111e62af45d48bb516a2057c76581291d7e1e747a38789144600fc01b8e351c663da47958f2f221a37dc5708781130a34646748fd922c226ec87a8fd51c86267c6898a17136e38e47a48e3f1426481c7f78ab71ef22b1c71d8ab515862b6c7e18119132637646b88f6f19ce35747bd908122a2361a74bc78b1d661e5474b803f1832465c88d814d028a37f473b8f6b2029465e7598c831dca3b0414782670f3a3b2c7e0c57d220139ae8c287831cd604747e04e6b9b16320c3c191bb230a475c3c981fb17522ed45a88a0b1386046473591971726310c694805b00a201540a28eff21fa1e048d4879d1fe60f048b08ae11abe3da43c58f31187a3c1c6e9907922263c8c1438f5d18463362783c11d1e0d30f661e8d4d1d4234f27aece8d1f5245243768f5c9e0f475c55e8d5f149a3f2c3c58c5f18b2286c7ee8a7b1fce264c6ad8dff123a3fc46b989bb1c86285c7ef8fd91faa344c783878122c237841e088f31d0237a47898f3b1b721e245128f4f182e395c63b90a51de1310e8dd8783230a046473591971906475c3c981fb188630fc73980cb1e52468408e810522de37fc3ce8ecf1e6a3a1c6af82530f1634f47728ec1065a0a1c6118d551b19310e735811923ae1e4c0fd815f22061e0408e8dff188630c43c551039cd6475c3c981fb078237848b091030f16353c09486bf0f1245246ec8dbea2070474621cc831abe478c3ce8789025a3bfa8d4cc831d9e04746ff51979906475c3c981fb0d4a1b0c7408e731ba618cc83c9113050e44543ab878b1a9e057c02a8ef70f021e741e091470e3e45226a7cc831a9d39ae8eb879319061e547358d691d9e465c90987809a9f04cc68e8d4ea30b04643c34f5d9fd21c7c3ab4d4f9dfe1e7268ecd5f19f230ce8de878aa02b016c64187951d2e07cc61e90151a7a30cc1958f871a3a) (q (ReplayFast.packedGroup 6 0x3e3c3c48da7211a3acc05180a120421c2479481a11b2a1e2c787836702521e1c3ce90a30d3e1a941898115180a1e7c6238dc11e6e3394771911f1ec937067dc82dd17ca463440e8793190607ec7948f1f0e1e41e412c8dd1050a372475f8f8f0f1243c46ca878b1e1e1e1c35283130d3e0d9c3ce81291b821e046d3908b1d661e0c31990210e1206840668e7f02aa487c7c38ee31eaa429472a50f19f720df478fcfb904b2068478f82dd07093c7e6418fb9231a2f94387881d0f2641e412c8dd103f60a146e48ebf204206841928d251e3d3afe6f1905e9a4b465c2be8d249e3f1e247dc83250646320c5f2907904b2463440e879303f60a1405180a11b923744810870f1e52068416e8f1f0626378c82f8d951d7e3acc7da8c2521e13c7e7dc8c8317ca41e412c918d103a1e4c0fd82850e1e1a9436e87871b263c7c751518d9bc62f946418fb904b246346e480a50f1a40dc02d805120423bdc3ce876f20be365475f8eb30afa44048c950378f063ee40d090371f720df47dc825903423a3416e83849d1b3ee418b8325064646ec5f28c83231a1e0c31f879303f6096481080a50f1a372483c81a10eee417c6ca8e8d1d7e3acc3c58e9b1b723cfc8648c271b4a15f48348c4f0f1146365f28fb9231a1e0a84ec4551a21447e13282691f0d465e7599196a177378c3c68e6520c2465e2b791529dab1e2c09981311bcd379667184091bc93ebe2b28e129b0b3b1c71191a297cb43cc5f28d8502323eba81bc1551bc639ca7d7c7771f7209640d08faf1b9234b43c190371daa1e4c8cb91b302aa1e0485d80b90782447c16e8f29070a0c4c78d8da7213a37ac3c45197814a37243bb8fb904b206848dd8325062e0df46f48db91bc6365482f878b1d66465c73b8ecb1f4d3b5676a83cf1f66447a7d7c7771f7209640d08faf0f06349c8d9878119de484c8778d2d217a0b741c250ef9f72320c12c8d3321dd349e6418fb904b21e0c6938d3305121ddc0d0811d1bc637fc60a8f3501fa3cf40a28ef71e1238843ce4f3d82be40646158f3c9f5f320c7dc825903421e4c76a8fb323661e04677911f1a5a1e0c90990bd1f5e30540868384a23f05540678de320513c7e6e4807f028a3c7c88f8eb31d35361608c87869f5f3ee47d9879304b206847d78d85217a0b741c24be58f061ddc7dc81190f0e2f9486087811f6637026c5d0bd07093ee60ce8fb8992f325c6c54f479e8e362a7f9cff31b153c662ab91b897cb1e1c5f281f70f29349e6418253045e0a126f0c7dd0625448e2b78f769cd7378c6ff4cdd84ae00fc04c4fb99f7204743c64fb98f06320c3bb8fb91b9202943e88cdd00fe39ac0a080bf0f0e03e47d090211dee1e7474e906f1d66378c82f4e6b99ba016c6418fb90fa237243c187771cd6057408c87871f4240846f18ebe99bb3ee466e87831cd646cc3c0815502b6450c3c391230f2a37845f28d271bc639ca7dcccdd0f061ddc73591b30f02320c7dc8d2900a2463c3ca8de11e32033c0a080bf21761e1c1e0916117ca307460f8f7f22e2444c0428f231ece08a47908557050e309407c903d20de3dac75987571bbe1c1c38286f123ee3cea8b8c0bf0f0e0f046418dd32426041460a4f67828202147b38f6b0e4636a473b4f7f9a521e043c383c11efe1e4c31f8d850d523b0c7288f3b08ce11bc8b884f107b2316c85c4c1f817e1e1c06780511a52320c8b78ef721ae468414482871e523c8c83c8c1f1e7646bc8fb4f199cd646cc3c087831f72463c3ca8de100a2016c6948cdd0eee320c0ae8f1902321e1c1e09161183a3b2c6198eff1a3a1e4c7e285570f163adc8de8d1f0f1233f466a8f2119c13f166198ecb0eee320c3a88f670c9e42b46e991bd1e761e2c6388fc519c53bfe028877719063bdc77f90d705120a1c3c98f6720f21aa42ab8d350f163adc3c44c1d8f0e0f043ca8de100a234a43bb8c830f3a3bdc77f90d705120a1c3c98f2320f230746c286a919f63cec2379171209e45e486685fd18ba354483e87011aa614c48e684f121d934763c18e6b02ba1e546f0879d18663b2c8018d290eee18fc6c283c30b5a3cec909846f1a3a155c3c58eb70f121bc47378ddf1d8a322c64791cc9a3b1ddc3ce8d1d0dbe30cc765805b19061d447b3864f051230548de921f1a3647748398f909e331e548d9878117ca04643c34fb999ba1e0c73591b30f0205540ad91430f0e3ee43ca8de117ca349c6f18e729a4f42ec05c80cd0eee3ca48d0916f1a4e1e7468e8ecb18663c627dcc777023a434a619c7210e4630ca66ec7830eee39ac66e8fb91906372403f805b0fa2029408c87871f42378c8108d9520be3afc75990bf02b93ee67dc877723661e040aa91430f0e0f0489187950d7e1b245f292111e35448e0aa80cf22861f440528777224600fc6f18d951bfe3b0c3c5911b0f263b9484a4fb999061f440528dc90eee42ec361815502ba3ee46f18f1b0f2a016c6c28ebf1b2a417c3a087930f163b2c0f98175051e480c83c8e6899bb1e0c73591b30f023374694918f0f2a1afc08c87870782348c0678f7f1bc6033c3c38e73190240aa691cc830f0639ac8d9878119ba463c3ca8dcb0d7e04643c38be50d9201443bb811d02ba378c69185570e821e2c88190d71c35348e3c383c100a21ddc6418d451d961e7477b8eff21ae0a1c3c990791d86) (ReplayFast.packedGroup 6 0x3ee43cd83330f120d1c18e8c831d8e0a3c79ec3071e79465e0528dc91f721e6c18e831b1ae61db440b8efb0f1242ec6b9876d1f721e6c18e879d102e3b1c7328d989ebf478c6b9876d0f063ee43cd815f20060c5c18e831b23761e7440b8c831ebe36e41a3833306620cbc8c48bdd0f1233843ca8133232e04dc3c58f531d8a339425584b31a063fa467391371de619642da8e8b0f12047485d4e8b884e3a2a7afc7831f721e6c0af8f5f069e407a8ccc79d1f721e6c6418ec71c6e435a77dc79d025a04ac77d501f9ae6320c8f18fb90f360af43c99075057e3ca43b6879d102e378c18791631b6e3ea481690d71cca2fbc096813708d23a1c3c490c30966340c80f8ce69ebf35cc3b687831f721e6c0af831d06361e7440b8c8323da39ec7af81371d8e435c183903a9e7b35cc3b6879d102e42ec7328f509ebf1e747118f5f207609c479e84691cc9478e08c87869df7388c77d4d739f721e6c6b991e3014a1e0c8cc8d2900aa1e047c1910b1a760ad478c8f810f153c666e485571e323a7483192150f121e748ea8d9f218e388a69dcf8323c637248cc8d2d20f235cc7dc90569f0746648f187831b9235cc7dc879b0f0e3e0c15f91bf1a761e4a8ccd1e3233235cc7dc879b014a1e0c915878b228637240ad91b3025204cc3c087890782479c6f19132a3cf1e0c83c91e71b3548ae6e485571e323a7483192150f121e748ea8d9f218e48ac71151999ae6450c3c351e7a03633f48f351e39ae6478c3c5919900aa1e046328d1909e612447dc879b0f0636dc02a8781078201447e8905720f234149098795007e3d0268ccd7318ca466402a87810f0634a48f1878b1a323e067dc879b056a0ab415e8793057e3ca41e08f812186340c7858de31ce53c2e75b8cc50f12432c6f1849d1e1534163c1805500a234a47dc879b20f208ac1198fa11e461e4c7128e509a33478c5268a0b1f961e2c62f89c318b2286c7ee91990f0635cc63280550f02463c5708795078223cc028805b1a523cc46ad8fb90f36320c7e8903120ae3e047c38f231d8236e483c823319fa3e8479d92130f262aec233846f1c4a24747288ff1019e127475b92210f12288c8018f2b1e5e3bcc6fb8d19130a33a432c8fd9137643d46828e43133e285c4db8e391e9238fc5098d0d1fde344c7bc8d0b0232264c7b78f7b1f8e391c6c28eb30af215f4692906d051240fc0788309225936163c4879519d63b1435f8eb51e49319608c8786a33335cc8cc8de31f721e6c0aa80cf18c946666b991e323821e2a896cd731f722eac3cd8c8316a23acc2bd857d0f3a38d4198909722aa3c8c16d8c97070a2ed28e0cfb90f36450c3c3815b23663f4482b81330f023c8c83c8231198e484c6a351e39bc6478c08e91c0a3c7378c6b9815b20063ee43cd900d02aa155c08e810523c61e2478a8fad02523c8c89691990f3a361419982311f5535ce6b98dc9014a46e46f8814500fe39dc7598de320bd37c66f18d7323721e2c70b8783014a37246c9905f1d6637c47da51b99ae602946e48fb90f360c6c2ab91b91d3a418c90a87890f3a47546cc91651ebe3bdc8ba4d7382321e1c7dc879b2376320c6b980550f061e0486c918d0ace13cc69c84911b6e37446c1518d9bc643643c58d730f0605347dc879b0636320c08e8dff231a0d3c156830f198a022c142518d8f1605340a28fb90f360c746418cdf1ba23b048c68ef4a1b343646b951558f2645547f18abb156a3f9456190cf15b63d6267bc7930f3a0ccc8d18e23060633dc7538ff91ba943666f1811d23813ed63c58fb90f360c743c48df90252033c7da8db7184135ce3c18d730ace36a48dd8d391bc643643c58fb90f360c7408e8faf188935ce08c87870f06378c86c878b1e62356c52689931f721e6c18b8bb5063a0c6c5d58c8314163f2c4e18c5f1c2e047462c8c7b14f637fc50d891d1fba3fc47f38d731376390c50b8fdf1fb23f5477c8d0f04563c7c87e8ff31ed23afc3c48a231e5638e44c28e3f133a481c4db8ab71e923f5c5098fef1ef238ec55a8ac91fc630a473d8f29057a430c73987931a06057c61883cf1f121e02614cb51185230945548287155e07ec1888ac515762e4c7c64ebf8f3637e419d80cf1b6e39ea78fcfb90f36320c86b830f23d93be66078ef89f1340b47c48dc29c6f0c0c81d50d98aae3ee43cd831b1bc604748f1878921b2351471b8da923aa3d7a6f8cfb90f360c7418d8eb30afa37c26e8cdd10f35337e0288fb90f360c6c1248cdf1b3639ea6c2c79d21b204b46c24dd1845639ec612828a99bf01447dc879b1e46022c19b8cc4a1e31e6c73d8ea71b363cec67e90f0a2bb1e6c18e831b02be385c0998ce51a1e08ac8ae4f839f061e6a8e0c5571f721e6c6a28e3723aa47047de4faf9f721e6c7d78d4520323acc2be907a9b071e2c7dc879b063a3b046c181451f6a40f4759810319be40726c1c10b013131163c58fb90f360c7418d8789025244947da8f3f1a7e30846228da49df31e2c7dc879b063a3034028813300da3be46c1815ea1e33bcc601c6591805463607e903c97cb1e2c0948fb90f361e740d8907b1ced44963c58339067636948924e8b885a3a2a7dccc831f7209645f29079231a20743c990f11ba21e32878cde31f720b748788f1f190646345f2870f103a1e4c83c82591ba207ec1428dc91d7e)))) (q (q (ReplayFast.packedGroup 6 0x450c3c3877909f239b47478ee69e87032c3c080b9019a033c3c3879b20ae40c4119827b18a21e4c8d084f91e85335e0aa8be597ca335c79e8d731f721e6c18b8f6b237648a440b876d0e9e1e74889916f18f61e5432f8f3498f70b7c63d52299f721e6c9148cd701961e045f48be5019e35cc18b8f6b063a46ec6418dad0eae15a42ab9113225e3284767878b1e221e546a387930c9e16b46354be599ae3cf49148fb90f36320c6e58be50eda1e74065916f0f023e54788879318f61e542d680cb019e3cd4715878298f73ee43cd8c8303ee46241a783129f2b3ee43b6879d01961e045f4916f017e095c3ca86bf0d923e5479487831bc639ca7cac0cf0f3646846f1827b1cf60ccc7ca878897cb3ee43cd811d19ae050c0679229063a35cc64180bf01961e045f48be50f3a31ec75585690aae3b3c73190190f161e546d08ec102e21afc1158dd105163ca48f491009d5735cc7dc879b062e3dac18e91bb1906300475587950aea07dc66e878b1a663b0263dcfb90f360c6c66b80b918f63cf45c98317176a2eac5f28ff31ed234ac91480bf1326047453d8d731ed60c748dd8a0b2226095c766919d0f2a15a42ab89c30d7e1b2448e878b149a44ec8a68f311b1e48944dd8d5b1436390c7f88a17130a3f7c4ce8fd9136e3f547a48a131fc238fc9038fdd00da04147434fdd94163f2c05f89932276363c8a6922514363f747f38ab71fae320c12b8ae104923ee43cd80cb0f022fa405c80cf16a243f47918d9b19d63ca48618c55159e3f9471d8f791fde47a45124ceb81721e6c3c18e7b0676314419b87891f0633925f2ccd71e7a35cc7dc879b062e3dac18e91bb190645bc5f28c010f2a07dc8c4834f23412f9605c8d731f721e6c2b485570f160dc486181051fa5335e7dc879b062e335c3b6879d102e057c6b98f6b063a46ec6418be50f2a33ac3a79113203e197c8fd4ceb9ae63ee43cd815f17ca1e5466b88170232400c79e92292376320c6e586bf0d9233ac78887931e3e1e246e18f4b19ea04cc5f787830f1640642b78f931f9237927a5d2291f721e6c6b9815f17ca1e5479e811919ae372c35f86c919d6320c78887930eda1e7418e8ec71e960a2c61a90790f06406404c8d4b1bad3c7e7dc879b19ae1db43ce881702be48a46b98f6b063a0c6c641812d02560ccc78f8ec71c46302c61a8bdd0f06420c80c9079198e43e4234909d203533ae7dc879b0eda1e7418d82491e3e1e246e18ceb1e520af43c990751bc640b2675c78920063ee48f68f23026604dc3c58e230ade0c4c675827b22ad3c7e7dc879b063a04b478f8ce097cb3ee43cd8c8304ae07dc5f24cd79f721e6c6b9815f062e335c08e8119200648a47b58c831d4e1e747658eab0ad2155c767878b0f2a37e435f86c90f12370c82486f9209630c467387811bc63ffa755cfb90f360c5c8dd8ecd1802418c8898eab0f293a9e7dc879b02be35cc75385690aae1e2c70b837121864572753cfb90f360c5c7b5831d2376320c7668c01203e1e545f78cdc9e7b48a46b98fb90f360c5c7b591bb19061de408c8f3d019e032c3c08be91d4e1d5c8898f110f261a9c7d14ea78db63e8a79ecd731f721e6c18b87791906057c66b86c30f2a0c4412b8be599ba2fbc86d501fa226436c7a581f7186a1e5432f9018a45304643c34e6d8f0e033c7478793019a032c7398f650f023ca434d8dd9078240cc89e8d0319ca31847364cd79ed646ec66b92289ae73ee43cd8c831ae61db43ce91e3203e34a402a8ef70f061e041e08be51e7a37243e8901b1d0a41e414781fb0f2618c475387891de633f47c3833120760c0c8194f3da03e014402d8d730eda1e747dc879b19063cf48cc834b066233da79ecd730eda407c02d805117ca3cf43c480550f02320c7dc879b0f3a435c0fd879303ee1e542d681ff23c61e0c1e08d29102e3f4482b90311f0e3c8c83c91e71b7233f49098dd520163cec78e859308ce11bc35086991de6196474587330e7a3fec76f8d1b1c4a0f64646901d0f161e847a2917309b6345a79ec79d1f721e6c199919920612f968f1901f0f0601543c083c1190635cc3b6879d1dee016c69488171f721e6c5f28dc9014a1f4480d9079051e07ec3c98ea71e7a1e22753c79d0666468c1818ea697cb1e0c02a87810782320c3ce8ef700a2016c6948fb90f36435c0fd81f70f261e545f2878921e20d148cc50f19f721e6c8dd878300a234a464190f123da0d1c67bcbdd1f0d2f966418fb90f361e7486b81fb0f2607dc3ca85ad03fe0c5c18d91bb0f060f041998be519ee480c6cc91990e521afc0d88ea70e9e44dc8058f3b0cb232ac642501f9ae61de48f1901f1a763c543c480cd019e1db47dc879b2286032c3c091071e520af43c983c71bc640a2883c79d22de02e43cd91a10f063e0c672832f220e40ca78acd3b203e35cc3b6879d1f721e6c1998f151f5a3eac11891969a77407c0aa4f5f976a325a80fcfb90f3635cc3b6879d203e478c1998789065e0d147af8779063602e47118ce50f063e0e68180cf017e468406581fb0f021e4c1e08de3205237647fc501f9ebe02e46b9876d1f721e6c3c18f5f019e0c6c3ce87791c4640ec85d8de31b6d42ee73d82752341465e3ce8ec722de40ea7afcfb90f3635cc3b6879d102e057c7af8dc9014a1f448cb83330f1242ec6b9876d0f3a) (q (ReplayFast.packedGroup 6 0x435a7e8cde317ca01543c087831fa20f047dc879b21a60d140a2831b1e5234a46cd90ed186a3724052807f1b2a417c7598f9d1ca61e2474a8d3e986b2f943c180550f02434c7948d9b23623ee43cd834f062e0c6c8dd8d731ed6014464182ad23121e5460085570f163314045830f21b5366e7e880e521a53f468698fb90f360afc3c350d397ca434c0a68fb90f36033c82b907900a23f4479182330f26366c6b98c3500aa1e043c183c31a523d0c3c38d2d24263724865901c9e8702fc869cde317ca434c7a18fb9217a3724696907920ad42f685e876d0f3a2f940288fb90f36320c86b81fb1e862f940288d731f721e6c82b9031244241e46cd827b200633f461a9098a17b2f948698f431f7242f46e48d2d20f2415a85ecf4321a642f43c191a90f2a155c3c5856917ca01543c0878321a60f047a1805100b634a46b98fb90f36415c7e8903124423adc77790790466366c6828f411b72400c3c4879d1f423cec3c98cfd093a346c765846708de3bcc32c8d84a17b364c6b98fb90f362f9402890571b3630d402a87810f060f0483c92131fa23c8c80e803f0f2a2f9402a87810f060f046b98f6b00a234a47dc879b1906415c7e890790466366c7918fa124263cec3c98cfd186a436c85e901d0b5a07fc7b18d1b1b7641cc805869918de32ac7f48ce30cb21d4284ccbe500aa1e043c187930786016c6b98051213236e47b58fb90f36320c40b876d0f3a3bbc199878b0f1247548f38f1d1d8a3d4c8268e1f1a963724233846f190e3bcc631901d21b638342d887a11a3607fc3ca900b191a196482250d382321e1a7a1cde31e862f947dc879b1ae63dac02a878100a2016c86985670922335c3b6879d23da3bbc791878b1806320c77b87831f721e6c7888e0d0f263b5c3ca50d39e862f947dc879b2376014402d8d7321a6205c3b6879d23da3bbc7c38f230f1633f48c78c039b9202946968fb120f239ea8c7cc8317ca1db43ce8ef7102e01543c08783078235cc7b580511a523ee43cd90db231e3c4414581ff0f2a1e4c83c85ad1f423cec805859318e232ac6018ce2a1a73d0c5f280550f021e0c1e081451f721e6c18b831b237635cc7b580511a52320c86985690aae1e2c6038cdf21b637447a091a91e2207fc7c38d1b0f2a1e4c67e8c2f1ca216b414584891b7641e47b18f3b20163fe46378cab0d7e338c32c8756a1a73ee43cd8317237635cc7b587831802364c08e90d30f29301e7dc8d7317ca014402d878b1dde1e7402a87810f060f04694879b1b9202946968e8520be41e46038eb30afa39ec7c38cb122621e2266bcfb90f360c5c8dd8c831802364c69c8cd70f293d0e08c878697cb2f947a18f290f06378c7394f439e8605525f2cf4319062f940528a7b11e61e0c6e48d731f722eac5a88a0b1f96450c3c38993214e159c2b48557102e37ac4e1891d0f1629343c48a231e62317c7228f2f1e56356c6748c591fce363c7f88d6b21ea286c4dd899d1f9a3dbc6fb8e431e923dec7ec8a1714263fb47e38fd51c723f6c7bc8feb240e38ec55b8ab51fae2b246848dab0afa378c82f4dab8f3a38d41b38dab1ebd34266418be5014a29ec8538557149a3d0c7dc8deb1446282c2b389c30f16317c62c8a1b1bee3f647ea8d730f06450c4c987870f123cac6c789bb1c86285c71c8569123a3cc46ad8ff11e5e23cc6748d6b133a43d47e68f4914263dbc7bd8fed1fb6481c55b8f791c762ad45648fc71fd634245628adb1eb62b5c6c48fcb1c8a3f9c7eb88171ed61f446e48bab16a213e4736905f02ae3b2c7c781770f3a3d1c5da90111c6a3da401f80371b561e5457087811ee20f046ec9081228e44f2853cbe51f7235cc7a191430f0e429c0ad815520ae40c45fd827d1f721e6c8068c5123413d0e3c18f431e5230fc6f18e72987f3ee43cd8f43069e0c7418d8be5014a372461f8557102e1e2c6fc8e170f12371c6574c3f9e8630fc3b6879d1f721e6c5f2815f1b9235cc6f7878922de385c1b890c2a2df02946e4878b0ade378c8304def868a0c74095812d21863b1c7328dee987f2f943c18fb90f36057c18b831d237635cc7b58c01187e1e527a1cbe5014a37246b98f4322de15a42ab88171fa61e74610857d1bc6417a610cbe50f1637243c48c211bc642a2610c78b02863ee43cd831d18423b427e9c78b1f721e6c18e87e31dde3f4c0808efca2df1e0c05f87871f72429c8b7879d0eda3c6a8b7c0bf0f0e02e43cd831b22de468413e91591cf633941998f830f113d0e7dc879b063a2f940528dc91ae6057c7a18557102e1e2c0998eef0f3a3b2c6f1905e9e873d0c0af8be5014a37248e0879d0eda3b2c83151c19f721e6c18e8d7323823ee485390b50f1202946e4878b0ade378c83050b58f360c6c09583331c4639ec13e8de0a38304cc777d1ed1ddd3d0e08c878699af07dc86d4e058eda38125f2cbe51f721e6c64191430f0e335c06780cb0f023d0c7888793078e47047948de3205147065f291c117ca320c7dc8d730f36450c3c38cd71e8642d43ce90b11e221e4c0658781078e3dac3c585570aea1e6c0ad9057200641e41188e1f2426344285ac0cb0f021e6c7888793078e42d483c9213020a398a7a1cbe519ae032c3c080cf1f721e6c8a187871e863ca415e8793078e378c8144f4397ca335c6b98fb922863d0a736c0cf0f36) (ReplayFast.packedGroup 6 0x446a656d0f30f063cb42b19079046647bc6638dc50f26372423486a9210e1c743ca8cad18023c9c65f90fb22f21cac6668ce319ce141c88b4ee99dd204643c351958f0641e41198f3b0f2643ec7794ee9a02643cc3c18f2d0ac63ba4292919509fe1e2c8ef907b0f2a30047b58c910f263e6c3ce811d1bc643727cdc19d21e6158c78d81fb21e6158c86b8da922a5324660090f30f063cb429285030a020f3c65f90fb1922338c39381191f35465680990f30f063cb42b18ee90a4a400c0ce8789232a1e2c8ef907b20e239ec3ca831d063630047b59124a3bf067487987831e5a08ac11991ef198e1e4c6e4846923f23d0402891dea32b404c87987830ac646543ce85751c9a3ae43ca811d1eee3b3a8cac789033a43cc3c18f2d0ac60ccc8f68e7b206208cc8f78cc702a61e4c6e4846923f2398c88d8f231b524652774d01321e61e0c2b18511090e125c24c87811dd21e2490b878b1a2a41ec3ca8c0120ba1e742be871f230d4176879856320f61e546008f6b033a033c24b8781006e3bac078905d00aa00dc87985631bc636a408e8e051c26425c88d52179dd21e240ce80cf21e6125c3c080371dd6015428887830ac615bc75c92170f26470c0bd8e87023a448a90bc4970f0212642888233242e474c73d51c38f1215bc87984970f0200dc24c87830ac6470c6f185a6a38743cc2b187890ade3ae42348d411cc6446c3ca91c322ee47c487d8cc89dd3067406790f3092e1e0401b8eeb00aa3ba43c58ded1a2a4174078831b18f239ea774c19d019e43cc24b8781006e3bac02a84990a221e0c2b191a50f3a15d47268eb90f2a3ba408e8d4117b5469601b8055033a43cc3c18f2d0ac647b4199920b1cf636748f78d151b9211a46a0922d22361e541388f2300de39348d25013a1e646ec37191392026407608c8786a02743cc3c18f2d23de415a859c2d92165401e3c986bf1fd217ac2f48ff9200e33448164f338b963cca83dd0f30ac63c6c8c45097a12e41ec0ed82530632015c8094d15a1e61e0c79691ef1b9234526e2d079198e3cea68ac037031e43cc3c18f2d20f2331c115901b08d234528f7d079198e406a7a9cdb906663d4c8f78dc4a01f403c3c14d159a2a092403a901c9a2b00dc68a91de9b8b37143c4500fa01e200474251e5a3761b8c82b4fbda3aa3ef2849d093023a1e32849d0930f921e0c3cd877721e6158c84986e323ca486c8e18dd31a6e43046f450fb8cb243ea860c77721e6158c3718de31b52046408e87dd1a8a37fc3c390c10512305477b80fd1f2d486e3cd877721e6158c6f1811d24353bde6dc8d2921e6149402d81471dee149c880879d1f0e31f47109218a3cb1e0c84981190f361ddc87985631a521b8c6f1811d243637fc6c891e5196e421c3ca86bf00aa33bc3c051e58f361ddc879878723ca1e4c2b186e31a6e35a46e984330f2a45dc3649148a127424c08e878ca127424c879879b0eee1e0c6e590d1202e47943c990f31e5a1ddc2b186e3033a448485681fb050a1f743bb85630dc6378c08e8dff1b2235149168c2b1e0a362c3c0878b1b5e125c29f8524a02f04643c350d19bc61e6c3bb878321e604643c391e50f26372c3c390f31e5a1ddc2b186e3033a047490d8dff21a2405c91681fb0f2a1e0414286bf092e3b948e485250f1614146df4dcb8f361ddc87985630dc6470c3c190930f361ddc87981190f0e47943c986e30ac645dc6e58f2d023a3e646b487950d92378c3c3879b1b2210cc8a48dbf090e149463f902a9f333e640ce879b0eee43cc3c391e50f263cb42b186e31a6e37a48958dbf1b721e542438de31b5214942828c7f1bea09643c08c0121563dac7fa90c89f331e6c3bb90f30ac61b8c7cc5177a2261afc8bb8cd2a257444c3cd912b03ea098466987531bc645fc7fa879ca24344843a6875905ba369c1c25093823a424c3cd8be523ae1e4c6f190ad21e61e340ce918521da1b8c6a28eb31f7241e46098e6904521e0c6ff901718563c148ec8c7c9f7307ec14251d78f3643cc8c286e30f06475c08c8786a12704748898be521e61e6c876909302920544371878d0eee334c3a98de30f361e343bb90f321da1b8c6a28fb90f26306c83c82711e05306e879879b0dc643b43c687772386372c08c878703f635147598f6b04ae1e54364819d050e1e0c7968dff18363b7429f852519de3e5c07e8be72235306e1298f231d8e440486e879c99df1e1c3cd8cef092e45248158c1b0a493ee6879879b0dc61ddc3c191d702321e1a5f2c11d1bc61e6c87990ed0eea486c3c14f039e0637a2876c563023a1e32879d0f3033a43b2869c56f20c1439e19990e70eda1e72876cde321da033c8698f2917ca01543c087831f721e6c15f8e710f0d43b68698be521da205c3b68de300aa1e043c18fb90f360afc3c383c1055a0ad43ce8f291a5246c46cd8dc9014a022480d8cc520f21e2c7d89082a1db378c5f280550f021e0c876878707823f448698f291a5235cc6e480a51b2a417c3c58f9d1d6e1e226b9cfb90f3635cc5f290d3061e014464190db21da2f9402a87810f06434c79491b11f721e6c04582b5055a366c662879d0f16047471050eda1a63ee415f879a9fa3434c5f28fb90f360d3c1a28fd1102e1db46f1908399061e7477b8d9b1b9202943e89061051e0c0c8414d9b990601447dc879b061e))) (q (ReplayFast.packedGroup 6 0x404c3c284690ad2418269fcde3032a07dc69f877920261e146ff87829a7f04fc6a2879d0f120ccc69f8e7d20261e1418e831b1db6383c3c391ff1cf61ddc78d4e0f9c1e3aea8ffc78308d241e466391ef23fe10247a74edb827e35143ce8789066634fc73e831720261e1418e831b23760d3c1a8818b0f16416475286570ef63b6c7b59162a0b30af43c982bf0f0e3ca480987850ad241643c18469079e3a146db91ff205a0fec8888ea9197a194c6f94d459bc635142ba818b0f1535163b690130f0a15a40ca8d449e373c6c3c15093a02637fc3c24ced89ee0f3430283dd19d93c6e8098dff0f093d4680987850ad211a48694ebd8ef23642786cf0d0f1143ae3c5879d1b4a43ac75e8e231ea148168e88ed3026648128e7c03b0f0211a48e750df8782009c3c04eb19d62364279cceb31e7134be1e083cf0f021e4c0138d2ea1e73acc0d39060a027404c3c190f30ac6378c08e90dea02743cc2b190130f361ddc78d9092a027404c18b901d21e61e0c796901305ba3a046e2876d0f3a1ddc12c8563070a362c1b383630f1647bc6f18e65023a048408a8cb51f62434c83390330f1209ac15e830f1b6e430c3c982851f2e2ff45ff80eb17e6403a740c1a320253716879856320261e0c18b825903460b746c58de3023a3642809d0f320263ca46e28787057e0b0c3cd87930dc61ddc740863f0f0537168098f2921e6158c6e284f319561e6c69b86e30eee34e46c98dd30f0532ae6e290f3202635e43c14dc5a1e6158c6e2879b21261ddc78d4dc5a0260af43c982b5055a0afc8798f290ac61e0c1e78dc5033a32ac3c591f90f2a0b7c8c48dc9014a378c1828e651c0636dc81684991b3e3e5a8fcd01321e61e0c655878b033a371415e8793079e3cb48fc82b51e52158c65f90632272403c79d8dc908d2166c2c98db71ce6144424b8eeb0f02367484d805520ca1cac72d8e86a2731db43ce877721e60af43c98cbf0f0632ac3c5819d079e3cb48fc82b5057e3ca42b1913921f6334462b8525204e400c27f8789066644447d58e57063a3d3a62bd0f3057a1e4c65f8cab0f1606741e78f2d23f20ad415682bf1e52158c0678eeb1bc60c14732902d023a367e8698fb11b3e1e2462b91111aae3392668c2b5057e0af4794842d0b36164c8bc8db7205a3ea47398cd10a223bac6be8ce6a2731e2c3c182bd0f260ad42b18521227214543998db72036164470f909b18e232747758ea9029e368c88d5063a0261e0c655878b1b8a0ad415e8f2920c63002655c7dd1955300680982bd0f261e0c1e790f31e5a158c8078f3b1b9211a489c8c011c9a3dac395879d1d5233d491390d70662099c71b5063a1e61e4c3c183cf1e5a47e42b1906321f630047268f6b19c61cac3ce85251de6125c3c48781066604747358efb1e3648b277dd0f3092e1e0402a8789033a158c1298efb184d418e879811d2272158c83191d5182132ae87982b5055a063c6d28f971bc636da671c7830f26141c3958ea919c63cec65591789b8b404c15e87930f060f3c8798f2d057e3ca42b19079045647bc6e28dc908d2477c89c8ecf0f161e5465f917921f632ac9138ce30e5644dc60086bf0b36164c800902ca44f43cc67a92271e463bb264bcb510f3a325c71a9154a027404c3cd877721e6158c78d9092a027404c08c8786a027404c3c191e5210e1e2c8ef910b0eee1e0c80991e5210e1e2c8ef910b0eda1e7473d8ec120ad442e0ce90f3091e3cb42b1910b20f634e43ca8f111db239243c9922d1ca1421e8799013091e1e0c796856323ca149427984ff0f12421c8738e7b023a47d2873c11d21cd421e879848f0f063cb42b185250a0a141c0ce9079046647bc6638dc50f26372423491f9210e1e5436690e321f644dc7318ce3222632ac3a790e922f1479687987831e5a44e48f791e4a027404c08c8786a027404c7748d770f161db43ce877723be39ec82b8ec1865e0cc43c5819d21e6052418e831b1d82369481e838b20dd35de6bb81190f0d35de3b6879d0eee067487987831e5a158c6bb84ff0ade1494067849709321e0402a80371dd646948ca8795023a35046f19060a32b43cc3c18f2d0ac613fc29284990ade465473d8db923a6457c35f91371ea619643a75195a1e61e0c79685630a4a125c3c0803700aa06748f78cc723be46546e484691b463a1a6bbc76d0f3a1ddc0ce90f30f063cb42b18789066639ec8188d77241608cc8f78cc71b8a477c0a4815302a21e4c6e4859308d247848fc87951dd6446c7318cbf21f636747a282711e9e416c8708f6b1b9e468a774cee902321e1a774cee9202643cc3c18563199a32b43c591df20f61e546008f6b1bc60474703879d20ba3e6c6488792995b33347749013033a43cc3c18f2d0ac613fc2b78cad0a4a41ec24384990f2a3004793872b1b7e339c6e186f50a7a471438e4ccd9dd2404c0ce90f30f06158c3c48ccd0f1604a48ef907b0f2a30047b58ded1bc636a478d8119023a384c79f91531d8603f47a087932202488a6f6cf6b0f16067487980cf090e125c24c878100aa00dc6f68eeb06360d246d28d7b1a0243fa666c7891dd2404c0ce90f30f063cb42b18cad20f61e546008e4d0f3a0ccc1b08149063a054c66685250a7e378c08e8d44999b43cc2b18c011ed6067424b8781006e309e6f18da9023a384c73e8d99184e) (q (ReplayFast.packedGroup 6 0x415c770903103161e2a818cf2922b2475481883610d523b9a770c78320261e142348de320c1348619990309d533aa469050238f06404c3c2846920463b848c050579e52404c3c1878508d239cc8ac90571a52101c0aa4ecba2b23acc8ea8ecb02b139ce3c190130f0a11a48ac80cf017e1e1c0658781080a0f046f18e731b6e415a75ec4f91d79415e8f7901b0e22415a64dc4531d0a406c64d8ca718d9411e3c2865f208d4566809878522b241e411987830f26352c3c080cb1a8a45643c1907920261e1411987931a961e041a38d031f161db43ce8d3f063a0c6c85b90771a52057c8b58de6a0ef47bc08c8786a16f404c3c291590f06340c20391ef216d45667c5831b1a8a1ddc3b6879d22b241dc1b88ce502621f8c6818d3f20261e142b4831d1b4a02e48e887950cbe346c8bd90231a52385c6f1811d082e418470a854320dd474618d8d450ef21ddc3b6879d22b23e2c83b837119ca02e46d281310fc6340c8e88d3f20261e142b4831d03ee0b7c6f18ff9206a2fb4700906f1e1a04742b790609ff30b7c0fb879d0fc63fe48b390669ff30e1c1828e7aa0ef41dc6a287790eee1db43ce91591a0647447c58d3f20261e142b4831d063636947fc8de321e643ac0c38445207e02e48bd879505be3ef40fb8bec9f7b3ef40df906097db3b1c81a8bed1c0241aa8bdc7850cbe346c8125035823240d4794917b1cf540fe83b8d450eee1db43ce91591a06404c3c285690636339481f82d304f245a283bcd450eee1db43ce91591f160c6c83b879503ee0b7c8f98ce506e245a28f9cd4520ee1e543bd81f7063a1db43ce82871d8e47cc3bb91591ff23e2c18d8da520261e147fb8d0323a234fc2b491bb01723b240a9917d06661e0c73d91cf1af233128bec7850f1245f42038782a2fb1494829917d00f63822764c78502be1e0c6948ec9239e408c3c0911d198941de6a287770eda1e748ac8f8b0636404c3c28ff71a0634fc2b490770172346c8118d291c2e101c3c15077a0ee35143bb876d0f3a45647fc90130f0a3fdc68191d11f1634fc18e831b1c4633941b882d32322403c8b4cd031a8a1db43bc90130f0a15a47329168a01f1e243ce83711d8e45646d290130f0a15a40ff81fb0f26403c06591e30f02324c8a28e670b5a32e47c291350ade15147e484bf1945403e1b890130f0a15a468d902500f639940c350779a8a1ddc3b6879d22b2340c7c58d3f20261e142b4831b20ee33941b8903ea0ef1e147fb80b91a36408c69490771c2d346e68d83e7198940fe3ce8e23207d3fe66818f8b1a8a1db43ce90130f0a15a418e831b026204cc7118ce51d8e0dc481fce65207d340e809878508d21e0a704ce0920dd44d605f80b90f0e44d48148ce50956340c7fc51d1a0261e148e884690f0547466f191d11f1635143bd876d0f3a1ddc69f90130f0a15a418e831b1cca403c7638eef185a366481f9061068e0c1c0df8286a01f404c3c285691cca403c6f18d450eee1db43ce91d123da1e0c0678f8b1a7e0c6c6078133240a47bc8ac8e7b06661e246258dbd023a3d42625c4911896014c3c04dbd998a369468d906f00f63a4a616c79d23da3b1c7778ce11b3240fc7de8347060e388c1478c2d1b79403e08c8786a3a3378c6a282bd0f261e0c15f8787079e0d14794876d1a7e404c3c28569063a0c6c08e90611d663b2c8e8900f20363e7431887891e9e1e243ce91eb1cf93e2e18b8d451f160c3c6f18345069e1e2c3bd876d0f3a404c3c28569063a0c6c8dd91630f2a3a947b5878308d204748308f511d961e2478690591cf93dae80987850ad239942348782a2c70c5c6a28f8b060a0afc15e8345069e3ca43c5876d0eee404c3c28569063a46ec8b18e6508d21e0a8b1d0130f0a15a432f8de30f261e1c3ce916320ce3dac763874f0f060f3c67a8fa9200d33d667a879320261e142b484691daa0f3c72091c69f1735143bc87770eda34fc80987850ad20c7418d8de31f160d1c83c82330f061e4c2348e651a961e0485d8119023a1e1c83091ef1d96483285dc79d017a388c85d8e189f17378c6a287770f16404c3c285691cf647547c5811d20c13e2e809878508d21e0a76ac7850cba10248114e418f0a194c7204d218f0611a46904ecb9d961e748f587890ade3b526f3c1331bcd351608e8d449fef444c32b865f1fee1e52884d1090f15351680987851a8a15a46f18d90a3d704ac8f54d45a0261e1423487829a7f378c69f834720261e143c184691a8a1e7409f8569063a062c0ca878b1ea21e247c591ff1e7239f27c5c1190f0d34fe3c18d3f0f260af46f18c9583160654849878a9a7f1e0c69f8de3031606543c590931e520afc3c383cf1f5134fe3c18de31a7e062c3c54d3fa3760c5c80987850ad234fc23487950cbe32547c5874f226e3aa46f29179032a424a8bcd0130f0a11a432f85691e520afc15e8787079e45e42de85c3032a41842b985710a823db48124f8ba3760c5c80987850ad234fc7c584690f2a35143ce813f06361b247f481951ea23ec43c48c9921260afc3c383cf1e72467c8165093a0261e142b484691f6239ec3bb909299333ca434a8e7a9f171e5432f8f8b03161e2a64ac785192a32641fd91b69bff10642108de49f171afc7c54e0181b238043c34d3f9a7e062c0ca878b1bc63d443c14d3f8f0634fc0dc8eb31bc6) (ReplayFast.packedGroup 5 0x8e878d20ae43943c15057a0ae1ddc3cd50e5a1ca404c6f1811d1c25404e3c29013023a1e32872d0e5202615a43c25057a0261e142b4905702321e1a82bc78320261e142349057023a3af282bd0571ce61e0c809878522b2317c8f78d290a3e3b4c6f191d49da7065476951d59ce61e0c809878508d245648ea8eb11b22418486982310f3a1ddc3c48ecb056a34828f7cc5f023a1e0c809878508d247bc6f191d58f06404c3c2846922b23644830877723aa3eaa62fd0571ce645643c5818b18be04c40748f6518761e0c809878508d21e5416f908f2046444c7278c9b1d253d960c58d290a3e3d9261dcc3b1872404c3c2865f1819317e08e878320261e1462f87771bc6384a62fc78320261e1462f8de31c25317e3c190130f0a11a43b6877b0f3a317c3c0840523de411c3ca82df1d4a388c6f08fcf0f253a960fb8ea505be1e2c0c58e730f06404c3c2846922b20ad46fd90330626074c7328331070e0e44670828f0266444c8848e6698bf1db43ce8bab0f16317c0c58e730f06404c3c2846922b242ac3c983cf237e378467f82b505b642cc71481db0f2a16bc6908de30eda1e7453d8a4d0f16415c739878320261e14234915920c243cc6768ec7176933b680987850f261e0c234879519da197c5708993079e2aec3bd876d123623cc3c48a231e563cbc2bc857b1b1e359491289bb1fe235b44c28e45133a3f9c4db8d81143a37dc7ec8fd51a2640b488c8a0b142e38e471f9207192e38ec7bc8fef14263d246bf89c31ede42241f390f5081240946748e151201446634c87950cbe1e0c1e7851f0a424464742901b1bfe1afc7994ec78f3a1e2c1b38ec7070940b63ca865f205a3ea425984b11d6a3fa479290390bfa3db26f0d15920261e143c184691ce61e2c0c583cf237e1e7482b8e231bc23ca4861837123221e246f1906123b63e726f0c79d1c461e2c0c58e730f06404c3c284691bc207dc3ca865f1cf60cbc1998da519ca346c3c4837118d239948368e271d5139ee73d8275194942ae15e81fb2156388c65950579ce61e0c809878508d2456482b8cc7079e0f043c9878121be047415e81fb1a5e39743ca81cd039e197c6f18eb11b2241843ce87771d6632548498c610f1643ac8488c0da0261e140c58d1b0262408a763c78b0f0a444c1288ec7181a014c09981572212101c8294ec784a2091c3ce8ec71eae338282bc11d20261e1482b8e730f0611a48ac8ed323de378c6c88db70eee41c28dfc783057e46fc769901aa0af062c3c58de320ae1e0c809878508d2456475890611b6e40a426790d30f3a47543c4836101ba08c48ff8e4aa0af))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000010000000000000100020002000000000122200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000010000000000000100020002000000000122200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000010000000000000100020002000000000122200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 49, 53, 56, 97, 113, 128, 184, 253] 0x2000000000000000010000000000000100020002000000000122200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
