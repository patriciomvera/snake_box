import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1d638c35863)) (.fork (leaf 0xf21dc34859) (leaf 0x2b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xff5f725e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xd65a5246)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x130e5a27a)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11d80a)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11762726c)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0xeadce252)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1576a7290)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0xb355f2bc)) (leaf 0x1fe1fc3b85f)) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x10ae0e41a)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xdf5b736c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x141e7c284)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xcb58f240)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x126645274)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xf55e33c4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x1736df2a0)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 63 [59, 47, 127] (by decide))⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023e4608b9)) (leaf 0x1f61fc3d83b)) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x105e04262)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdb5af24a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x136e6627e)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc3d802fe)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11ee3646a)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf0dda256)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1656c3298)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb85692d0)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110e1a268)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1288a0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd1d9c336)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12be50278)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12e82c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x108175) (leaf 0x1816fb2a8)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 61 [63, 29, 125] (by decide))⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 51 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 2 3 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822e450899)) (leaf 0x3e0400790ec1d034038)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x102dfe260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd8daa352)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x133e6027c)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc157b2f4)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b62f26e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xeddd4254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x15e6b5294)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xb5d642c6)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10d613424)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x12789e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x144858)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xced96242)) (leaf 0x11719b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12964b276)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf7de825a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x17a6ed2a4)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(low h 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 11 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 4 7 (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 1 5 (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 12 1 5 (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 20 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x119802)) (leaf 0x1fa1f43a83d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x108e0a412)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xdd5b324a)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xc7d8830e)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12263d272)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xf35df258)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x16c6d129c)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbb56f238)) (leaf 0x18e29c47887)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11462126a)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe7dc8250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x15369f28e)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xd45a1246)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12de544a6)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xfc5f125c)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1887092ac)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 62 [58, 30, 126] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 3 2 (by decide))⟩,(up h 67 [71, 83, 99] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1722a44c889)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1308b0)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd7da8248)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13e84c)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbf57723a)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13783e)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xec5d1254)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15aeae55a)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb4561234)) (leaf 0x1fe1fc3783f)) (.fork (.fork (leaf 0x18210418821) (leaf 0x10c611420)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe05b9370)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1438d6)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xccd92242)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13b8c6)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x176ee62a2)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 1 2 (by decide))⟩,(up h 63 [55, 31, 127] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 8 2 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3b46e8cd)) (leaf 0x104a07)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x132834)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdc5b124a)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x140850)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc5d84306)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11fe3846e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf1ddc256)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x168eca29a)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba56d2d8)) (leaf 0x11e22443883)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1358ba)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xe65c5250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x15069928c)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd2d9e33a)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12ce524a2)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfb5ef25c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1558fa)) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 6 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 2 7 (by decide))⟩,(up h 67 [68, 65, 71] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1f23a45c8a9)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x10313d) (leaf 0x1318b2)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd9dac356)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x134e6227c)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc257d23c)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1388c0)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x12b8a6)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc296)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11b886)) (leaf 0x3043085109211421841802)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x10e615428)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xe35bf24e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x149e8c288)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd0599244)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12a64d276)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf8dea25a)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x17def42a6)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(bitC h 29 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 11 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 5 2 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 65 [67, 69, 73, 81, 97, 1] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 9 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb155b2b4)) (leaf 0x1fe1fc3d877)) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x109e0c416)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xde5b524c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13ee764ea)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xc958b240)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a8c4)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf45e13c0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x16fed829e)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbc5712e0)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x11562326a)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xe8dca252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1546a1540)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd55a3246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12fe5827a)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x10c177) (leaf 0x18c7112ae)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 0 3 (by decide))⟩,(up h 63 [61, 59, 127] (by decide))⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 7 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15a29446885)) (.fork (leaf 0x1f21e43a869) (leaf 0x2b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1005f925e)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x124898)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13165b27a)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbe57523a)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11862926c)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x12a824)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x157ea8290)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x11a884)) (leaf 0xfe1bc2f83f)) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1338b6)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdfdb836e)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x142e7e284)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x121812)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x126e4648a)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf5de43c6)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x173ee05be)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 22 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 63 [55, 47, 31] (by decide))⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 33 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1a2334648c5)) (leaf 0x10117b)) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x106e06262)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xdbdb024a)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x137e6827e)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc4581300)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f63746c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf15db256)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x14d86a)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xb956b2d4)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x111e1c268)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xe5dc4250)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xd259d338)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x12c6514a0)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfadee25c)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x181efc5f6)) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(bitC h 60 0 0 (by decide))⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 2 5 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1722dc548a7)) (leaf 0xfe1f43d86b)) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x103e00260)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd95ab354)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13466127c)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11e88c)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x11c63126e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xeedd63aa)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x14b866)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb6d662ca)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x10de14426)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe25bd24e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x148e8a288)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x122814)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x129e4c276)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf85e925a)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x153876)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 61 [62, 63, 53] (by decide))⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 1 7 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb0559232)) (leaf 0xfe1ec3b86f)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10960b414)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12681c)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13be704de)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x120810)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12363f272)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xf3de03be)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x14f86e)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbbd702de)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x114e2226a)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x129822)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x153ea053e)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd4da2246)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13d8ca)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xfcdf225c)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x15787e)) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 0 1 (by decide))⟩,(up h 63 [61, 59, 55] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1da3345688d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x101dfc260)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd85a9350)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13365f27c)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc057923a)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a62d26e)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xecdd23a2)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14a864)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb4d622c2)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10ce12422)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe0dba372)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xda19431825) (leaf 0x145e84286)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xcdd94242)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128e4a276)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf75e725a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x152874)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 4 5 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 17 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 1 3 (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023f47c8f5)) (leaf 0x1fa1f43d83d)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x108609264)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdcdb224a)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc6d8630a)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xb215429845) (leaf 0x12163b272)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf25dd3b8)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14e86c)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11c888)) (leaf 0x18e23c44887)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x113e2026a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe75c7250)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x14785e)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x123896)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12d6534a4)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xfbdf025c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1857032aa)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 62 [61, 30, 126] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 6 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 67 [68, 71, 99] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x17e2ec5b8b3)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x105603262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x12589a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13f84e)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc357f2fc)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x11e635270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xf05d9256)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x14c868)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb7d68236)) (leaf 0x12a23442805)) (.fork (.fork (leaf 0xca13422805) (leaf 0x10fe18268)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xe45c124e)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1458da)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd159b244)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13c848)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf95eb25a)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x154878)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 2 2 (by decide))⟩,(up h 66 [70, 74, 2] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 20 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb255d2b8)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0x10ca17) (leaf 0x10a60d418)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xdedb636a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x142854)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xca58d240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x125643274)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xf4de23c2)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x1706d95b0)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xbd5732e4)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1368bc)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xe9dcc252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1488e0)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd5da4246)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13065927a)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfe5f525e)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x158880)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 5 (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 13 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x19231444885)) (.fork (leaf 0xf21d434859) (leaf 0x2b5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xffdf825e)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xd65a5348)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x130e5a4b2)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x11d88a)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x117e2826c)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xeb5cf252)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1576a754c)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11a804)) (leaf 0x1fe1fc3b83f)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x133836)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xdfdb824c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x14267d284)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xcbd90240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x126e46274)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf5de4258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x173ee02a0)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 22 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 63 [59, 31, 127] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 7 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3ec5f8bb)) (leaf 0x2f43e83e07b0e41a82d03a)) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x106605262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdb5af35c)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13766727e)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc458123c)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11f637270)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf0dda3b2)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x165ec4298)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xb8d6a2d2)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x109145) (leaf 0x11161b268)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe55c3250)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xd259d244)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12c651278)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfa5ed25c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x10c175) (leaf 0x181efc2a8)) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(low h 61 [62, 57, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 12 3 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 51 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 2 4 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 15 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 9 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1622b4548a5)) (leaf 0x2003c8760e81a02c038)) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x1035ff260)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd95ab248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x133e604be)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11e80c)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11be3026e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xee5d5254)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x15eeb6294)) (leaf 0x70060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xb65652c8)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10de14266)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe1dbc24e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1448d8)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xcf597242)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12964b494)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf7de83ce)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x17aeee2a4)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(low h 60 [59, 58, 64, 52, 44, 28] (by decide))⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 1 6 (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 14 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x119882)) (leaf 0x2003e87a0e81b02e03c)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10960b264)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xdd5b3364)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13be70280)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc8589310)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x122e3e272)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xf3de0258)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x16ced229c)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbbd70238)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x114621440)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xe7dc838e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x153ea028e)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd45a1340)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13d84a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfc5f13e0)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x188f0a2ac)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 3 3 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x2bd))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1015fb260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd85a9248)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13e8cc)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbfd7823a)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1378be)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xecdd2254)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x15b6af55c)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb45612c0)) (leaf 0x1fe1fc2f83f)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10ce12266)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe0dba24c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x145683286)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xcd593242)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128649276)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf6de625a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1776e72a2)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 23 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 4 4 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 1 2 (by decide))⟩,(up h 63 [47, 31, 127] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023f4708dd)) (leaf 0x1fa1f43d875)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1328b4)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xdc5b1360)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1408d0)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc6585308)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x139842)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf1ddc3b6)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1696cb29a)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x11c808)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11361f26a)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xe6dc6250)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x150e9a28c)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x123816)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12d653278)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x184f022aa)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 62 [61, 58, 126] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 6 3 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 18 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1722dc5a8b3)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x10813d) (leaf 0x104e02262)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12581a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x134e624c2)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc2d7e23c)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xe218428849) (leaf 0x11de34270)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xefdd8256)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1626bd296)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb7567236)) (leaf 0x10f183)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x134838)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xe3dc024e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14585a)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xd0d9a244)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12a64d498)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf8dea3d2)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x17e6f52a6)) (leaf 0x820f41081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 5 3 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 18 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 2 1 (by decide))⟩,(bitC h 0 1 1 (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb1d5c2b6)) (leaf 0xfe1ec3783f)) (.fork (.fork (leaf 0x10113f) (leaf 0x10a60d264)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xdedb624c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13f6774ec)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc9d8c240)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124e42274)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf4de2258)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x1706d929e)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbcd722e2)) (leaf 0x1922a448889)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x115623444)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe95cb252)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x148860)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd55a3344)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12fe584ae)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfddf425e)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x18c711620)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 63 [61, 55, 31] (by decide))⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 22 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19a31446885)) (.fork (leaf 0x1f21e43a859) (leaf 0x2b9))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x130830)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xd75a7248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13165b4b4)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbed7623a)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x118e2a26c)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x12a8a4)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x157ea854e)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb3d60234)) (leaf 0x1fe1fc3785f)) (.fork (.fork (leaf 0x1821041e821) (leaf 0x10c611266)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe05b924c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x143856)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x121892)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13b846)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12d82a)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x151872)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 36 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 1 1 (by decide))⟩,(up h 63 [55, 47, 127] (by decide))⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c2364688c9)) (leaf 0x102a03)) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdbdb035e)) (leaf 0x1722a4538a5)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x13866927e)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc4d82302)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11fe38270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf15db3b4)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x14d8ea)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb9d6c2d6)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13583a)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe5dc4386)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd2d9e244)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12ce52278)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfadee3da)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x15587a)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [83, 82, 92] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 2 6 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 9 7 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822e4588a9)) (leaf 0x1f61fc3e87b)) (.fork (.fork (leaf 0x10213d) (leaf 0x131832)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd9dac248)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1346614c0)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc1d7c23c)) (leaf 0x15e23c4580f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x138840)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12b826)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14b8e6)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11b806)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10e615266)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x122894)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x129e4c496)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf85e93d0)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1538f6)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 61 [62, 63, 125] (by decide))⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 5 1 (by decide))⟩,(up h 71 [69, 87, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb0d5a2b2)) (leaf 0xfe1ec3b83f)) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x109e0c264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x12689c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13e6754e8)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x120890)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xea15429845) (leaf 0x13a844)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x14f8ee)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbc571238)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x114e22442)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1298a2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1546a128e)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd4da2342)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12f65727a)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12f82e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1578fe)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 0 2 (by decide))⟩,(up h 63 [61, 59, 31] (by decide))⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 3 4 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 10 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1722d44c895)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1025fd260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd8daa248)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13365f4bc)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc0d7a2f2)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11ae2e26e)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xed5d3254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x14a8e4)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xb55632c4)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10d613266)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12781e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x146685286)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xce595242)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x128e4a492)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1528f4)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(finish h)⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(prev h 1 4 (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 5 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x2023fc7e8fb)) (leaf 0x1fa1f43a86d)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x108e0a264)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xdcdb2362)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc758730c)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x121e3c272)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14e8ec)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbad6e238)) (leaf 0x14e23c43883)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x113e2043e)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe75c738c)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1478de)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd3da0246)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12de54278)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xfbdf03de)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15687c)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 62 [58, 54, 126] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 3 1 (by decide))⟩,(up h 67 [65, 71, 83] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822fc5c8b7)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x105603404)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdadae24a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13f8ce)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc3d8023c)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xe218428811) (leaf 0x11ee36270)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf05d93b0)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14c8e8)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0xb8569236)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x110619268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x128820)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14c69128a)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd1d9c244)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13c8c8)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf95eb3d4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x102175) (leaf 0x1548f8)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 5 5 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 31 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 18 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(inc h 2 3 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xb2d5e2ba)) (leaf 0xfe1dc3783f)) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x10ae0e264)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0xdf5b724c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1428d4)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xcad8e240)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x125e44274)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf55e3258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x1508f0)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xbdd742e6)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x116e2626c)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xea5cd252)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x156ea6290)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd5da4346)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1306594b0)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfedf625e)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x18ff182b0)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(prev h 0 6 (by decide))⟩,(up h 63 [59, 55, 31] (by decide))⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 3 7 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x257c49a87dd126d365e6c28d891836360c4b0895f125a24bc48d891d121e23ec6c7889b115a22f446688dd11aa235c07584d30efd363e48e891b12c2257c449889501da13543bf4d939aba364c4ae4d5d929e35744a84d939b2636346c8894b129a24d449b8d8f11be23fc60a892d1b2b246c3ec891c982b30544894d8f926e24d446a87cf11ad36466c68d9111c936366c68d83119d36366c68c1b117d36366c48d8d115d364e6c28d929b1336146c4889c9b0b36146c388889b0b36146ab8d8110e621d4435886d10ba212442187ad1089364e6c98d891b1a36446c18c1b126630544898931123a246c44e88af117e233c47288ff11be238446a88d7119a22f4456889b1126225407784d90efd30566c88d851b0e36246c68c1b1b06336c60a8d8b11c621cc47e8889122a227447c88af11be22fc4674d919b22360c4684d919b22306c4604d919b1a36444584d8d9b1236344504d899b12361c4454d899b0a362443c4d859aae361442f4d5790ae355c42c4d8b9b1624126c9cd931b06306c6c88d8d1b0e362448b8919120a336c47e8c1511c6234446088b11142222c43b8d8b90d61edc4364c15920a23543e588d699b7241447587d111d9364e6c98d8d1b22360c60d8d871b0a240448188eb11da336c44588a11162230446888e311ca235446788bf115e22744448c1510be21cc05b886a982b215c60a885899b736246c2887710f221b442f8cdb10b1364e6c98d83183636446c68d871b1236146c088e711d2235446888c11162227c4508893111621dc43c886b10c2005c42188489b1b361c6c6888c9b0f22046ac88829b27360c6c988d29b0723146b188c69b27306c6c988c2983722d46ad88b69b2736446c988b29b2336446c688a3114a224c44688811836220a6c9cd931b22229a6c9cd931b0622426c9cd931b0e21fa6c9cd931b1621a26c9cd931b1e21526c9cc0d181621026c8cd831b1a223a6c1cd871b0621f26c3cd8b1b0e219a6c5cd8f1b16214a6c7cc0b181220fa6c6cd831b1221ea6c1cd871b0621926c3cd8b1b0e21426c5cc09180e20f26c4cd831b0a218a6c1cd871b06213a6c3cc07180a20ea6c2cd831b0221326c1cc05180620e26c0cc03180220da6becd7d179535fe5e48d7d8f2a2f1a6b9cd73156935ee6b98ab29af335cc5584d779ae62aba6bacaad1ae71e2c5554d71801220040054d6f80121ffc0054d6d80121ff40054d6b800a1fec0034d69800a1fe40034d67800a1fdc0034d6580121f7c0054d63800a1f1c0034d6180021f0c0014d5f80021f040014d5d80021efc0014d5b80021ef40014d5980021ee40014d5780021ecc0014d558f2e1e343d34d538f2a1e2c3d24d518f1a1e5c3d14d4f8f161e543d04d4d8da2002a6a5c6cf00153526366800a9a8f1abc0054d458d5a002a6a1c6ab00153506354800a9a7f1a9c0054d3d8d4a002a69dc6a3001534e6350800a9a6f1a740054d358d36002a699c699001534c634b800a9a5f002c34a80089a5b002c34980089a57002c34880089a53002c34780089a4f002c34680089a4b002c34580089a4719040034d218c7e001a68fc63d000d347631280069a37188c0034d198c42001a68bc61f000d345630e80069a27186c0034d11800e18640024d0f8c1e000a686c60d0005342e30580029a13157c0014d078aba000a682c55b0005340e27c800a9a0313dc0054cff89ea002a67ec4f3001533ee273800299f312a40034cf7894e001a67ac4a5000d33ce251800699e312840034cef893e001a676c49d000d33ae24d800699d3000c24c800099cf000c24b800099cb120c0014ce38902000a670c4710005337e237800299bb11b40014cdb88d6000a66cc4690005335e1c2800899ab0e0c0044cd387020022668c37f0011333e1be8008999b0dec0044ccb86f20022664c3770011331e1ba8008998b0d8c0044cc386c20022660c35f001132fe1ae8008997b0d6c0044cbb86b2002265cc357001132de1a98008996b0d440044cb3869e0022658c34d001132be1a58008995b0d240044cab80120d1c0054ca980120d140054ca780120d0c0054ca580120d040054ca380120cfc0054ca185ee001264fc2f500093276179800499370bc40024c9985de001264bc2ed00093256175800499270ba40024c9185ce0012647c2c700093236162800499170b0c0024c8985820012643c2bf0009321615e800499070aec0024c81856e001263fc2b5000931f6159800498f70ac40024c79855e001263bc2ad000931d6155800498e70014154800698e30014153800698df0014152800698db0014151800698d70a2c0004c6985120002633c287000131960c8800098c7063c0004c61831a000262fc18b000131760c4800098b7061c0004c59825a002262bc12b00113156094800898a7049c0044c51824a0022627c1230011313609080089897047c0044c4982120002623c1070001311608280009887040c0004c418202000261fc07d000930f603d8004987701e40024c3980ee001261bc075000930d60398004986701c40024c3180de0012617c06b000130b603480009857019c0004c29800201940014c278002018c0014c25800201840014c238002017c0014c21809a000260fc04b0001307602480009837011c0004c19808a000260bc043000130560168000982700ac0004c118052) (ReplayFast.packedGroup 6 0x1b2c3c74f3f85ae00e40644f3d88be1df279dc79b1dba3cd279ccd871b393cde3cc82db081d3cd63b1879a9e670b541984f31956e17a455c4f2f833e3712796cc871da93cae02d809b1d813ca63b2879a9e4f1d7c3cd4f259d823c8e04d877c9e131dfc04380d701f13c3e7878f089e431e4414087af05093c7e2df85c30f0e067c3c24e1f871e0e4470f85509e3b0c6418e8d4e9e37073c3c14ee782363c1c72f8ee70152032a78cc783010a383a78bc0d501ba353a78ac6110d661bf2789c14b028a354a773ced701921f147734f1187d2102a787c22f0b821e1a786c3090f253c2e11482350f123c262e287849e0f028404180d09e0b1e24112824c9e071e0c6d085889e031e2408b820b04953bfe17c831906753bf60738e691a9d3bee2e385c30f0a05140d58e6e98331e4413e8c1905093be60a381490f393bde25885770b113bd63bf80f50f9203da779c77d08ce200c2304edd9dba1c6c3c24ef18efe016c07a4eef84fa1e42776c2db0f313bae0aa8d529dd313943bf4ee7812a353a772c73308421e6a771c3370f253b8613f87909dbf0b6c3c94edd9c4a0fc43cc4edb81fa1dfa76cc7851daa15e40d787869daf032c3d580ce9dab07943c24ed388161e62768c4ff0f0130ce3c28c3318620792767c78109fe1542766c1fd0f0d3b2e37287809d931e4412d827c9d8f095413e4ec58f3608941f48e0c9d8718ac3148d509d8303cc3bf4ebf811e02046a74ebd9a5a34941d48eb10f353aee112821d044e1e6c3c387310ec53ae63cd87310b7e1dbc3b14eb785b60b7c17287930f1e18542fd4eb58f261a2432686631aa13ace0f187849d631bd437b8d549c5f144c7174eaf890a121c3cf4ead8f02124c755c6e50aa13aa60ce856304953a9e3be848d0bc2117a752c221049d3a8e37886ed1aa93a8614983c49d3f15042dc4e9d8c723a6e171878e9d3307843c24e978efa1ebc012877c9d1b3a345a54e8b9d162e6274ace8d16993a4e7468b4e9d233a2c5cd4e8f8c8a1dfa746cb471ad22d22745cb951ade2e5a744c785044a0782722c5411c8939ee3c282251cf535ae6b58b5e9d0f35ac5b04e859ad62d8a741c32d088a0f22740cb6d06422dba73fcbb507522eda73ec5bd0b7e17043c2879b1cf70fa40f04cad878a0f246568e729cf307243c14e779ada0d5273acca11a9d39ce1ce83951aa539c62db87869cdf07a43c24e6d8f0215442ac8d4b1c8939ae3c183d10391392e3cd844d1c960e746a94e69898603a43c34e67879a1f8c1e44e658f260a5419a4e63899213346a84e618f0215442ac8d4b0dc6355272fc2d10596353a72ec79b190632142284e5b8a3a054c3c24e599ab2003c0274e578c86192c6a84e558f06067c6e24d6b96b635ac5ae4e5387b2394638587829c9f08941294e4d8f12046c1254e4b889a33342284e498cca3542684c79b0ec61d846848d0f0f3d391e3b0879a9c8b14ec6aa4e438c6e18ec3c7829b0661390602b80510f3931fe6188e3b18fe0cc271fccc11aa538f601b84790ef938ee60a8331191a32446a74e398dce0e4c3c84e37999633441e54e35866e1fcc60a4e3387961fd41e34e318cbe3542717c51b1aa938b6046877e9c571e240cb811b049a1fa41254e298c8a1e4a713c61705421e4a712c7150e261e141fa879a9c4702340e44e2186120c143bf8e1f89261e4270ec3d107b21d5a70dc6890f25386628184fb1aa9385e20b873b0f353856229879a9c2735bc6a94e11859e0b246a74e0f839a1e0a706c4510f35382e5ff8c0e9b4b36945934e099b4a2c92703cda5164538166d28b209abf357c5024e039abe280a700cd5f140137fe6af89fe9bfb357c4fe4dfb9abe27ea6c9cd931329363e6c789809bf3363c4bf4df79b1e25f26facd8f12f537ce6c789789abb35744ad4df19aba25626f7cd5d12ad37b66ae89549bd735744a94d919b2225226f4cd91128d36366c6892a9bcf36344944d899b1223da6f2cd8911e9368e6d188da9bc7368c46c4d839b06232a6f0cd831191306e60d88ba9bbf306c45c4d859b0a22aa6cecd9d113137766ce88969b0f361c4434ddb9b0e22126abcd5710b937666ab885a9b0336044254dd79b0221226eacc011069374e3c686029ba31e3422c4dcf8f2a108a6e6c79507ed372e3ca83dc9b931e2c1304dc78f2a06c26e2c1d10f05370e013877c9b7f15c46df8dc187d21e126dfc5710af236f60f387849b77144428c8d549b731e24105824e9b6f0cc464183349b6b02a404682cd019d36ce37083711b6314dc6d7c5170a4235526d6c25504cd36ae3818705039936a61cd83a31aa5369e3c1808d0399369658e8d61163d357e4fb8d5f13f1305619987929b2336344978d911829367e05580ad0f0a353c25c8d671aa136366c48d8d1b3d36466c68d9111fd36266d18d8911b936366c48d8d11c1368e46a88d71b4302443bf84b5012e1df26cfc8fb121e244466d88f49b1336246c188cc9b13362460d88bc9b1336146c488ac9b0b36746c2889a9b3b224c44a8d979b2e1dfc24a87809b2f01743be84910f01364e6c78d931305363e4ba8d6512ed364e6c98d911b1a25c44af8d9b1b1e244c47e88ff11d6237c05a88d49b1f35746c98d851b12306c6c68d8312e2366c4b9895b1b32251c4968d8f113622b46cb88bd119a23826cdc96112be1f544824d9992c2)) (q (ReplayFast.packedGroup 6 0x3dee7bd8e8a9f932e2c7e44f7b97123dea7e7cfcf1f953f467e88fcc9eff3dfc7be4fcf9f9e3a127e8cfd11d0d3dfe7bf8d6a9f9f3f3c5ac4fd19fa22d5a7bfcf7f16a93f3e7e78e929fa33f4474a4f7f9efe3a327e7cb3b1f9d3f4659c8fd09eff2cdc7bf4fd79fae3f027eccfd91fa53f6e7ed8fd49fd33fa47f34feb9fd63e026afcd5f1f85380e7018fe29c0338047f24dff9bfe3fc26fecdfd1fe53e0e7c189e31bf537ce4b18df29bd724e46f54d859b0a368a6efcddf1bc536166c28d829bbf377c6f04d859b0a306a6efcddf115237744378dda9bb337646ea88469dcb3b947ba507585b241ce7d3878e9d6b2fec5fe8e0a9b671b546d94fad83ae3eb27d7c50d1f5d38a67148eb49c7738ec3c94e439c861e4a783c47d1e0d3d7e2498f5e9e8b359c7a24f2589263c927ccc2031f313dbe7b787829f4711f47d14ef79dee1e0a767c19d1d9d3bfe77f8792a0e316943c44c7f98fe1e4a837c4090f31366e6cd877e99b7336c3bf4edd8e663b72836c1cd0f053a5e74b8dc2a0d7358c03f4d619ac20a326accd59009d41a61008786a0cf07e43c35065889a1e6a831c5bb0f0d41862ab8780a0bf154c3c0505d8aaa1e0282dc5dd0f1141662d98786a0af16d43c3505588121e62829c0230ef941463958798a09f16e43c34dcd9c4a3732826cd630955367e0518d9ea09735a431350498bfa1e3a823c44f0f3541160fd8786a08711543cd50418c021e3a81fcd6d0d3d40f60e587829ab7356c036503b849a1e2281cc2510f1140de2068798a06b10443cc503384961e22818c24f0f1140be19d8792a05b15643c0502b88ce1df2814c4650ef936de6db8792a04f03dc3bf50258b121e0a811c0f90efd408607d877ea03f0a043c8501d86621e4a80dcd67057140661428790a02f0ce43c9501585061e42809c0f50efd4046010877ca01f17ec3c7500d8bfe1e3a7cbc5f90f1d35366a68f96a01706942be878499ff1e1c67e8cff0b7140263bf83111de9401e0499005806a032266fc6150df9385e7728e170f0d336666c8cdf0a6d400e36186bb1aa93c1e71e84771e0e1df2800c0a10152353a6d6c78f05be0a4c01a8dac9fff087411287870e621e6a7fecc91192e3c827fdc7990f360fa470a83b108213fe63cc8f5b87d23ea27cbcd411f2d38967128f5a9fef1e4c1828ff5852a0cc26abcd5710e13e0e7c18a0a9fe73e0c5064ff19f06283a7f7ca5b14b93fb652d8a5e9fd729f453f4fe994fa2a027c0cf8115193f9e7c08a8e9eff3dfc5a04f7d9efa2d9a7bdcf7b17213de67bc8ba09eef3ddc5d44f719ee22f427aacf5517b13dce7b98bea9fcb3e0c5084fe39f06284a7f0ca5b14c13f7e52d8a629fbb296c5324fdb94fa2a0a7ecca7d15093f5e53e8a869fab3e045484fd39f022a4a7e8cf7f16853f3e7bf8b449f9b3df45b44fcb9efa2daa7e4cf7b17253f1e7bc8ba29f8b3ddc5d54fc39f0628527e0cf8115293efe7b98bec9b1f363c4c94fbd9ee22f4a7ddcf5517b5364e6c989ac9f73151429e8d549f6f04bc09a8d529f6b0a5419e4fb3991e32140674e2587d638943cc4fb187560eb46a94faf8bca1b6434f4fad8f0e02a40ee8fab9e2e07f268cc4ff0f0134563cd8d151a321d827d4c40f0f313e9e31782dd0f253e963c18da7011a074c0674fa388ee11fc3be8fa1811603227cfc4090f313c963bf8d97091e3c927cecd411aa93e6e04c8d4e9f3308741284f9799fa35527cac79302360cc27c9cd4d1aa93b7676e84390ec933ce21b879b1f0a3cea677ccef1ce133c66788cf31ce13e463c08501091635727c7c10f1f1b02340644f8b9cd6313c7074f89897a13046a84f8788c61df27c2c2270b9e1e126f4c50509fe39e26c8c3350f25375e3c882fd1e42360613482710f39336e6498ca101f5366e6488c9b01f535762a887809b0f1e0429d85569b3b0cdc3c94f098efe3c2407c8d9981c2353a6c5cd8b1215364e6c98d8f9b1e36646c48da31b06306c6c28d9d1b0e355c438886b1aba25b44af8de5017623aa6cccd991b1a35744b68d9b121536666ae896f1be225b46cc89429b17362c66d8de51219362e6c58d5710e2361c6ce8d851836360c6d18cdb11e1355e6ab8d811baa20cc4188dd710861ea44224d5d9aba36446f3891d123637a449a87d9126d3e0e3c08a090ad2281a7c0cf810f0e3e0c3c48a8b04462a227c0cf810f362a2c2e68a889f072a2c7878a889f032a2c7858a889eff2cf46b38b3e9efb3df43c88f7f0c9e1e4a7becf7d0efe0c4c5b24f7f9efa1dfc1858b649efb19745b24f7b971a35b45c74f79973e3d045ce4f77974a35c45d34f7397ce2fa47b98f758e6e1e1a7b9cbe91dca2f9a7b8cbcd1ee21e647298bce9ee32f343828bce9eab2f545eb8f551eb73b743cd4f559eaa3d6c3cc4f6f833e07327b6cd531ce60d9c1e34f6b9ce638527b4cab70bc62ae27b3cac7159217dc2f6879e9ecb11cc3cf4f63814a029c3ce4ea99d52158c3c44f618f0e13242bb8e709ebf1dfc6cb848f1d82022c3be4f4d8f12065c7a64f5d8ae606bc3c24f5b97aa0fac5eb4f5997ee2fe27abc2050f0e15043c04f5597aa38945eb4f538f320b6c2054f5183fe1e1a7a7cc3d1a9d3d3612587889e971e0c0e48dc507b6068c6a74f499ac635427a3c3c919720f127a2c09f05713d0e4cb851d13313d061b883730f32) (q (ReplayFast.packedGroup 6 0x43ee7188e46a1f31e642d187810f121e0c8788e9d0efe40c408d86510f2543de40c90509d3b1e240878db8a1e343c43cc87891d3a1e6c112859b0f0943d614a8790a1e71b543708d549d3b1e643c48e9d0b361e1274ecf850f323ffc10e87570f0e194441486570dc21e4c3c882951f2a3a7416b878f0d924144387870d1f12391482b50f18f121e643bf810f011a408c76090330ad243c4112859b0f0943c63cc90f10b361e12878c79b1b2e1e647ff821d21e21e1c3c9875710521b843c8805b052a1df47ca85011d3a39b435c90ef8e1a4142878c79b1f0a1e647ff821d0eae1b84878881921dd43c63c3870f0e1a395c72284c920ad43be723867520a143b67c2879aa1d72bd41398af2a1d3179c7cb50e7895a12cc6a850e599163b52871cad315ce2c0c7f18b3120fe3fcc5c08d83165e3f0c57e8aff15ea2bcc5718273159a353c5648265158d319e5b68b6f06360c7c6a74c219dc23bbc6108c670f3943860d2819f20b1437e0d2819f1ce1360605380a51b0240027d8cbb71f622ed2774c77f1aa23e242568ee8a1bb0e7c1cb8d52a1b7033c3da80d0a1b337f451050d7956e095c55c50d581261df2869c56d0f0143463bf8f172045433e2df8f1f0f0e08bc6de50cd8a92151c6aa4e29852a0a6471450cb8f363c2c83250c993923ee44e34edd997e3b747588d529ebb285c7ae8a18a18f2edc6d48bb4a18b26640a689969c63198c71850c3816602bc6a74eeb9cb63baa758cd651d61430665f8d52a15341846c390a8a17f247406f891a99873b546618e6e9d8f3b1c3c850bd9e263a62815c77d1f0e201c81550bb8f021b5c2a0905ca1730d941b48d52a0df3d0483750b796da429c5b750b5976e3ac45da4eab891e3aaa859cd550aea42c629d904ea14f19cc85350af991e39ba856cbb70de62ed2855c43508763b52854c5411aa9429e3388d5098f731ec6a750a395ae2b4c83d90a2a14b3c7477150a395d62b9c5808afd1fc63f0c5988b2f20fe360c5c08ff2a143105420d879b213f16fc3c34f338f260a6c799509d87de3ea284dc2e10c661e626c2c29d0f1d3dc65708afa9eab2b8457b4df595762b2a6bacabb159d3fae7f58d749fdb28bc7f64f7d945e3df27c1cf8314393dde7bb89cc9ef326cc4e64fcb9366274a7e6c98b133937ce4c589a29bd737ac6f94ddf9bbe3f347e58f791f8f3f1c7bbcf771f8b3f146fa8f551ee13ebe35e8fae9c8718c47214f559b163d527cccf990f11355e6ab8d849bcb355c6f24d899aae3622841cd572105377e6ab8dde9f9b355c7e64fcb9aae3f2a7bccd571ef13f1e6ab8fc69eef355c7bb4fc59aae3f126facd571be93dc66ab8f709eab355c7aa4f399aae3ce26c5cd571b1542662e88604a12f1cf422d5095847a0fe2849c23d07c542461948262a11f0ca4020508d875e0612845c3af02b542262148218a10f10a40d95085884e10926c6c427047536266c48d8ca10736244924de59bca420a79ccf39124136166c28920a10736144934d8b9b0a362a7dfcfbf17e5368e6d18bf29afb2ef46be5081977635f26fdcbbd1bf537865dd8dfa9f933f245d94ff39fe62eca7e7cfcf1bc13fc67f88de0a0ff3f3c5bb507d9fe22dda6d2cb071b493f965838fe4a0f72c147f2507995b62bba83bcad915dd3dd656d8af09ae735cc5624fd79ae62b0a7f3cfe715853f767ee8fd69ad735ac7eb4fc19fba3f026eacd6b1f81376e5138a3e9bbb289c5204d5f93ba357a7dec9df1abd364e6c989c49be3364c4e14de79bce37c26c6cd8d1f793ce679c89089b0b36144844c1b97ea2fe26ecc8431bb1378e4228dd89f7721147dd4f7b9ef62ec27e8cfd11bc537867e88b789b073f445b94f7f9efe2dc26f1cf7f16e936166c288f09b1336146c44f399b0a3ce27dfcbe51f7d368e5f18fbe9ee72f847b94d7d978a35f26fdcbc31af935fe5e08d7e9f932e1c7e44ff3970a3f227e7cb351f9d3fc65998fce9b4b2c6c6d24fe596323692704cb171c113f8e58a8e089c0f2c4c7034fc39622381a702cb0f1c093e065868e049ae72aa46b94fe7954e35ca6bdcaa51af53f565518d7a9af32a846bc4fd3953e35e26bbca9d1aed35d654d8d749faf29ec7eb4fc194f23f5a7ecca771fb13a3653a8fd89fb729cc7ed4e9594e23f6a7f4ca6f1fd13a4e5368fe89fd729ac7f54fdd94b23f726b5ca571fb93f7e52a8fde9d0f294c7ef4fe194a23f82742ca4f1fc13fb65268fec9fdf292c7f64ddf9bbe3fba7beca471fdd377e5248ddf14593f365188ddf9bbe286a7e5cddf143d357e4fa8d5e9c0727cc7014e8b93e2380a700c9ef1c013a464f68e009bff27ac6ff4dfd93d237fa7bccf791bf93e0e4f28dfc9bbf377c7c14f7993ce377e6ef89ca9f8f273c6efcddf13613dde4da8ddf9bbe266a7e2c99f1bbf377c4c44df59bbe26326fcc96b1bf137de4b48df69ee33dc46fa4df392ca37d26efcddf1be53dc66ef89669be325146f84fbd928637c26f7c9411bdd37b649f8dee9eab3d546f64deb927637b26efcddf1bd53d5649e8ddf9bbe247a6c5cddf124536266c48d8a9bcb37946c54ddf920e377c4774f399bbe23ca6abcd571e71382e5fe8e0a9bb320c46ec4fbb906637626becd7d1f7535fe6bf8f549afb35f47de4d7f9afe3dc27e4cfc91f893dee7bd8f769f933f247e34f7b9ef63de27e4cfc91d21) (ReplayFast.packedGroup 6 0x3ac46d451438cb2450c3c8516195921fb4563515f956e097c55c515d9efa3faa8adc7891f0b0894818514f843a40c284ac91d0986246a86cce9313a243647f7512b933235c44cb50d9a1b228ca8a1c6511b3a0a443c9506f8a6e1ca48374cff96da2dbc19283231a9d44fe73c9055188a44fa7cecf9d19fe3aec6a28d549b3b4444328901ca2734054851514d91d602ac476515995ea1fc45794d1f9c6234f288ed11d0f12065c3c4810f20653b2e55b85e7157144be57a8af304ee09b43ce51278072449a88ec789021e43e488e912f0f061e0427f91491d9635746cb8d1f059a0b4c81891590116020475f914d0efa3e4475587912272449477a80e10b1a1e142c08fff044e39c268fc789021e452476590310f061e0427f8d5d021e4564045877d1f22453438487071a3e16343c24d1f8f0235746cb8fff043a089c11287870f3644448548ef51a7a3d8468f8d511c6219cc6ce514d8f063d248a65159821e452a765c789021e1e048a4878309fe3b2c36a86e10f2240c4819915905b60b7c3c9878f0b1a1e147ff821d044e089485986bb2286022c3be8477225614da69ecd3d1e4d42ce8598786a2b31e0437086d50f0613fc08791591b42022c3be90950e161cfc82a8fa91e8216343c2821d044e08948a750958dc21b543c184ff204a16343c28fff043a089c11287870f36444477b857521e642548a78ed3077a40743258f851c6234f669e8e46a2b3043c067858d0f0a02840ef80a91da60ef4892901d021e033c8a181df0f1e0db476951578cee3ca28aac3ef1da9454e35a86bf1aa945464cc8daf132d453e0ef8f3b01963e7471e8536a29b16343c25139a24a3c5c8134f858f363e143c1858d0f0a3ffc10e8f270f0e192c77b8e30a25f1e24087808d225e44e43c084ff229235748a5cd97222244ea8a4c789033a40ca8a3ce2f0f094516803878ea27344bc046911d0f12043c87c8ecb0f221e0437090312066067489c82db05be1e4c3c7858d0f0a450e3c084ff021e08743c391110ca244d47605139819e032471e91391e823b4c0ef858d0f0944e637084ff0b1a14dc3c285831ffe0874113822519fe413c3cd913921e5450667f8d54a25f1e24087912f206144fe7a09136a14b3a4c5978d771f862af457f8dcd959a2b8a6cfc4b71b3d41161eb8f16a25f02343c4810f21f244bc0ce904507b239e4622874f222244f2616cf17226144d60878d9700b639b4816877d0d7644a489b91350a6d32563c091011aba3ab476d8c951e4931162828780a08b1e24897819d011a043c87c90452222311416d87930ca2193c76087810f22016c3be8501227931168888c5d033a023408780cf019231146168c111b9a1e443ab90a50f361cc43c38781227a14142808dc50efa07c402d80fea14b44440468781227a141428090d51b8a1df41eb8c3900b63b0432890a50f2544f68808d5d2277138c7604dcda222196432790231d823b8c7ca8c1718d21e7289bc8150a6d3ee67098fb8a08b1e24897911d21f23b2c3c890450db61e0265cccb919a2354a88dcec10fb203fa822cc5d033a043c0cd8743222241143288793052a446a822c7810dc2023408790231d82365c02d877d0a0244a48169045059a0b7c169878f1e2e1e1c73686bb226d41163c0810f011a3b046cb805b0efa140481691292046310c37086d51c72033c0648c11208a44e43cd8225044237343c250458f021b848798e4519fa1e1c29b821d04423d040f89045191e3b4a89ccf85212a44de29b851b226b35346a28ebb0f0942567a08d3b1a723b4c2218f34a08b1e1c3c08e0f1b8a0f5c1ea850521a23c5c29b904501fe3d0402d90951da544ce7a085369b9b1e1c7858e2f0f0214dc7a08ed3087e0f34149828f0f1e1e7488290030d7614ec2bd8e6d20c6137406d8edaa12b31343c085050efa04f42458143205a42547dc8d6f1b9944c676d87bb204544be3c4810f2065325664a8f4ea25b0b7c3c7511da23a168c3c1512b9a82351479a511d8b4643e4392911ca25311dc71e878f224f0b7c064511d8f12043c87c911d2061449617e830d1a9d44763c4911d0f12043c81991111a91448e7ff9121844e437a6a4c19d011a043c39487210b361e147ff821d044e36d475d8d490f021b847ce911f05b6101c16987931c1e194478490dea23f033c06481d31c7a371428285369f3b33fc7ce511d8b363d243c2511b85b6407287cd11121f1446657a827515e5445e80080cea22b23ac25b88ec9d13400474451138f0a400476a83f31a9d4436262910ca2231974329865b0efe1e4c18387909e33068c78c4d719b5e35c477550f7a1ee1e62887d10100b614243be510d9dfa12fc885cd691aa1442609b81331b563572883c6e50dd21e4414c8e669f5f35b47d7510580aa01643ce51038e621d5a80acb6d0cda2dba86ac50121aa37a2664ccc9202944066cb8d5ca1ff046c3c94f499ffe1d5a87cc7990f1243e438187831e923a74818877f023619443c94dab89161df27a4c7890f3243e47a48daaa1fb39142bd904e9e931c042cd871d0f0a3ffc11382251c8e1e6c32c86510c921e443c9811b052a36447ca831b0ce63d2472f4dab8f121e6438187830efe043c04690230e061e0c0468dab03e21e1c61e810f0e021c142cd871d0f0a3ffc11382251f4a437c723879b099203847188e5f0f25)))) (q (q (ReplayFast.packedGroup 6 0x8947fd5091a0323c8480f877d1b2e44042f391471a8e41226e4c5e7003e372409e909102813e4e69e8f931e4d3a7e8768fff043a42cc74f8786a3970dbc82a4dfb9bf62dfc7bd51c980b640828e3cbbf1cfe37828e2c6c30e0e40fa8e1cac90be22b1a8e0ceeb132d46fe81c87db207546f610e8252a3771df42808d5ca3731e4c1648c15863a30528dbc1a31e3a392a8dace211e4946ce17c8d90a3631a1480e51af8b7a16fc3c283e90f3546b63c281a11b8a312c6de4df9878e0f141c68e729abf38e41e24ee998a638fa747ce8f0efe19347744ddf8b4e1e22765c79b0e1e19cc89cc7311c8d34c63c983191dc53aee75d8d312271428e6988ebb214541fe75d8d3120fd438e75d8d3121c53f4675d8fd0988b31147658dde9f8f3b2c6228fc69f8b31147658fc49be337c46af4fbd9be23ef26abcecb1aad37967658de49e733b2c79c4d8b9d96362a6f9cc451be536266c48df8a1073b2c8414ff19d763fc27e7cebb1f9d3f266988fc89f9b31147e64ff39a623fca7bdcd311ef541f675d907c9b073aec6c14f7f9d763dfa7bbcecb188a3dda8d5cc45131d46a662289909b1f363c4d5518da31a1e0a791cf2309fe1e0a690cd211aa1469e1709072a34b44448684d498c9e1e4a621c70507b21e62860cccd21813e7e1b68f9e99fb16942d3859f0b263ea43c2808d1b4e447e0ed80ce99e7067483051358b9a16fc81d5045841602348114d93832e0a546c950b18a7e14e43cf51739b2e123c8b98ec0a1d31e3c23b90e89c7f334471f4d138f0e415c40e90589f0f32cc7394d038f12043c8194de79f0238147aad1591ea936566268d529b270dbc1e2500b8352402c3c34df19b1e37c44d78d93132e1f844cc4d899d96362449b89351b2a379a8accb0922b22c2a75dcb511d761e3c5a98d0321361e4a681cb5120ea2d4a75dcb511f4e2d4a698cbaf1c722eb26c7cd8f188b261462289869d9721b4765878f08fe21aa765c86d007a21aa6c9c9a91b25379e8418de6a1af435c765878ea1e31e0436d91a38416468c87885a5206145262b19148a1e343b4105874322221e048d190f11a62166440485310a561e1410e87871d7643cc7368e451b2e452c2718cf7209e415c8138da1013a026c0438d031a4203846a78f871ad2344c6a84ebb9a7634e475d51818f0e1e6c8c08f34a277365c89d511d8ca21e4a8d1d0f10a6a1e043728791011a444410590f1229620643cc91850ca23b0402d877d20463d048bd87430eaa34c471c85010a62468c88e90310baa164c3c290b10d7634ec69c878f1e6a0b7c78850b18b261e1410590f3228e42c48228786a23b1e647a08243223a07d43c38e6d226a34e43c78cf322e30b7c76951a3a066094c1e2859305261e143c7821d226a1e1a8c8c6d521e638648c850f18f021b943c88743222243c410591a3032e06742d28599101236e43c290ed22e2087429b85010a961df482b809b00b6446a8d1c5a5206543c63c086e50f220234888820b21e246143288ec100b61df48a587430dc21b548d1911f032e0674894850118ca40b489b91711b5e33f46a68785206243cc6da85d51a8a3cd41f48dbd21be3c2416983d71ff146163c982db2309319689485010a6d447e3728791222238e48198253223e0dbc1e283cb051e0a5463287930ca2408c7608c43220a00bc06880a70b261e1288fc5d90dca1e4488886e122e2167c2c98785043a447c3c382df05b61e3c3c986511d82016c8ba9134a347444410585a32346065c6a485a72061468e10585a7206543c63aa87990f02082c888874f0b4e43c46dc51a181c213246a78d691cad308605380a5200232046104cc18fde40d28cac1a3232945968b28d8119823a628cfce0f2236437a861c8eb218623b2791c5011e4637a28cecab704b22ae273bc1391ced466e6678d529c5f38bc8cd4fab9f561e1a8cdcd711b7939560dc8e54a3333b0460b9022a16317542cf8e0f034a067c8588786a32f31147688dc49cab0f540dd81b71dca39546e287870e623aba8cac0a11da936ae0ba87869d8f365c7608ec71b5544b63cc8f410d7644b482a5193819203446438c391a9d464667e902c9ed73dac3cd518f9ef23e0a8c6c09b1cf1462e61a8ed4a31309548084ceda05233b479e51878f2641d48c24e43a30a1e4a786c6311e1a390a8c2c3071fe9460e48e84c9123546067238d391c6245fe7228cf7a0ae33dc8274cf999ea33e47385179a2f21e1a8bec6db0f0145ee3cc8fb3059a3b4a8bcce45209d451e3708e6d09fa43ca7dbcfb7197f32fc6de51718dc21b548b89146a2ef06942c28e0ea2eb14043be517386221e428b8d0ed0daa3e72876cf0b21d9436e86d80d10f1e38f430a8f96a2df0fb46de516d8262068481e505f8f02417c409905ca2d7159c7c850f9a23a1dfc3c490f9023619443c951698f360f547398e1507f60f32757c79b07d206847b54dbb8dc21b546dd8eaf0a2a147c87951679c2a0ec476951658f0a333c6c08d5303423b52750c36d1d4143e688e877f21f2194432c87930f220b6c14a8d9ca2c72edc7588bb4a0ff2b5c5758b011fc63f94598907f21463fcc55e8b811aee360c7498b2f1fde3f0c5198afd14422b9c6fe8ad113a22b2456385f521913e767ff821d1f3944e63c98b7b227136a65958e27165131fe63f80ca9b5b1e3c1b68dac9d63) (q (ReplayFast.packedGroup 6 0x1e448928dd700b63b248004f458f0a1e6c1128f45033a158c81d91bf02361dfc32887929e8b3d1473b878309fe1e143cd83e9044a1b6c37287910dd21b8436a85a30b3e45c43c78ffb1da640d48d382d31d3202f405f80b9200240ec8f88c9d032e3e1c6b28ca721e6400c62c4e998f0a1e6c1f487830b463b4c16682db05a640d463a91710f1e167c27f82250f223a6476a8ed91b5e31548128e531e06059460980c70a6e40ec81886bb032a066c2188dcb21263b9470a8f6b073a421a781c79b07d21e0c63a90251b421e4c068810f0ca21dfa729c7850f360fa43c18c75044a3b648128da10b463b4c16d879322e21e3c23f80d1021e19443bf4ffb8f0a1e6c1f48f451cee1e0c37286e90b4645c43c7859f09fe08941b783691ff63a6476a8ed91b66315423f847719061df477387931ca60b4c1668d4f1e0e043c328877e9ca73fe40668e531e053fee3cd83e9044a1e447fd8403195240046408e2f18fa47cc0ca819b07620ef48329019183231ac7b151f38f3608948df86510efd32a6201879b07d20894654879323e646fc328877ea3e70ec48f991669ff71e6c1f482251f5202f4169903b20020ec48f98ffa9e8b39dc2d0878298eb394c38190349907392c64c8f6aa3db1e6c1f481a3034247b46a78c831c9539de36d874b0dca1e4473b82d31c5e435c328877e9cef39dc3c2879b07d2089436d86e50f221ba437086d518ea3d148008e991daa36bc0d181a1033e353c78e87871ad20b343c990ab0f0a0fa411291f71ce642443c784771d1e3d043648ed29d1f140429b85d9033a153c74e903b023a3a3a7a2c7850f361b943c88c7523e20c6464d87930ca2411263ac7850f36089463a87850f360fa48008ed5034606846a78e4b059a42ae1b483d5082531d63c28ec523e2328482286510f26046c73250458efe043c8224e778f0a1e6c1f482250dca1e44374877d1cee024c63a90651c963b141d383a5034204c48558f451b7a0294053900118ae314c64e8ca11d2e00c43ce80531cb131d63be8c7501261ba437287911cee1e143cd83e9044a47e47578e151ed636f476a83a7074a04c40a88c5718a6029474b80310f3a014c829825b2002459464d8e58a3f3024c3c283e9044a32647a290011daa068c6a782cd019e043c3bf8f1d22393d16372879107ae096c16991111e8931d62d085a50b561ba436d86e50f221df473b87850f360fa41128c7523f23dac7258e73193244446e783651aa6334c7908295077a1e4c8df8fcf8ca21dfa6e7d1110f0a3b4c1e68c83052a353c3c98c330346194476a877f186a082c778509185260db41e651f98f3616ac3be85a123f21e1463a85a50dd2089437283e9034242446e78ed2a1231e443c2879b044a1df41f481a11b7a315c76a81312122030474b507ba0f62c047f18b3115fa3f0c5978fcf15f23e045968fd11f922e045c18b7b1d023dfa848c4030f360704044903907620ef484890651ffa353a8fcc78518ea1ba437287911cee1e6c1f482251ff240d41b291f9034245b476a809b0112321c3bf8d4f23e23274790829523ad47e63c2879b044a1b943c886e91ed6392c6a98c991906334c6a791111866068c7908e0f052a082c8eb877e98eb1ba437287911cee1e6c1f4822507ae027c12d8e131ff240d48b6879318ea0d947b58d5319a63b84328805b0efd47de3c283e9032e0dbc8fad1dd079539a68418de51cd2430a709c3d7059e0c0412d8f44993b325c64e8ec49dfb247448d90951dfa1e1a864d0c9239a384a8c7ce931fd229a47be8c15231d39a648e8e691235373e2cc80c31da932a608d82f9210b0c647da508b9afe30fe5bf8cb39ef62ee26e3c77d1bc600547dd508f91d6028c47650899bee46aa848c3e7191a3b4c1d890649cef0da41ea8e76a1fb43f43c35129a0023b52717c793052a0c047ca4c5998b236f47178c4b18ae319474b4c598f1e1e446278c5903563a5c3c3912918ca42446a38299201d372e8128da10f0a1e6c11283e90f2240ec818819503363e1c0688e7b1daa304c8498dcb1946421e0ab815902ba421c844908f007e371c6598c3e9b8f1e6c11283e91a9e371c20f8ec51c2a0ecc7fe4c3f9b4230fc0d68787042639b402d845d20a5372e7258f6b1b9632640f683e107be422c84281571952373a849ccb5027e372c84981429f0f066c0ca879b044a0fa43c890011b0247c47c383b31c2a47ce64c90649f0f0f347c39018a3e3324c6488ec49cef097473b51ef86d20f5481a51ed83421e6c1f48eaf1932392a874cf9721d247ae12f877ca3d34464897814f1aa545c61b69170982b27242a189c69d4b080c75251d996623f3c6c191d89f6f3edc56451df9b5a1df28f0d1e10f26477c72f8c14a3c347843c951e78f2638f423b878f05ae31fc06450fda1fa35527dbc5f5158d38fe097813519a238fc7db51dd8f0a0e548ee51e5840646f28f1d0ed0baa40ea8f0c2f9063236428efc7931a9e397c180901ca3671e4c3c88ffd236546363c18133231947767398f13034236f2870d0e12079435e08791a2a2bf457c86b877ca3b702246a751d997023fca8ebc6510f2543ee3cd873121f53e860198fa0a3ab3af485951d38f0e1e0c2bb8cf71ce2152c6759024a3a31adc87751cf8ca21e4a7aeca1714323d742bc8786a39b27244e38f278a8605ec3c34ffb8f36) (ReplayFast.packedGroup 6 0x26927aecf5d1cb21e0a7b4cf690f1e457c79887909b1336248cec96122ee257a798cf31233a1df2855cae7159a2c0c5718da52155492e8e38da2a2c3196487a8d9ca48b491475a4da998f6491c5808fe31fca2b4c73f8bbf1bc236a48518fc315ba2bf48b08acd15d139265b68e4916dd4926266878698530604614817ca48f2b5c5758aed15ba45845684c3f9b063dfc5c08c3ea48b3dcc5f85243822e35228f5c5e723d5490678e9042a47f0e1c1c58d52994b32ac6528c1b1b46431c6f04c7b9656389c5944c33986631ea91ed0ed1ffe391a91dd0ed2075388608d8d970926123c7108e9b0ef948e617c8319067948de098877ca2731e6c2e491389a8b166c3cc4d3b9a76351429b52359c4a3d0438f9034999333247774d37a0ba357469b8e44a407480c3c0523390521d5a918d0d30ad640ca716cd97091638b4760522f959a3f0c5748afca45b3d0439190549d371dfc045820f1d81453e8a787889f4f3e9c74d522b87fa077c0675229a222138c81050d98f0e299c60a90d8a44f0f442d18798a44b1e1473787e71d65352e6ae8d4b2059488e8118c8d1dc548863c9829b05ae0c2480e4f878dba1e02646cc9b191a3e1a90fc291203948763c28ef91b7a3acc11580b10f39486e1178f0b0f0a173c3cd4fa185b63e8274cc05b0efa365c8a38e991c8a417290cd20309fe371265fcee9197d427e84f905a9ae729146c489a51b1e26ec4ed8e8b144a28ec7438e8d1f7a376c6ea8fd51ae62b048418ded211226844db89d71d22288c51b8e851d2a3f4c55f8ad71eea355c6f58fcd1f9637f45108a331fde3a4c6bb8abd15a62bb47f28df6983330643c752178f26364480e82d11e39411e3f2903c9b0b1e042808eaa9c4f389c6c24c8b9ce63dac6459046a42b1b6c3ab5213a0ea18d43c952119bf239cc3fa83caa41f043c819520d8f3645e43778f3aa41708243c35209a0d2335476652079ea23284834520595be458456e4c8f991e1e1a635c77f011a0b4c6354d7d8f0e34ac39a917899bb1e3c66e90410bd642c2618cf5b0f09323e39885bf1ce13e5e3cc82c9213940de3c782df206d3c266358f091f2e1e1a8d3ce3d234e323c61880c8a3b7027c8ed51b58f0246d46ae4c8f9c7a469c0648c8f1f353ece7d982cd1f5137266e48099010a400472f80ca9b93032406880a11cbd418e3c38e451f12418c4119058a2e7122c8b9507f9ed241fa690cd210f0d44f6888913c996f32dc6e44f7b9ef635f26c7cd8f138146a66c789be9b1336248d44d9f91d623b48a68d9f0f09480e287877d0276142c3c1517782261dfc276811d0f11451e8a387809f3b43b47ce51e788ea479a8d6d1ad0f05468606b91a0a2e745cc3bf5191a3221e02887d0d3221d433e2e190ce9dbb333476e50a9a1521e02711ce230f0547be8f787989d4b3a943c44dcb9b961e0a621cc4322ed44b635c912c9a07084468151078db6441a755ceab0f01471628391c49e373c6c3c151bfa37e1e22880d0d3220144c6898877ea4030fb46a94f978e6239c28fbcae315ca47dc56f50a58656410a64ec5bf23f13d6e3cc82db1eb546ae1f491fe9bef420c6f68df723561e14522914d1d0a355c74a8deb1fa637cc64e8abf13a22b446fe8ae714422c0c5198fe31fde42948ec4d17a01a345c7cb51ff8e0639447d44f39a08e1f9c8214df19be2376c6c491a91b1e26fc4ec8e8b144a28ec7e08fe7210637b46fb91ab134e26ec4ea8e91144628dc7ef8e8d1faa2b0483c8f391bd637cc4db89d11bfa28845198fe11d2a3f4c55f90a3157a35dc7498fef1fda29145218f831e8645347bb51c58dbe177c8e24d3395a22b345738ae3160642aa724c6611c913da68af8f690f2134d669a8d331e7931ae635877ea3fb02348f851fb9ca210ac8ebcee50ead434e869819d0f1139466218e50a2db3dfc5c14dcf90560b6c6e787890b4e1e627fec651204533be71290509b9f0b6c3cc8dcf0ca21dfc10585a30f05373e6e782d70f1e0b6c3cc832f0b46169c2cd878320621e1487682251ffe08743c0879b0f0e19ec32586511a42140c6774dcf85b61e6419785a30f0639dc328877e9ecb14dc23d8f64a2cb169c2cd8f050f093abe10586510efd39de73b8780a3f31e6c7858e0c9cb3285c8058a18985b1dfc1038c2ca2531e140cf9128a17b42f43c24c878192034463b8c871f0d3c0e781877e994f329c1b58df89d1f0e541c48e66a3ef2b748b08df4a1572bfc70490871b5131ae10390d098334124412900ea31730f48c551f3840e1e1c2d7906099df1b0437f903f0bbe17943c88cef0ef931f66cb8d5c9b53471c6d48b2f23b133be3bf83071e5533ae6758cee9c5f34fc8074d219a7a391c722870f1a41320606b8d98995338248ec8b2f210f3f0c703915915f1424e09981371d561df26e5c1a320793c0e81087d71d8143260ba90c89e373c6c3e6903c9ca70c7c18d90a71ac6353a690d05719ee348262ac7870e62413a795cf2b0efd439664690e49db343cc6aa872d0ead31663cc82db20a9472e8e587989f0f30d46a74f358f260a6c16b901ca2e345c43cc4d439a7e350c79a4f9f8f320b7c7cf4c9d936e26e44d790c51f9933767cb8cdd208147c6328877e9d33365c02d8d5d0a1a1df28d3ce3d0195321682a8c8520693fee36d874b234539de36d91a29d93029c05480a1014a))) (q (ReplayFast.packedGroup 6 0x4a8e9518788a53f4a7c3c44cc199821e6279ccf390f3548b6728922c9e333c643c152b795e644646c090bca49b49343c35251a4a21e0a95ac5bd253d3f4e51989b71fa542662df929e9ba72db47298b6ea0f70e646a9526795d6491c56f4dff9bfe499a7f1c7831e3e369a7e1cafd1f8648bc5808fe3214639fc5df907a9a470bf43c84c3f9fc6428a7eacfd524b149ce57192729bcf44648ec516f8f0a3c4c8b78d52a2af1e6c3989156a10f421c6f38c3e99d327843c090d9231e42fc6b94d0996da2dbc33786690f3d341e33586670f3e341c68452499236460c9245159a4fa3de2955d2ab24b145560549154a1df1e6435890eea19f168c3c14e3f826a04bc78f87851e1e38fc7a890c1219d369609781a71b893f967f28da522b22c0275ac79116163ad260bcc171ec5339e3c380d902ee41a26e6d0b71b9949966cb848f20121e42797c2071e5d445688a8d5111d612e44764d778b261e227e9c9d11bb53e066ba91f715d22bfc57c90871f0230fe9179263187d37f66cb911109c63c0a940c9e1135e454462789bb0f0230544ea8e9124be28dc7429281211226844db89d11bfa499c5198fef1fb63f4c92d8ad721b235dc9328ad315da2b745738b030f1e4984745925d14763ef47438fdd1fce3dd45858fe514ce24dc3c9901516f63d9c83f8f3119ce33a429c8af515c633dc82b8acd1a46470c6e98d512132359c2688c81099d47468e88798a5673d9c6f052b18f0241744029060a55f207c82d500785be401a956d0610b6240928a2c2070f0e1e048f985af100a41727d3cfa70c5a451289dd11122754aae7468fd4a5532efc6f052a79e1e4a8e40b905a98db31b495152299b2e48a294bc563252d3eb66498ca120894a162d387889f9b37ac6bb8fcd24ca3de456992849bf73dfc6fd524d8f061e140cf822d249a3b546de919507ae3eb420f9112a49b081c9265189806a4622952cc911c1a328464990229923324464d9022a06f3d043639036a32b46543c252a3859a445a950d0e91ddd4a6e3c187311c3a452c94d8e78a53f204482d529da1d6353a6f1cdb518593ec65858fe51f6237843c88cff1bc537b66f69088a1174104401900e9d6b43ac8ec50cfa19e333478952819bca4a0283dd07b15f2471c7c08da324c63ad47ac8fd117e24054845529ba40635727b9d00b1e3e3152871d17720b54a1694292749ecf1e3c5338c4f137649843c38c1513aa380c92e8a3b1d0e3a347ea92591bca37b484489a1136e2744700925f146e3a1474a8fd324b6491c7de8dd51fce2b7483c90d91aee4994569927515ce3fac5818f7d1b4a3e0c7bc8fcd1bd6355c48e891b0996131c7b34de39bc6438c6a9508b9efe422c7b94d739ae63f3294cce93136e3fbc4e88ddb14654a169428fea9b9b32a46e68d50a0231e3c8079041100647ac8085297a22231f4781529582ea354a949c789041e40ca948c02f014e0342868cec121a23a643c352559c660f340c99254a51f0b341698f16a51b38cc3278790a5171cc433c8e469c9333fc6b18e48a513068c9124d318f260bec69852878f02158c75552859f063df2941d089250337b46f78937212a355a8d4d1a90f0149fe7e1922ea4fb37ac7e6510b899a442c640527b993e353a93ccc9b2316353a63cd03518f23b4a6f1cb0b0f2232ac88c8fb11bc546a672291a8a1f71e6c3b690faa427484c3188ed2a4ef35dc9328ad324e949c693890609bc747646f04fbb8efa3eec6f1800d00221e7293acd7515d247dc939cb031b4a32a2845cb81211549c6406902ca49349246a8526f9f02498a925d24b1eb141fe74a915f20fd49b674a915f9fa6496a866c9c9219a271a7b3c78f15ba3d9c8af50ab8f1e2b748e190aaa4d7065c8df5269923a320448d515f95ce457a6edcdfd24cd35ce6ab8dea9ed31dbc3989232a193272486489c6a33b0fa47694f5d9ed60f946a94cb39aee499263ac3e918e93dee7bd8e7f196531ee63d8f5d233a3da46b950d99eba43626f8cc7b1ed246747ae8df0a3ef3da48fb5089a33a42226fbcf5d233a3da463d8df6a0f731ec83d518f9eba463a75dcc7b1d7541fe7ae8c7b20fd438e63d90e2988b3d748ce8c449f8f46747e34fc5a33a3f126f5d19d1bd53f5e7b48fd69beb3da46fa4ff198f63fc26bacf691ae941f663d907c9eef46747bb4fe79ed23f9a7c1cf5d1f053ef67de8f5d1bb537767ae8fbd1bb9499e7ae8a20a4cb3da455e526398f62cb26c7cd8f13b136266c489a6a4c3363c4ed525f9eba288a92ecf5d1449496e7b48abea4b33da4560522f98f62cba851cc7b1661313e6c489a49b9b470c6e64cc199823ea2924c91d217e492289ed0d3227931366268c4f1ea13e6e0428f9aa3b331ec56b8ad315da2c047f18da523b2428c5979205245d3a3e14a8e8ea4af0fa46de5255851e4412929c28f052e3be2928c19f0f0602346e2524f9cde312c6a95237a46e354a926c19f1b4d42be8578dbca02702343c3819f1b7a3b548948fad192603748094f318f262dec80a8ca8a38347044cc515f959a2b8c654cc7b195145066a39140a363389c88891b09bcf3dc46f34ca995fe32a28d4c7811cda20348304d999b16355c6ec891d12363bf461d8d990efd396672285f3216148ee2eb923a9f7b363c4f08fbc9b1f36246c789a51cb21e148d490c5135d39666c48d8f1e86) (q (ReplayFast.packedGroup 6 0x42fc8f68d4f207a36f46258c82a10b1e0c7ed820b152e291451589e10f0232d460a8d8f14763a1c1038a671d1a3f547de8d6b1fce380c72585a5120a1e148a68de51b6a26bc5df8bef1c1639440da83d507ae193c93487911616355c6f78df313aa3a4451b8e851d2a457c56b8f75210a48ac787905b257613a427884eb17be45c449b878f15ba37ac92389b721b232cc5698ae724ea440c3988e390daa1b848a891630d0e49f45bd92811ef237847c18da31efa306c7f58233046211246ba91f71f8643ac88b90010806034475983cd18260a5c8975275948a30544d789050f0a45346f28def1be627547488a371d0a3a548af8d8f14763a1c7468fd51f7a35ac7f38ad71eea193c5f78e0b0f363d646d190aba38e2b4c3c792470c961a1c7248b7b1d6a42ac6a78d631cad42163c18fdb04162a5c5228a2b13c21e0465a8c151b1e28ec743820714ce3a347ea8fbd1ad63f9c4d78e031c9616944828785229a37946da83d724d2355c6f78df313aa3a4451b8e851d2a457c56b8f751ca2193c585879107aa06d45df8bef1c16421480a85bf2206416c95d86d50dc213ac5ef915122c61a1c49b89a116f649f44db8f7921b23e0c6598f7d15a63fac5768d7523ee49d45748de11b46306c1f48fc3232a43ac8895085952e29145158c151b1e28ec7438a671d1a3f547de8d6b1fce26bc4828785229a37943c18db507ae49a46ab8def1be627547488a371d0a3a548af8ad71eea0f545f78e0b0f363d641f491952226449467f8c8321d632ac8e089a1136e4364659908516f647648e38da30b4e2f7a842cdcf21093f6e7258cb50f061e1470187811fb639dc94d879b1c9e089462b8de92279315e7288c569fb7392c3c18e030f0a32d42d28db51fb639446218e0f1e32068483e8f0f1f4a075482d92bb05a613ac8f78d4f1fe63c243278d22a0fb1e143c185a51b6a41f432787909fb7392c3c18e030f0a32d42d28db50c9e1e447ed8e0f1e32402c0d0912520fa3c3c7d281d520b64aec169903509d6353c78490b922623244650879b072a3ce283ec7851e3244943c18e0f201641f482d8cfd09d60b4c78492a4a0fb1e1470791af0b7e174c3c18ddf23de41f27edc7810c9e1e4454b8e4b0f06380c3c28cb50b4a36d41eb85a717be3f6c9158f0f22e2416c3c78add09d213c42758de32262320486891030e62323c36a86e120ae3404888867f0d0639148018f2b19ba1df44018c652282403a868ca2b13c21e0465a8c15135e380c72585a5120a1e148a68de50f0636d41eb92691aae37bc6f989d51d2228dc327879109d6378c5338bef1c161e6c7ac8da3238e29146c78a3b1d0e3a147ec8fd51f7a35ac7f390791d2a457c9238fe5126e49a458587912222192c34390d11c922dec7db8df69fb71e143c08e03196a392c2d2864f0f221e0c1eb85a717be2a5c5228a2b13c230546c78a3b1d0e26bc482914d1bca36d49348d571bde37cc4ea8e91146e3a147ec8fd507aa2c2c7de8d6b1fce2fbc7058c570dc244ac4d089b713a2376c5198fef1fb6457c56b8f751b86416c27589371bc644c493e8ce914ce32047bc8cb31f062b4c7be8aed1fd635d48fb8ae9254a1cc464790571a021a1c33c8f9316f60fa47e1919525394a963c2879b07d246549528d4e9b871e0c1eb83d5235e16fc8ca91ad1906353a62bc7830f021d5c72a914b24323572725ccb50f061e14701878113c22fbc705917702221694482810f152e377c9518bdf235e3c3c2df91710f363d643c78da3238e392c0d091ad1b7a3b540788c4b02a6315c05d80bd1b863b4c28084772265392e3c18785232a1e6c85f8cff22e22b748f7914d16f630544d78a2b1c963dac6418ee50c9e2c2c89491131a9e299c8f68d69191219443258fa924922b1c49b8e1d18f61b8489550bf85a60f5c7d44cb58f061e147018787033e081c70783d70c9e1e4465a85a50ca2378a65ac7810f061e147018787033e081c707864f16161e441eb8dc5196a42fc8419219148a28ac7de8a691baa27844d78bbf17de382c8bb811116f61694482914d021e49346ab8a971bbe4a8c3cd8c1b1bde3f9c5ef8f0f202a368c6f990a314763a1c7468fd520261b84864912b22c627544d08de11d2226dc51b89d11d0a376c74a8a3322be3fbc56b8e931eea32cc75a91d92252400488c83ed249d404e1eb8787040e1e140cf865123f631f480983ef1f55380e2d38798a31346243be5263a27a3cac8ba4ff38f06394470781a30f360fa4739907d09d6169c67e903505a642e46a78c91083a3ce27e4ce511e821c8c81a507d8f064a8c67e8f0f05a647b2926c78507d249328b6cd8324de45b483e8fc89fe33fc47f94e059c0a498a930d2611c05363e6c78e8aa14749847454d899b1226f26f9cd891375313e62789ba9bd737ac6f94e099c12428a703ce07245d35ee6bd92589af335e492d4e039c064972745ce8b24b93806700925e9d233a4492f4def9bde422264ad0d319293486690879aa027404c3c24de39bc61dfa71fc5c31c7d32de65b878e9cab06d472a50378d8a40da69bcd370f01322e645879a98d70b346354cbf8b1e1e0a6d2cda50f053cbe79787829f4f18c47d3526589164992803d177200d49ae9358788a33b46743cc523d844a48f2651cca3197d4af62cf8788a577169c3c452b99f0a1e226becd271af9) (ReplayFast.packedGroup 6 0x440c39a91531e1e16bc64e905f24f248a28a9c7830ade41c46da8781011a4a8c95d84e909e219fc34191530a023864294852b0efa1bf48038e2ea2a71e6c3c090611aba361c63e922922a61bf41d491711e721e3c6cd8c8d222e353c86d8f07187647ac75b90531a1a3ebc72c50bfa3ca35143c2901320da1e0470186db251615bc3c1808d0ca2193c3c8914b22ee416c6ef85bf1e1e42fc72a8e0f1cf240d47d48caf23d939563c18e1d0b5e39549019060a29744443c0914b1e5646ea836d06d0f06082c8098d451c0615bc3c086db1e4635746cb820b0ca24444046810f1d8141b67288783041649448098d451c061e143c086db1e9241b2928d2512026351470191e50f0a369c94585a71ff94a2e71291af07d24a8c945879a9ffb0f0481a4da79a8a404c70187810db649442b78783041609247918d5d011a452a928d0131a8a380c3c287810db6479472891030f360fa488891fb0ca2193c3c183d70ade0f0c1dd83b50782385479c8f0f0486169c9518ed322ee19fc34182cd05be02343c786c719be4a9c2948f072202366c6a752a785be1e3c36387911d6e43a469f8e991ddd404e3c187892026043c73b50138f061e241059013021e40ca809c7892026043c9534de7923a460c2d690faa18f431c6a98de71bc14a9e3c087830f12082c791808d2279404e6a287830f121e147288f49021e36e272ac7850f0639546e24d458b261e0c3c4820b1a8a043c8194d458f061e246a2810f1ced35166a287830f12082c2cc90f9011a47ec73c5263a222498c3c04d458f061e241059203011a043c89e4f9989d6416a7aac38920f60f3a8b7c78723f64ac47a8817502f645ba8f2c78723ca3d543cc85a70f063e646a287849eab3d5480986db0f01404e3c18787040e404c953878524a2480c0cf8da71eaa02347fe856f252e1e02953c78720261e0c04685931ff9404e8f287830f0e16643c285a51f3141b60878252a3cb1e0c046878723ca1e6483685a71ff941b62d58798a3cb3d548f286db0f0147968f2878720da1e143c18207033e383c6e2920321a61e0494bc787252e404c8bb810f254d479683687850f0e1e243c18207021e453a836c783011a1e1c2cc85931ffb1e0c103878921f2043c6dc81f522223ff294bc651252d3d563c1808d1ea93cb63c2879907de3cb47694f558f0e3d543c2906d23ca41cc95d8798a3cb1e0c08791e4a0e71e1c8398f550f0a1e0c1038f6f20da3e647978135025e0dbc7028f17251a1e6c71f90dd1e0645dc9514f038ca2444432787910f0a067c1038c2d23323c0c81183ef00b2034c90e4f178f0e1e0c3c291e50216045410e8135025e067c103836f07ae45bc9468f17072e339c77c506da0e61e1c7aa878502d63cba78bc7851e2e36f27aacf550f321e0c3c3906d222219442cb8fd0a0db16743cc4f55a0e61e1c7aa906d0f12486c3c08563255d486e3c18207243641b48d28da506de4444328864f23323c0c63590230f22016406780c901a638cc608907aa4371e0c09a83d51c4546963c48783040e36941b790d3255e469490d85c32222194463590230192059c7118dc507aa30b40fb8c8aa55f1e248bb92aea34b1e243c1905b0b2e13ac8bd8c2d20aa0b4c8d24c2d87ae193c6168790a0db065c3c18207021e094c10f8da506de4444328864f23323c0c63590450f2201647c781f11c6600bc83683d520f53d567aa85950f1138161ea8e7325193d562ca87830f0e081c8398197021e40ca839c783011a41ca7e8c789040e43e474e81f520893fc67038ff117023f44937d26f1eaa381265ac26b203d3c5e3c383ef1e2d41ce83987890f0e1e0c74e821d0f0a16643c18cb51d393c5e1f68f17241236548344cb58f12043c3c1820721f207d43289111204541ce2c98e02a137426c8394e03902e380a83dd0dd0f3a0e8483d4e038f0602343c287830f0227847018cb51c9616944828db51fb6082c1038a97210a4a6c787905b257613a427884eb24ea1cc43278791161635ac71287e70cf2391a6b5d015148a28ac60a8d8f14763a1c5338e8d1faa3ef46b58fe7135e1e148a68de5126e37b46f989d51d2228dc7428e9522be2b5c7ba8bdf0f062efc5f78e0b23de42fc81a8f3722e249a41b28b7b0f1e2b746ab92471bd626dc86c8cb315a62b9c5818c3f1c9e3aec57e927f1b062e046fd873122223202727c7850f0643ac88c8d4f2002354c0d18eb3189640f293ac7831fb6082c54b8a45145627843c08cb5040e299c4d78e031c9616944828785229a379494d8f0f20b613ac49b8ded25762f7c6da879b07d242fc8b892691aae37ac4db90d9196649d267fcd4f19fe3ad27d8c1a103463ec294dd0850f063f6c1058a9713c21e0465a82071c06392c2d289050f0a36d44d79113202a16fc398905b2576193c27484f109d64a6c71283e90cf2391a94dca45145630546c78a3b1d0e299c7468fd51f7a35ac7f38785229a379449b8ded1be627547488a371d0a3a548af8ad71eea2c2c3c88bdf0f062efc5f78e0b232a42fc79b9171224a49a46a78b7b0f1e2b746ab90eb248e37ac58089b7187e43646598ad31d6a2b9c57e927f1b062e046408dfb959a2b8c7e18af9183649bc6fd8da299032b245638fb70bda17dc74c90b12042320482b51138f061e142d28db50b4e4a063c187850f360fa48ca8fa923de))))) (q (q (q (ReplayFast.packedGroup 6 0x39ac72890f70e1a391482e51238f06169c3c4919f21ae166c3c28e9d2026340c869810f011a08441888e2d0efa016c88d9123232e3e1a891d1230f053e1e80987830422169c3c4810f011a340c8cf90d7227938b63c085011c5a35728cfc783202608442d38789021e166c3c292b90f363a74681878121a602348cf87910c263e1c37e86eb0dde38646ae83151e49467e1dd83c3043a1e1c3c090ed21a61e0c80982110622467c72883d121e245cc3be805b1f4e446c8778ec7232e386439c90de9d8f1e046ae90a91e4a3b1c81f8eef23d61e3a8cfc78121da1e0c79186db1ffe44048cf51738f0214048b9523186220e3c2194f7fa2121e02937cb7f24de3dfa8b9c78122e648c46ae51a39a921e42944c78501424a228fbcd7523ed404e80985a72345404e809879906de1e0480987830f3245f481a8e25256a38e4909917b079647948d186e121321e141f4879b1d723ac437b81351c8a3c6c0cf8f72a3eb47ac79e50998b26468a8bec78122fa158c8d1517d8f061e641ea917d20264ad4909917b1c7247948d1909922ee416c40f85bf235e3c3c8fa879aa2f71b6c3c050998f021e0c3cc83d522fa484c95a901323ca468c37286e10db61e447199099011a45ec8d08e05025e47743c283e9233a06840a28eb3017e05b28eec593234542662ca9099253e1e6c8d78f0f23b945f695a878322fa435a909c7810f32468c909903523da0fa42c98784a3db404c0cb91e52346434c3cc91af20b638943cd87310cf2391a909d2b50db61b943c89013032e434c71c87830f3247948d183d507ae484c8bb905b103e16fc8d78f0f0f0a1e6c76991dd23da36f48328e671c2a3cb476a81491e26310464c927924a6334c66a92551a9e30dc6ac52138f321e0c1eb8a2b23ca305480992b50db627846c78a3b177e1b943c886e1032e2a5c8698bdf23462fbc7058fbd24262414046912722f62b749349083234232047ac8da3238e43f486283e9229a3d4c6ab8b7b1bde26846c489d51d2228dc7ef8fdd1fce4a445228e851fb23f5483c91cf148a43148938add0f1e1e0c1eb83d5145624dc616927d14ce26e474a90d922be32cc9238cff1f620284068816324494a462c991a2a1fb468c2c9878499031e0c8f291a30f32434c95a9013032e1b843728791011a46841eb92692106449c56e878f120a0f545158c150db627846c78a3b0326066458586d5152e2f7c5f78e0b1f7a16fc398905b1f3213a4278867f0d0e1a0c33c8937185a44446408b7b1bda299c7e08fe720ee43f43c28a45218a0fa48a692911d0e26846ab8e8d1b1249f47ea89d513722b5474890d915d628dc6598e85159a3a54571915f15a22b9c7e192b7046644ba87ec78f21fa1c643b38d391a7e403c820803b10061df4099805b202146861eb879b0b7e1cc482d8f990cf230b48888d3d1d32391481091a120ad484e3cc878307ae0f5480992b503261b943c8819721a647948d184ef0b2a426494f87850f3646bc787919d242647748f68ed51b7a373c8838e1521963cb40a491cf1c3632641939279188e44148888c3320414ad6809879906de1e0495a917724c61e648f291a3229640d48d792a2a297468c2b187990f0647948d191fb07aa452c3cd92b522ee498c809905b103e46bc78791dd1c29452e95a917724c647948d185bf25454ad68d187810ac6404c3cc91a306de4ad481a914b0f360fa42c98784a297468c3cc91e520260dbc95a9035235e498c82d8e250e6219e472383e90b261e1295ad2b50f0602348098799234647943c0836f22f6449c482926317be2fbc7058e5122063d646d185630f0647948d190131ca21944881879b0c9e47ec1ea914b036a36d482d881f235e3c3c3c28e151b7a05147394db5a3ca468c728864f0f060f5c04690130f0219446168a6722061e6c8a58a971456278460a8d8f14763ef47e08fe7126e49a48418ded15ba164c3c28a45218a453474389a11aae3a346c4927d1faa27544dc90791d22436451b8cb31d0a3a548af8db521554ad68d192b50ac61e028a5c7910f0602348a552b5a0261e641b792630f0647948d192b521324a7c3c2879b235e3c3c8ce903518f238748fd864f0b5e47e472e879124f23cac3e6922920b93cae32891111e564ac43be52638f021e0c105864f0ca21e44046810f2292452a8d1c789021e1e0c80987890416065c8195013a0261e642d391a30f061e2410590130f321e0436d85ab21f2023408791fb2066435489e51a38f12043c3c187890416194432787912066468c0469262a497492c3cd50138f06404c6a28e030ade4794836808d0f0a1e0494590bf0c9e1e44942917701e2416c6ef85bf1e1e45147d482cd2501451636d8783011a38748fd81bf228a47cc70a91890a0613ec295878f1d46337a942d0bf23ca35143c2901320da1e04701928b0f0602346da9285206e3c3c8895037a3ca1e0c6a287852026380c836856f20e202343c086db251642fc6da92850f3640dc327911124a24a8c95d867f0d06330481a8fa90dfa1e3c88983b9077e08c4953852908ee38f463e877d01a2356c76452858ade41c481b864f0f22194488886db0b7e4a1495190351f5219fc34186fd0dde0ee41df8e99203e3bbc9539021193e38f46434db58f0a1e0c8f290711b6a193c3c886510f021b6c945808d1ca20f5c70e91fb037e) (q (ReplayFast.packedGroup 6 0x1e4c8498791060e0b6c3c98295203946361f4918d0ede1e6a78dd0131c8539ae7358f7c9a6316943c192230b261e1480987930222385c3cc87cd05b6033c6988f1b03b63cda698c7832446081c3c387cd1a613c3614a8d5ea41f1de490a5287a40604c4943877ca4831e6c0d181a11ce64902911d0130f2604449114cfd9a7e4032911d2231c2e1e6480987930f060b6c67e5223a0261e4c0888783011a16949114d318f06385c3cc83d107ae3944809879305b6461488b87911a623da43cd4df9852a37e46af91030f35488e3c18e170f320f5c809879305b6461406792230f2148867588e531e51385e809879302221e0c0468e1720261e4c9109075241e0c24771901d0f0608442d391871e1a393474e81951f1e033c6248c110f060844809879306120a7c634879d190a466270bc5a70f1148863c1808d241e404c3c985a70f12045c3c0878304223aa490792211c2e169c3c08f852242166c3c25121a0261e4c3c4811706121e0c10891211e463c046dc91b52236448c3a69100a243404c3c98789022e1e0c6dc91211c1d3e16907842b2443404c3c9920f0f0608442d38789022e1e0475490130f26483c18487830422488421985a70f12045c3c08f2323694886910859b0f0948863c1808d241e404c3c985a70f12045c9108783241e08443c090130f26169c3c481171b723c048a78f850f360f44728878f0ed243b43c1821120261e4c08b878721e247447058503232e3864722900b0e72413a705c783042244f28dace39071e46d43c8520f8f06483c10592baa2ff1e1c8e18fb722fe3542653ce8f18e61e149448dc91e26058c6534dcb8f061e149448dc902c2372a925d24b1c153f0e7e18e0a994b32947054f599eb2382a60dcc1b1c153dc67b88e071b062e049378f7aa47f1cc42df8e46990b19643c8520fa41e404c3c98783011a044473c92030f02169c3c48f011ff644f27c5c2d11ca5488e80987930cb20c2c911520f8b56483a8aed15d1f01483e80987930f06044490787690eea1e6c3c48db9044a166c3c2520fa0261e4c08887830b4e1e2487c8e7723f53fc657f8ff09deb27549305295934236228c9c783011a043c71e91931c1d3fc67b88ff0a02720ac80951cd9392271c8e69294a0271e0c80982110f023bd48698563241d467e3318e569deb1e0c0468ef50f06404c8cf879907a208447c58c8506ca48fa642cc850f06404c8cf879907a208447c58e0f1cf2468c3c08f231dea3d04711843320e233047d4878f213611f489b90b90f0a334c20c81a31c2235243c88c7d21d2389c7908c77196e1df263ecee10eaa31f2838c781190a468c3c190130422467c3cc83d120e210cc77a8e79195e3e2c7078f231976354c66985a50b321e140ea90391b720ef4921901f0eaa4402642cef50f06404c8cf879907a208447c591a3190a1e1c7d98433083642e2642c7832026467c3cc83d104223e2c77a8c851f670e1c85c4c859dea467c3cc8c8505b60b4c84d878320260f447d982111f16383c8d187811e463d0471190d5086635243c890b9082a334c20c879b1a06353c3be8d63187a3c847148ef0990b3bd43c19013233e1e641e882111cf232bc7c591a30f023d0471190d51f5232ec6a9923f0f0608441e88e0f1e4610cc20c8c850f0a35dc89b810f234d468e18a9012a41f483c3c44c8583b6033c0878789235e4a8a681c7990f063ecc6a781a318721e1489b84771c7a1e3c16f80cc9f671e641668fb31f52043c1f787890b261e1277ac783011a1e043c190131dea434c2b18d029deb3bd43c291110f06404c8cf879907a2084470787811e4641546428c5905a6468c6508c3d0b261e2474e8d03021e411470f912299431e146a78ca10eaa35746cb80ff021e4aba8d1d23123453bd63c190130422467c3cc83d11c1e1e0481a81d51dea434c2b190389deb1e0c8098211233e1e641e88e0f033e1e048888f8b1dea40d41f6923f08660fa43cd81d50346402c7919055190a43543c182d31d3a3f8c6a78c8f20b63eb486b84dd1ab93bd63c1808d0f023bd43c48783202608448cf879907a23c8c18a810f206636e41dd91229deb404c8cf878121aa1e0c108879907a21b6c2b38f23062a415481a8d5d1b2e44ec2718ef5021e4a3c3c391af2545388e2998e22a31b46bc94f4e238f06404c8cf879907a2084471192030f020234707918d0efa0dbc642905505a61d546ae848f24ca1e4461e8e752461435625d90d49c5b32847169026a1ab1e048bb87832026467c3cc83d10422023486a8e0f1f663aa476d878922621e447d38f4f21ae35727a7c7830f3208441e8808d1c1e45dc7d38f4ea26345dc3c1919f0f323b6c6dc9013042240cc3c4878107a2023486a8311071e448a76dc7832026467c3cc83d1042202343c091771f66383c2758edb1b2e3aa486a91310f221b946ae4f4f8dba3572898c78307a2084404691771c1e44c461e92311942353c1698cfc9db73b0476d82ff061e3d3a7d9cfb30f3139ae7c1893722b13e9e1088f25061e124c6cb82111e4a3b6c17f8f4e9c5b365c6ae4f859f0a1e228cfc819233d448e3c182111c1e402c87684331c2e07cc73b8e712202446a8cfc783011a404c10885a70b361e246818e9d0f0a043c869821d25721e043c3879b233e435c8918791222238b47af877d1aba3e9c90190d50a06) (ReplayFast.packedGroup 6 0x354a7b5c79b1ed60fa440f8784a11b41741ea8dab0f0231842b192470efe1dbc3bd85d70f361e4c7cc908d18d21e440f782951c6e38e48b44f998f36150c793878703de3d7282ec3d51b561e046308563248e1dfc82e85430a7a3c9c3c38d53040607bc6b78f9921e61e4c6fc876f1c6e1e6a6fcc65920b61e448bb829505b6367282ece5107a20f546d58cb90f02158c923877f211a41743c88203048a48443c3879b0ede3abc6fc8792a0bb318465c8dab248e1dfc1ea8f990f2631a40f7908d0f220a5482e879b0ede416c8bb82db2222407282ecf990f26491c3bf908d0f220a5473983cd1c72417471b876f09be416a846c7810dca124c82e4c6998c21e046d583d1248e1dfc1ea821518d2086c3cd908d185233546658e3722d21b9487a4c618f0232e46d583d1248e3c3c1208c6103d608543c3821b042e150c8468d8d1852060c66a8cd11996309c11b823907d24aec61283cb079a434c7cc8c69214a1e4a612c781248e1dfc3bc8c24a5774aec7694c258db615ac82e84df20b532e66d581b503820f4492383d707aa0fec65c8c251e1e090463081eb1c2a1e6c6dc877b0f2642e466a904318920c6478e8781042a3c9c10d8217211a36340c18239183e3074800906a9b7330941208f0f1b724a8a70acc2504823c3c6dc876f254530961ea8dab19720fec20183d11ca2309470a90b90f02158c7938f69195631a265ec791248e1dfc328923e9ed3091c1018f68984b335485c4f698f0e491c3bf8f6918d21e447578c24995736e41fd8dab036a0f5c1ea82030f0232ac6a98cbd1aee36f2655c56303de0fec668817702e238543b7905b103e3b542b192470efe1dbc82d881f0f0a19643c884030ca248fa6dcd2470efe13ac3c9840322ee36ac3c090b91e4e36e43c882951b393a0e3c991110cb21e4414a8d9d1d0640ba8d7d2470cb21dfa7ccd2470efe1dec7cc4dab838628ac0da81c107a2491c3bf83d70f0236ac6dc8791235e100c20283fb17be32ac1238651184b367414a879299571e046d58c531b722c2c3c885631956164c6de4cab8f0236ac4e489e118a6265c65592470efe24d45f78f0f18c207ac3c38c69042a42543cd821b042e420c8468d8d1bda05fc4d09295184a309c61189d5047244bc7488a3723b23e6482d929f0f2645dc14a9239222d476654b8a671b1e28ec7ef8e8d1faa3ef47e08fe70f36491c3bf8787212a24d43bd87790f262df492582951d020dbc1b68eff135e2b7486189b720f227446ed8a331fc23a548af91d919663a4c86c9159148a355c2ca8904a35f1e046d5856319560f4492391af1e1e090463081eb18d208543cd821b042e42346c6817f184e08e41f492bb1da6495c3bd82db0f25495e923877f1f323b7a8d7c7811b56314c6dc8791036a491c3bf83d7235e164c92b87851cde05cc0b78651247f40043c9829505f21e4c80e902f0232400418b8f62a4431e4c1e8879b0ede491c3bf83d707aa39449078e1d2222195c71c86e1205e48841e651af98a606d41fe85931b79495e3c38c530f0236ac2b181b5248e1dfc2c98dbd24ae38948d7879b0ede31a4398923f048e33dc8888657240136ae2a18daa98c7318c62d8e32a27f207c82d526795ae499a634c7870b7e1e1c923877f0ede1cc482d84d720ad36e63c092470efe1b94249905ea4af495c3c24e378f023dac7ae8e7307f638dc7938ccb21a641741e6849321e9466e3c4820321f13d1e7a3919b0791385e3c384ff0e8a1b543a886e121e642cc722857521da44d482c903121a6083c7578e6d0efe13648125201a14e38c47714dbf8ae21e141128dbea3ab0b3475f504d8aee413279dc79b1e761bd48ea50bda17a3bec9004d739ae63de28aec9d124fa26e2938d2710f01401616f90049b8338942bb85711b8243ea75acc8d019d45667f78fed148a3e0c7a19158994f329c8f052478b3e404a94cccb313424a628c7cc21019d372671e8dc8a2ab45543c251d7885a475a79ccc931e713f663c890eb1616376c51c8e851fb23f5483c8a331fde3a548c7915f1966491c75a8ad31602420461f8f8322b934c6728870320a9422e845878ea0271e0c04690130f2634c43c481171c2e1e646dc8c691e661e3a634ce170f32404c3c982db0f06385c6988789041631a473c90130f26045c819905502d244fa6dcc7831c2e1e646988789041631a473c8e0f2406404c3c981171b7240cc86982fb06060c1c3c88c951f5241540ea8f4102d21e1489b8809232532563c086e50592325289fc7831c2e34c43c4820b18d2383c8098793022e40cc8698db91f523e8c0ea913f0f0931a63c1808d1c2e1e64809879305b644443c18e171a621e248098793022e1e047fd8db9041640cc869901d18d2390c1de87911da63c947c685990f093e360ea92191ab931a688890130f2634c43c48117203a3b8c63487831c2e1e646dc8c490f023fec1eb820b206631740678f8d191a304407f8e4122ea4402911c7311c3934c680987931a6204449114d318ac61e02911ce170f32404c3c982db2446164c3c25223a4461e0c6988e17037e41547a08799040e1e1c7d491af1c4a424c901878104161f3480987931e360fa48c687910f363ae406486e51b0a1dbc91f8e3d1aba41843be905b236218246878cfb20de1224858900719c24032849c7831a621e0470b87992026))) (q (ReplayFast.packedGroup 6 0x31fc3cd905d07a2491c3bf92a30b7e29a43c385c3148a1e1478f8f0f135e306c54b91af126a2fbc1eb83d51ca2389c8aa83fd07fe0fb41f78bdf1dfa368c8418ded1be6485463992070f02278432c8563239a428c3c88b0b0b4a4af44ea8ddd21d647044828a2b1d2237544d0914d1aae28ec51b8fe7136e49f47438e8513a23de47468e951bb63e0c7ea915f14663fb47be8ad724ce3a4c7f58f751fca2c0465991f71aea2b4c574927f19362efc652cca51bc2354c8b181750a061b848304c9ba48e1dfc9078ee5222219447668c9b205d485663f879b20ba0f4495185c30f0a0fbc1f683fb1c4e16fc78f8f0f235e0f5c1ea8e511a9e1e042b192bd01423e6c73792191b8a312c6a992151ea23ba47938ccb079a1b6c83052159dca430466392150799455640b8c7f0f364174923877f25463c7c78785c31b7a389c2df8a690f0e29143c289af152e46bc49a83d707aa169495e8ddf120a28ac5ef914d232a45548948e691f7a3bf49038ded1baa355c7748df31fce37ac5da89b713ae498451d8e871d1a3f544f086591d221e445858a3721d63a1474a915f15ae3dd48e0927d1f96376c5198fef1f8e3a4c7c18cb31efa3fac8b64fc78f0a4534923877f22aa3bf46ab893524fa1e046de920718be3ba476a80a50f0e3f1c7bc90c9239a1b8466291fb22223e443288ecd0f2649e464f82db202e358408c8fbaa3831e044cc912b2382149c3708f2720c145b6569926716023f941e88bef1836368c3cd83d723ee35d4574916d24fe4aa28b6ce27235e491c3bf83d70df247ec88886511d9a1e4c93c82db205d49fe57e927f1c123cc457c8c6722d931fe923877f18fe19443c94c7fa0ba31fc89f85630f0131fe63f878507d24174923877f07ae19643c892a3052a3c3c78f8ed50ca2443263fd05d18fe3c3c9515233a1a648cc3ab87910df63c3263fc78507d20f44923877f1ca231fc7068ee524660b6c88886510f220a548174c7f87aa0f5c3c283e9236e3b5418c9000a36f06848db4ff59fea1e4a82ed2470efe196482e87909e7f1e4c79f803918fd4176923877f09d61e4c14a905ca35f491c3bf91af0cb21e428d7c593235d3a5e3be803300263a5a8d7d2470efe19441e892470efe46bc3cd8785244608b43c39095048208cc1188f0f07d232e44e381c3145606d40e08bef07ae0f543c98dab11d63acc2d2890505b6355c06780cd22ee046460987810ac6416c410877917be3c4470e89af1ba6491c49a877f0f0e42548418ded1bd636244ea89b713a2380451b912f161627848ec4dd38cb21dfa6d5d1af0f361e4c3c283d7052a42b63c982db1dfe4002911d223215a0a543c950ada48e19443bf510d8f260b6c77f9000a44706d48d7879b0f0a0fa476a83d724461e4c16d8eff200138767478f12a447491c328877ea35f0f44923877f0ede46bc32c87910ca21e4c14a905d24461e1c3c082031c3a32e40e18a2b036a07041eb83d50ac6416c787876f14d21e1c8fd9067248e1dfc3b786590f2219443c9829520ba2c2c32489c720b61d743ad8c1b176e0b6c88651afa35e1e4485690e30b7e1e1c3c086e10b863c3c71c8dab0ede32e40da92470efe0f5c1ea91110cae19443a18793052a374c8178e5321ca47a41fd912924f2326483351e9879a3ac42238f291c4a1c847694dd3a48e1dfc32882db0f254176923877f0ca21e4c8bb82db1b3942b62b18780a35f1b943c050e38ede491c3bf86510f260a54328879322220b6c6ce8f9521c536ae1e8876f1ca236ac39892150f0136ae6d58c1b1ca20f448d78b0b0f2242b43b78cb9138e070c51581b50382491c3bf83d707aa1e1c53482030f02483c36d856b0ca23b94397879320ba3c3c83382db221b1e4c14a92470efe444432b8a9716fa2fbc6ce902f0b4a043408c8f0f0b86455416d8905248e1dfc886891d0f0a374c1969279191a326c1ff83fb07da03347378d4f17be304c8f48d6301ca368c6a889e11b1e28ec2e18a451d0e3a347ea9247126a420c6f68785229a355c6f58d8913aa3a4451b8e851d2a457c9338b01187e1dfc7aa89af1f2226dc3be8dc713a200d46d68fc51bb62b748e18f79146637c45688f831fde42047be8e931fd632cc7c051df8f0215ac36d876f248e1dfc37e8f910d8e477a7aacc130b861e1478790bd1df6058c7aa4eb59d6a3b8a82ec6510f26416c8bb82db20b936ae72883d1235e1e443b792470efe36ac3c382030f02483c2b586510eba416c3c9917705b6417614a8d9c9b5739441e8876f0e6248543c052238ede488a65cccb91b56491c3bf83d50f0241743bc91af0db615ac3c886510f264ac46a98c6124461e1c101829505b6491c3bf8d9d22ee416c2e1878507da377c7694c6187aa36ac9588e510f020f4482e920f1dca31847ae879aa5631e04923877f20ba1b6c3288793222246bc3c8856b1996335c79392b10efa0a547904fb99e4e3ee282ed05d07aa36ac65c878118c206d4923877f07ae19643c88c63211a150c7938f990f0e354c2e1817919861e14328879305b648fa846d2470efe1e0432c879120ba0f546d58cb918c2158c846879b242209147b581ef18d24472846d2470efe1e0484686590f2241741ea8dab197231842b181b50b8633446b783cd052a19443c94d6f8f020f5471c838920c238746a9872d1ade3862668ccd11946) (q (ReplayFast.packedGroup 6 0x1dfc7568791052a0b6c9198caf0f363d6c097813306de44243be9055082638e43708d5f0916165c39085a9079a364c758816702be064c0cc902d0f0a430486e8eb91f72354c3c38ccf033e407c60b8f0f03be455260bc7851cde305c8334c4b85aa48cc1b685a720a9427e84f8c4b05aa48cc1b685a720a9427e9198c318b26169c6184c4b9896427c328877e9aa748cc7538caf1aa646b42c98784a13f167c8094c4b9896491c3bf4c4b902e1e3c3cd8c4b22ee0b6c7539203213e3ab43c8509f852a4072625cc4b1d4e480c7568791213e416e14a82db1f29427e7ad909f24663a9c657905b227e3c3c2df8f1f0f0e313420d8f5102621df43aa8f90995f32bc2d38c589ea31e148d68d52989b1e049018433189a3d4471c8cb11f72418284fc209041a427a625c7811eb63a9c9018d6d18961b8475690610f220a542c9878505b63e548d6905b1aa63c3c2df8f1f21423c9c9058f50989734946948781240604c40978c4b18a21df424584770bca164c361902d0a6e40a46768d0519b233946e84f5b9eb61dbc3cd4dd19ba2148c84b85249eb73d6c1f485930f093d6e41092331e6d3a9e75385930f093a9e753882124663d6c3b7879a9d4f169c753878105b648cc79b85630b4a164c2cf87851cf240f488f87e503b2076c8bb811b0f0e39f482d4ea78f0202343bf80930efa122c6d082db2466164c40b85a70a021e147c88c591f2e38e41b68f9b0f1e11dc7538f3d0f2247ac14a82f91dde406464b91f1235d447e88f903ca35f09ec13c902ea2ab416c8bb80caa35b48cc1f685a71e6d48ce91991ad033e164c3c251ada35a48cc8aa877b0f261dbc3cd91af07ae164c2cf87851b8a08b41f4808522523c7420f8e0ca35b4554919876f0f3646bc1eb83d5038e07142c98785045a0fa48d68c83225148ce91985930f0948ce919905d07f6100c8aa87790ef61e4c3b7879b248e1dfc1eb83d51d66068492091b72172331c7414eb3a2aa1dec3c992470efe3acc14a86590f213ace759915520ba100c3b7879b0ef646bc1eb83d5215a1e442c9859f2512489479c8e3b1ce602d49438dc4a15b3acc8aa876f0f361dec1eb8593215a4892759d23307a2491c49a877f0f0e42548418ded22aa1de482e836f135e37cc1b68add0f1e0d941fd840314ce2fbc3ba8bdf0ede3d646d1877b0f261e6c7408bbf16fa46bc1eb83d51d661e4458582951dfe430c3c08c1520023bd44ea8eeb1bba26642ed85a50b26167c4d08a97120a291476a8a2b136e355c6ea8231046628ec4e8927d1fce3a1c7008f791d1a28dc6ff8fd51d0a28cc83c8e951fde457c7498cb31b52431c62581511b8a44bc7cd811923713bae7758e5b071232b2759d2470cb21dfa62ec77d01264862919c3d1248e1dfc3c391550ef241745338bef0ede1dd45ef924b0ef646bc2ed85a50b26167c54b92330cb21e4279cc7850f261e6c94492251e3a400479c902ea4671e141de83fb08061e4c3cd83d707aa42b49198c5d248210f4888902e98bb1e6c3c283d507ae1e4c1fd83bd215a48cc1198c5d080624d43bf8eb30cb20ef43cd90ad14560dbc4d7890521a60db456e8f410f263a045be8b0b21c6021406780cd1b8a30bc71e8c13240644bc29b8d710f02434c84a8c150dc227847c88dc71be1438e1de879b0f263c74888902ea4671e143cd91b71da941768aa876f0f361dd482e8ed307d2164c3c2505da2aa1dec16d8792a2ab491c3bf91550ca21e4a8aad1550236491c3bf905d0ca20b6c3c9505da48e1dfc63fd1110ca219647fa8790a2ab491c3bf91550ca21e4a8aac78122aa31fc3cd905d06de48cc871920f1e1e4a8a871cc7f0f36417478f92a2a46739441e892470efe19643c887310b7e48cc871520f8ac61e1c9079155248e1dfc32c879106de0a5463f879b20ba46bc1eb83d5227e416c3c291fb1c720f346688f51240e333480090bc99a3491c3bf86590f22483c14a915506de0f541eb91af18fe1e6c82e913f20b647ec71c83cd0dc21e1c6688ee91df636f48578e2507fa30d47668ee51dba19ec9104c358f221dfc61a8c8d1a9e0be4328902ea3f71e1c923877f0cb21e4414a91fb222219448b78f511d9a335c3be520f9ca20f44923877f0cb21e448aa8c7f0f3641748d783d707aa15ac90786db227e416c7728731222219447878f1f1ea23b343c3829522de1df466bcf0f0f0a335c85e8f13191a36f41fe902e99af1e441c48cd71e41455663f879b20ba491c3bf92a31e3e3c3c2e191551b7a16fc8d7878707ae44a49038c5f18a6470432c8ddf0f0a3b5416d8ed3217205dc65e5155a48e1dfc82e8c7f254645548e089af152e19643c88b0b0b4a4af414a8efca38319443c94efd8f3616fc53485c3148a27841e89247126a0f5c3bf878507de3bf48418ded1be60fb41ea87870f0247344ea8e91145628dc7428e9522be45344828d571bd626dc4e88ddb14663fbc7498cb315a6428c51d8e871d1a3f546ee8dd51fce2b5c7ba92671fca158c78f8f0f235e39448e0920f0eb6477a8e0ca2b07fe2f7c3c283ef07da0fec1fe8787148a0f445f783d707aa2efc8e08d4f20023e6c73780cd019e37146098c2b1896354c904838901c6039483d83cca3831e1c3c091cd13c2306c6d18a690f3631cc90390eb23822c0493e8f791f063df47f591f71aea2ba493f8ca4a2ab) (ReplayFast.packedGroup 6 0x37ac7a18e911e0a0b6c51b8a4317ba3f7c74290d91b463a3474a8cb31af23f546789273159a499c581924b15c630fc57f8f711bea3fac7be8f831eee2664636858b22f1372e3c9811b1b96478284fd2330f1246b4381878304061e04800879120261dfc37f8701105a394a7c5c7931f2a3e2c8174e53a2221e1c39887890f26046c0cb82951b3a40ec89a902f05a2394c2258d20a35b48cc3c481970e06404c3bf8e4d0ca21e4a800c703202619643bf4cc9841a3932622c0cd0fa603427a1c9b91e8649f27f4d0d30ac640ea744ce890f093f163c084fb1b0d36266c790831bda355c6f58d8913aa3a4451e8fc5137227446ed8a391fbe3a347ea8ddd1f823f9c7bc8f83146a3f8474a915f15ae3dd49338fd31fd23f147bc8f831efa31147a18a449ee31e4c7408b7d1ee14a0e37291e10f21384e70992829aa73ffc8184e13a0263b3c271877f0b46404a941c10f248e40ec94992831ffe1d5a657c20f186240c2753d233206138863c98ff71c421e4290fc79305ae487a618c2251c2d49de9238789204a39dc3ab520d8f0e1dac398844324193cee3c3843f0f361cc43b68f3a9c2f404c2c68784a4e3491c3c4810f20654a0e80985910f0931b66928d2b22a133c65698fce9a2312bc6884e2d89fe404a649cc931c59341e683879a994f329c3c94d119a2233c2788cf110f31442e264910a9c6b38d43c95047a08e1e0a817d02f0f2531c66388c6c9a333464809510fa21e404a6f2cde525054ae608792b90f36453c3c39033202613fc75487990d761b0c7228cf324e21e4470b91849cc33d0c94a51c3a3863edc831516b85b63e8a826d0251b4244f2887d10f0f0141d6102914e9e7f3cfc3c94ead8f02159c756509ba13641d43c9515d9d0a3f845228a331e8645746ed4fd39bd63f4c8ac5299901214da77ac5a90f1137ce56e8fbd1baa3f9c6f98ef514763a1c7468fd520f227547488a371d0a3a548af92671fca35548a892991a653a963c4811b1d4949ce56a8acd15d649ca64cc2db23553f3e5748ae7240a2b327eccf791fb148ce2cf87830b4e1e649198fcf0f2542763cc82cd213936463c9811b1f2a364464c8e5e99e31e1c67c8cf11f1241327e7d2471f9d3cfe16b82911e7d372e3c18c73010a372a653c295194d3dde49a87810efe3ddc8b58dc69a671e3c56e8fb71a6535ce8418ded1be6275474889a1136e27446ed8a391d0a3f845218a351f0645346b94fcd94ce420c6f68df31dea27547488a3d134226dc4e88ddb14723f7c7468fd51bba3f047f38a331fc23a548af8ad71eea499c3c28a45229a43646ab8fcca17742ec3c08e191a5346a46948e60a05f40bc3e98d90a3c31e4c14a91e09fd33fac7f492769cf330643c85047a08e39e2919d111246630c47538781248e1dfc40b8caf0db6164c3c285a524063ab43c88d5d09161df470985a705b61ec409882951b2e48cc6a98c591992006c066900104de0ee480f4caf9d4e480c923877f102e3ab43c89233195e164c3c291ad213e38e41c48f91246d427e2c987850b4a205c7539203248e1dfc7568791052a0b6c84f877d02621ec47098f211aa609bc80080cd1e8f006c00c8eeea13f2efc60d909f17de169c5ef8da31e8e2ed46f088171d4e480c923877f1d5a1e4414a8f9b1896007c00e8eee9897312c56e878f0f02491c3bf848b1abe205c7c885930f0a48cc75392031d5a1e4414a82db08ee41bc8c88fb7148a167c51589e1135e24d42d28905229a37946f68df3214628ec74385a71e6e389481686e11a9a3ae45348e8d1a9645444d089b713ae3a4451b8e851d2a35ec56a8aeb195e46b43c391cd13a2376c5198fef1d2635e45688ae716063ef47ee8fd720ee3f940cf90551b663e5c3cd8f5b16fa416c7fa902f152e45dc7078cb3254606f45668f0f15c639bc65480a116de319c33986712036439c8fa4f47a4661e0440b8ea72406491c3bf8ead0f220a5416d85a720aa32bc3cd83b11e8e1df47c886e11d62357c4d7909f248e24d42d289050b261e148a68de51bda1e043bf88171d4e480c7568791052a48cc6578f470efa3e44370848b1a9645444d089b718961e3c16d847720de46447db859f145627846f990a314763ef45228e871fba169c79b8e2518362fbc5ef8da3235a2efc56e8b0b176e3ae46f0878714d2473474689d51fae3a4451b8e851d2a35ec83c91bd152e457c9338fe5223231446ec8ad113a2362c5738ddb24fa2c0c5198f79187e3e6c7f78f8316fa3a4c7be8cb31fd647dc6fa8ff09f37491c328877e9e8f04c47a38f209c1f2b7451589e1248e24d48a68de51bda37cc8518a3b1f7a3a1c7ee8e8d1fae3a546bd90790f1e480c3c0877f1d5a2c2c3c88e0f1e3202643d88f9b18ce36643be90eb1bd63e444db91fd0dc22df483f51bd8406046c8de51199abe26bc84f9247126a169448285930f0a45346f28ded24663a9c657912b134226dc6258add0b3e28ac4f08df3214628ec7de8a451d0e3f742d38f371c4a3ae45348e8d1fae1e048d68787239a27547488a371d0a3a546bd9079033e2efc60d8bef17be368c5db8de1102e1e3c901877f1d5a1e4414a82db20aa3d043cd8b0b1aa63d1c88c901f1e4240646cb877d23d6357465b84771ace0264676906f1c1e42dc8c882031a8e2a5c806904920fe209c5be4d5f8f02205c7539203248e)))) (q (q (ReplayFast.packedGroup 6 0x1e647fc879b20ea1e1c398830b203a3b8c8ff8e251a621c248c3836d077a1e443c791bf226a34647d1923d03be429c6758cf92056168476b4f45a026491c3c487030f32426c8ff8e251ca23fe43cd922d1a621c1c73b8f45040a1f6c3c087870e62193c888867d0cea1e4491e8f29237e3fa41de83b7221e0db47688eef0f1e42a48f58fa319f93d1680992470f121c1c73b8f450f0234ac716810f229e452485487869e8b404c3818799248e1e2484d922d1a621c1c72891cb06da1e043c78e2d021e3e8c8189149219f3e7429b513d8f1230c48df4e77a48e1e240878e77248e1e2470b913d1c72404c3c086db0dc21b9436a84ff0e96433c2c685a10f223d148c290750f0e1cc47fd913524e246fc75090b323ae30c43c78e510e12160469e909d18aa39c43318e310a9a3e247318cf51ac63bcc892808b23913fee92387891c2e39dc3c086e10daa454480985a1229a241483a87871bca26842c68f450e62305453386e50f2246147fd8a291f7a29148678bdf16161d2c27f86db13c22a648698197135e313c8518a3b1d0e3f747f38e8d13aa352c7ea8e91195e0fa48ad89b7146e2fbc8b891d721b23a143c78add1ca21c242c08c75235632646598e9520f242741698b7b22be49a49338cf11aae36cc8758fc315c647dc5668feb238639aa6d9c3e91a9e3a247838db2a0eb41d43c44d4ba48e1e2473b878120261d2c27f8d4b047e3cc43aa8eaa9e63491c3c48e171cee1e0437090130daa352c87690b3153216345228ffb145227848a88197135e313c8518a3b1d0e299c7468fd50f0e30544ea8e91146e3a1474a915f24ce16848a689051bca26844db90d9196633c45818fbd1fba3f9c56b8f751fca306c8698f45219e2f7c37287910db62efc3a584ff1ca21d447cf8bef0f1e2b747988da29a97491c8098e770b421d2c818874f23ad3f367e68de09e634614696912d1f6e42d45668de115c63cc416d83071f6a45ac3368d3b0a6e3504794513b9a86403a73bd2470f12043c3cc8781219f491c3c48ffb219d44f6809913d0b461e6289ed2471c2e44f43c4874b2026203c0878e7722b6161c8eb513d8f12043c83a4e77a48e1e24809880f021e1e0437086d50e961b943c8858d230a3d1473b90ed1d4e1d3c8eb4e778f0e1cc48098ceb216634f43318e569d57491c3c4810f20663aac0468e7722793aae88892470f12043c8188c310f3640cc86990ed20261e04755913b227a352c37086e50e8616843c8918521fe43e4325902303ea3d8468f90b29d571e049238789021e40c4618879b2066434c87690131b42022c812877d10363aac3c28791229e3d247ff91d30daa1b848598d3d233e46128ebd2470f1208143c387810416043c80991d70daa1b843728791230a16347a287310c96427c8768c312166474c68f509fa13e475c92387890f021b943c8810f0db6461410782050f0e404c105858d1e8a190c93b8bdf21fe24dc325901522221cc45228a9914ce28a44f08c151b1e28ec70b914d120a379436a86e122a24a544ea8e91146e3f7c7468fd513422efc71c8fbd1f823f9c5f78fe924d626bc4db89d11bb628cc7f08e9522be2b5c9338f751fca43646598cf116063b0c60d8da31db234b485a8de11d7a15dc77b9183204a1df47e68da1200a36b402d8b7b20060a54342868122d64a8275ece571c623af276cd2470f121e048eb91bf032a066c0878fe9213e1b943c89185041e08143c39013041616347a292770c9643fc88887310dc238e470b8ed91d3239146b2857520b240946d090212216038406d82d3019e30847b19055051e32d485c4ebd977e34b438b90b51e52378475e8d411a72424429b878f15ba45ac5bd8dcca4ef168c8094ec3a48e1e241028e1707d21e048eb91bf032a066c935810f1fd21e1c809909f0b1a3d1487f86e50f22444439891850dc21b5471c91710f1e3b0c93b8c7124f2408466d918b231e353a93bd2470f1208143c3820f021e404c6d0808b24ee1df42ba8dbf08ee400c6d84ec3a48e1e2410287872026192c321820b0b1a385c3c0805b1d321df435d8ef708ee395c7618e310a6e34ec2f78daf209602ac73d527998e20fa40ca819b2042462c93c845707620ecc63c927b203d49e68108c7107d2366c93c918f85a6463c7fc51d7a13e491c3c482051c2e1e1c3c0820f0416043c8098e131e92440c3ab91d7237e3fa43cd91111d8a16348808d5d255a0fa42708da1204231c493c82d322cd427e768901298ff491c3c4810f0eda461287fc65121fe3b7a90cc79b0cce34f2827c5010a961df482780932016486276fc6511dbe31fa8d6c74f235a20b4381909f1c56046c77a8f0b20021bfc3808e510e8244249198f050b3a1e12715d2330f1144263cd90130efe1e043c891090ac638ac729510982361e6c888878120261dfc3c19109052a36747c580c5208e1e1c89a8d209deb427c0cb8ef49e171c0c80986510efd46b638190130efe19443c9509f8e06404c3bf865124661e243c9811b213e1e6c8d68f0b032e40ea8d6d2330f1240043818783213e46b4101875317de1e243c9811b0f221c0c3cd8f3f15ba1e3c7408f5916fa2a645338a2b1f7a27843c08787182a363c51d8fc11fce404c49a877f212a420c6f6890516161bfc3808e510c921d043a7917f20ee372c88a8e611aae27540cb91e122c2) (q (ReplayFast.packedGroup 6 0x43c4f087811532404c68b8ecf1aba417c819923b1e0215942b08f57040a42cc514902522a21e1c70b8d2d0a6616342bb914d216a26bc52290b72565345e3c79111021e1e048098f5f0c12082c10290250f0e15dc6a88d170d7614c48d44f119982491c3c4810f22221e4c8b3879905b6407489e8e17077a3c428b3c5a3202530c68098c310b461e62618d2470f1220bc3cd8c311dca33043c982db227a385c1f4872722cd33064159075248e1e246608799021e1e047fc8e772026475c819903121da30c48268c9324624444913842f1c62193c3c886510cfe1a0c33c910f20123a6c7608e470efa3684284902510361e1410e8f611cae35a468e8ebf193e407c77087eb0f1e4ae48454c93a0ea3fe473b924721f23b943ab5231a09a491c3c4907519821e640878ff923ae40c461890ed2066434c3c08e7720261d1c32787912222194433c910f1d363b04723877d1c4a14249188fa919264752826d24720ea1e246608799021e3fe48eb9031202641347ff858d0f0938c66608799248e41d47fc91d71dca1d1c87c504da48e1e2483a8cc10f32043c7fc91d7206230c43cd90ed2066434c3c08e7720261d5c32787912222192c328910f20123a6c760877d011a1424826881b0f0a08747b08e571c6235a468a8ebf1926327c918842f203e389c14a8e1aa0eb1684809515ba48e40ca660cff91cee491c3c487731c253fe670b92470f123fe4660810f22b533067fc92470f12404c3838e770f3633043b68793022e40c483a90330f021e1c7688e9f19e61504698878f20063d32698c7030f320db416a8d309e9b404c38392470f121c0c3cc879b19821db43c9811720ea1e1c73b8ff92066434c76890a91e9a3d14728916b0a6e351c7cf8c7f1cf133067fc92470f12404c38187990e0e39dc6608793022e41d481990310f0e434c18587811da2065c7998cf321521e3c2a086bb22d6433a660d2470f12043c3cd8ff9248e1e2480987091cee41d481990310f0e43b47ff8cc11c4a48f487d86631a223d848098ecf1b2e44448134cc1a48e1e2480987030f323fe48188fff21da40cc86990750f0e1e6c3838e511cee33047e4878f032e3b443c08fc519e642a429f85390a823e4c90c8f9d0cd63d9274fd2470f12404c69685751d3d3fe69238789040a1e1c3c087db20261c0c3cc87070e12394473b8ff91e8248d463a879b0e6248b43c9876d230243b47f48ed1225a42a2916d0130e061e647fc82db24593fe680987030f323fe416d8ff9248e1e2410287870f02404c38187990e0e1c247288e7715321e4c5bd926b21da30c411f8fff0f36193c3b68791206a100479d8dc1241a38ca81acc310f3643b43cc8cc1206a1e3c56e836906de458c895820514ce082c51489e10f0e1e0460a8d8f147626bc62789d51d2228dc7ef8e8d1faa3ef47e08fe7041e1e6c321917f20ee194449b8bdf17de306c6d190150c9e1e64809914d213a0b4c93490831bda26844db89d11bb628cc7f08e9522be2b445738d630ace2efc6f0927319663a4c86c9159148a355c65f89049ac71e0460a89af210637b44d089b713a227846c78a3b189e27547488a371fbe13fc3cd90151f7a3f047f390a90b4234f4482858d1c62355c5228d6324fa3f646a7526b96f61e4c7fc92470f1208143c38781182a299c4f0820f17de082c51487db20261c0c3cc8bdf0e0e1c247288e77153246fc7f4926b1da233cc6c389af1eae16345228d410eda1ddc3cd8f5907d2368c66085a1120a45341698de51c9237ca6a0d2470f1208143c3878120261c1c38187990fb63fa48df8ed124d639dc85487931ff239446a0878f19c616847128d3b1c7a11dc783909d05a61df46a7808b01a202940538dd69a83404c381879905be3fe2671d24715321e241028a67041628a44f087870f0230546c78a3b20261c1c38187990fb63fa48df8ed124d639dc6798f570b1a29147438e8d1faa3ef47e08fe7215231b44d78c4f13aa3a4451b8e851d2a457c56b8f7524ce3f9429c8ecf19c6361c5bd87931ff2083c5f78f4517be39443c78add0b423edc4828ad1229a42741698de515ce268458189b721b232cc5668ae31a8238f423b8f0708e611ec3be8d4f1a12022c65480d1014a029c6eb83e90f36306c39890b51b46341c6f08f290dde2efa6ebd2470f12066c0ca90130e06394481a83bd076e193c6eb4d4185a62dec3c98bef0a6e36bc6a38d411832403c75b87911616455c1f48fc321d63a227fcd2470f1208143c38781182a27841078bef041628a43ed8f4520261c0c3cc8bdf0e0e1c247288e7715323fe48ff8d3123961e6c60d8e2506da0da44d78da30f1e458c89584ff1f46461c3c98b7b202a194449b913b237e3fa41e08cf30b4244dc5df8de7120a3f3289dd013248e1e243cd82050f0e1db43988e250f021c0c3cc87070e1243b491e8dc10cee44ec74f5187a0261c0c3cc92470f1234c41b682050f0e1e043838e5123961f6c3c78fa31ff21e6c8ff8e251e8a39dc8c390d31fd244d472187910c9e30643a492470f1208143c390130e0639447fc879b0e6247fc71287810fb61c1c384830b247a350c77190a70aee3a7a721d2470f12390c1838fb50eda19b491e51878f02404c27f82050f0e1f6c85485371a8e306480787910d0a390a7a2c7492136491c3c48f450f26045c80987031ca2) (ReplayFast.packedGroup 6 0x49b46648b6f1c7a3ca489c8bbf1a7e29146f08ac921b22b446598fcf1e6a2b749394cc99b121e6c7728c930f260a548888f8aa07736243cd8ee50e1a324c3c98fe7052a40ec91e91111f15487e64987931fce38843c08fff0f0e1e6c6c4921f21a6332489a8ee521fe1bfc7228cf71aa21c3c68a8ecb1c8e38d468d852f05ae403a90fcc930f2641e43c08fff0f0e1e6c6c4921f21fe394437f8e4520c2480e3c092030a0213ec3be905f0126475c870521f8f0e4a4c3c98fe7052a1e0470991e3071e0c146648ea7243e3fdc81790ed2136407c6cb8c5d1c32402c6be501fa03e3bbc64b8dc921d1365e3c08d9722021b847364fff992637b68a78792a49720646c4514f9b123f9c8a7859b0f09491e2cd8d89a222324c8ad87931b120a543c84d899b121e4a776cc930f263f9c77691609e6b324c8888f34a43f3f9c90f4e138b56384a79ac7931fce3cd2709ce131dda3f9c8b04e139c261e4a6c4ceed1f29479e7f391e69e0b3df47f55233a4663c1283ad0751b114a6694c8d88a29f48cc8a75079a0f2362281dd23320753a9e7538d88a207440c9234f8b9f163622752d2331d4936466c88d8898b331649254cb3a20632ca91ed23d1b1143b68768d889b4731646d14feba2063faa7cacf951b113b9e7738d889fcf046c6c45245847e3622828c1971b1133066609050a0bf417c3c04fbf9f7e31649224fc1a2063f047f35083a10637b2955d103255549b6881926ca3c708346c44e978efa020c74b5061a1fe1d3c8304d358efa1e0480e8e2d1a6931666608bdca337362483c8a2aa40b1dcc9025103a4662a626c4d2330f113b9638090fe998348cc66087889a27475c689505fa1e6417a664d23319921e228d8ce5107a2414271ece3d0f3533ce9198cf30f1138f638686ef1e514a6694c85371c7a3b9a7a5c7711c9943fe3b48e4ca40b1c0c72651dba3b61e0a7e9c9af1fa5344e3c385410e6a344a83cd0790236458283cc5a31dd9393672687809eeb3dd483c920515a941d62cd8785044a41d2782c78902363c12726ce4d21fe3d2a726ce4d0f06168c3cc4e4d9c9a1e648d887571dca48cc6c4879b2206466c3c34d899c9a1e646c4859b0f0936266c48f4b18b21e4c919811b1e09393687f8f4aa3633d2c8d890ff0f3146c68d88f4b0dc248cc6c4859b1c9a1e141018c930f26046c8b2903b23c61e6c7ff8fa91a4244447c54e4d9c9a3fe28d8d1b10f220a5464987929e9748cc3c44d899b121e6487f8f4aa29f1e24101914ea22b44548a687849b13362464987929b13362471c8f4b032a066c91990bb21a646c43c88295103216ac2cd85a30f0a1e0c08d8c6f1cee3b7c8c84e7782361b5437090751cee354c8768f9d209e14da8c8cf4b2176166c6c485a30b561e1408d878321a646c40cd81951c721e4414a8c6f23221df440c823f22c2426c8288e25232a397c75791b2a323046c40c8e2d0a0214dc8c88d3b20a2426c8b04c6f82361e4471e8dc918de0be4790877d1862479a790c79101263c846c08c449b1320648d8879118b21e4c14a87571dca44447a592331b121e6c2d5859b0b4643e43c190ff02363e548f0823f213633bc8ca4d898eae3b9491991030f0e466e2d185ab23361e0a85dc1971e954a4e3c0929321753d2e9198788a3b7476c7a54ff999261e4a62ec50118b9487e182921e9a534a4c69450638e1a1c3c8315161a2c23fe287fd0ff1ff13b7e76f8ff8a48f491c6c44fd3a48e3f4a756cead1ff14576923915c98b319447fc4fa98cae3fe26b9d2471ae53dfe7bf8ff8a4fb491c93e4deba48e37aa6f6d2471bd93c463248ff8a36319647fc5063a0c63fe26ddcdbb1ff1425684a8ff89f233e447fc5143a2863fe2873d0e71ff140767c88ff89f133e247fc516790163fe2949c4931ff1357632b8ff89c4319247fc515b8cb23fe2649c6511ff138b62458ff8a3af136c7fc4e138ca23fe2618c6511ff1330687f8ff89d4f046c753507582363a9a923d24712693fe6923877e9cef08747535247a48e1e2473b8ff90f0241d40878cc10f2630c4709879905b6475c7168c9322b6434c7108d5c98633304923878920ea043c7fc8e7718624a4c888879322ce1e6416d901d23623c447d487811c5a31645ef8bef16fa24148098f35230a43fc1df83bd0f1e1e4449b8bbf237e44f47d186550c8e47143cd8c1b1b46385c68b81df1b42033a788cf11252733043c992470f12043c3c08e7720264a4c6578ecf0f3638843b48eec9e23491c3c49075021e33047fc8e7718624444788879b0ed63cd456e878f22ce1e6463f87910cb224dc3238655177e2c245ef8bef1836368c3c982db1dc646c43c08e2d16fa24144f08a99202645ac8e28d171b4240cc6cb8f5f091e181c6fe92291b36082c3be8af50f0e299c70b8eb51b3e28a47d08c150b1a0f4c6f28fbd135e363c522916322564a544d08a3b1baa37844ea89b71d0e3f9c7488e8d146e3f54742907920fe2dbc85b875919d540ce9238e771ff241d44828cc10f262df4618878922ce1e643c082db1c5a043c8d88f110f362f7c5f78c1b1b4631fc3c8876b177e195432391111e6a196449b878f22d6404c8e28d171b42278454c8ecf1aba417c8df903324763c042b285611eae081467590b31452454470b90b71a5a16348a6922b216a29147698de106de26bc7b34d178f12))) (q (ReplayFast.packedGroup 5 0x3edc6998acd1f7e2b8c6bf8aff248e421e8438a451e0a37d2639cc730f02492c70c9147229e1df43c292891b5e4a628d6d1ad1b113d2e8668d8922861e3c36487931fce492c75290790ee23d2c72886ff0f02159c36d8f911f8a1df46aa809324e63dfc019903d188a30e48f087911d5a184478a852d1c5d49ce3c98d8924963a946f68a6720f228ac8a1878f219a3d2c3c08c1513c2363c51d909521061bfc8a8929513aa3a4451b8fdf255624146ae86db1c4244546ab89a122ba49b49338add0ace3f146aa8fb715a22b9c5818fbd1f8241dc93e8fe71d022df45f789af1fa63de47498f8319662b349398ae315fe3824695859b22ca29149228f7d1fd637d47b88da31eb20f0c8889217205e11048ca4d2ba49641d46c450cd8f2635747528ded219a36247a58e510da61cd46958d2720f21e042b38e45215234dc9018d130f0943366938d2b219a1cd469789050f263f9c533924b1d022df484a907914562fbc3c089e11c8a417c71091671c5a475c6899111222a1e4482b8e6523c2329c87691951b8e26bc220910318b1450e3c98fe705ae450a83ccd8920f248143c94ea5a4961e1c6498ea50f2537b6752924b9926492a8a7c59b1b11492e925879b229e1cc43c3514fa29e1e4a925c781249630543c38c931bd9492e9258fff22b61e427ffc79b1b121da464987931b121e047ff8fe720f21e1c3cd8ff71dca43fc72886ff1836391491e87110e1e418c3c28f891c42480c82b8d51226a15fc8798cf2a47b3fdc6c4879b21fe1bfc7ff87870f02306c7228e5119261e4c7f3923d052a41e47c58e471e5244e487685cb226a342c3c28fe920a2480c9499147215239b43be8e391b7646cc94c4f8b9fee36243cd8ee519261e4c14a91111f15306e60d8ff717de368c6c48ddd0b361e127fbcc930f2636243c08fff1fce0a5483c87870f36478c1c783051fee3aa484d92470f0a388475392931e3236dc8d8877d0e1e38b428091e721ce34d47364db79b6e384c3c991b323b63d1c77351478f0238b48a3901c9e3310cc78c8d909d4f324c3c98d891fce3fdc84d91e31d4e43b418282950f361c3469e8cc10e023e2a91ecc930f260a5460d879b1b121da491e8da317de478c182924b1f2a3a9c84d90ed248e1e1490f870d1a7a33043808f8aa47b492c6c4923d0b361e1291ecc930f260a5483c879b1b123f9c90f870d1bba478c1828ea71fee40bc6db923d21360b4418d8d4f23623c626eecfff14ce27846c78ddd19261e4c8cd8a3b1f821e1c84a908318da4a544ea8e91146e3f7c9558f7513421e6c6928d2d216a36243868b7d0f0240ec82889af136e27446ed8a331fc2) (q (ReplayFast.packedGroup 4 0x3f9c92591e320ea36227f3cc930f263f9c64987931aba426c8b04d5d992636242d587931aba36249258ea51bda299c7408b7d212a420c83c8a2b1f7a2fbc48291430f1e2b748668f4b0f02278460a8d8f14763f0472687690e963d6462c8e211b4644546ab8deb21a63e446368fb7252a49f483b89d513723a4451b8fdf22ba4aac93692671fca34cc6598e9321b23f4c521905124653e463c98fe724963e443c08c1513c23a045be909520f228ac70c8d2921521e446b691e1052a371c88189af20a23dfc7478e971ed9434e3c98fe71b12492c86991649c9b1e4c7f38d892496393486991649c9b1e4c6c4924b1d4a37b4533907914563ef47a58781182a27846c78a3b1f82425484190cd1c9a1bfc8a8929513aa3a4451b8fdf25563dd473f8bbf22861e3c56e89051aba3a045be8bef235a26bc6b9926d24ce3f949418f111f8a44546aa8d571f6e49f47e98ad11ef23a4c5738f8319662c0c6998acd1f7e2b8c6bf8aff248e382484352838f2636249258ea51bda299c83c8a2b1f7a3f9c7a58781182a27846c78a3b1f82425484190cd1c9a1bfc8a8929513aa3a4451b8fdf25563dd448291430f1e1b248d689af1ae649b49338fe51cfe2efc56e8e8116fa2fbc37292831616423c6ab927d1fa63de47498f83196633c45818c3f18e6) (ReplayFast.packedGroup 0 0x77685a30f063f9c64987929fcf))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000020000000120002000000000100020000000000000100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000020000000120002000000000100020000000000000100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000020000000120002000000000100020000000000000100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 113, 128, 169, 185, 188, 221, 253] 0x2000000020000000120002000000000100020000000000000100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ false
    have hv : Q7.OrbitH7.ext p d 110 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
