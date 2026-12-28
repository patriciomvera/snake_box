import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc8589310)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x121e3c272)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf55e3258)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14e86c)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xdedb636a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10ae0e41a)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3185309611021c41006) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd45a1340)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d6534a4)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfedf625e)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x15687c)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xea5cd252)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x150e9a28c)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11562326a)) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 10 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xcf597242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x128649490)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12e8ac)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x152874)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x128820)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x10fe18268)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12589a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13365f27c)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x105603404)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x2bd)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf05d93b0)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14a864)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x11be3026e)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xcbd90240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124e42482)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf7de825a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1706d95b0)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x12781e)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x142854)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10d613266)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b446885) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13065927a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1025fd260)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x158900)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xed5d3254)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1488e0)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11862926c)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd259d244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13c848)) (leaf 0x1e23bc68871))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfc5f125c)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x154878)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe75c738c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1458da)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11361f26a)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a885) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13f84e)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x108e0a412)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3105209411822042804) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x12c8a8)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14c868)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11ee3646a)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc9d8c240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a844)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12d8aa)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x108175) (leaf 0x14f86e)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe05b924c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13be704de)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x10c611266)) (leaf 0x1b634c6589b)) (.fork (leaf 0x13a23445885) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd5da4246)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13d8ca)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x130830)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x1578fe)) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x153ea028e)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x11662526c)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1762744d81b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd0d9a244)) (leaf 0x1111a5)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12964b494)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x153876)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe5dc4386)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xea19431845) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x111e1c268)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13a25449885) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xdbdb024a)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13466127c)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x107607262)) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c42883) (leaf 0x1fa3745e89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf15db3b4)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x14b866)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11de34270)) (leaf 0x1f23a464869)) (.fork (leaf 0x1ba2744681d) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 12 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xcd593242)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xe214426849) (leaf 0x126e46274)) (leaf 0x1161ed))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf8dea25a)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x173ee05be)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x142e7e284)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10e615266)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd8daa248)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13165b27a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x131832)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x2b5)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12b826)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x157ea8290)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x119e2c26e)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744d88d) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 33 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x123816)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12c6514a0)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x15587a)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11462126a)) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x16e25c49817) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12681c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x109e0c416)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf45e1258)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x14d86a)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11fe3846e)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f89d) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 28 5 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x120890)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122e3e272)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf5de4258)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x16c6d129c)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdfdb824c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13b66f280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1338b6)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19224444885) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd4da2342)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12de544a6)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xffdf825e)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x188f0a2ac)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1478de)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13683c)) (leaf 0x1d638c51863)) (.fork (leaf 0x1762744d88b) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x122894)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128e4a492)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xfadee25c)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x17a6ed2a4)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe55c3250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x144858)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x110e1a268)) (leaf 0x1fa3746685d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdb5af24a)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x133e6027c)) (leaf 0x1f23dc6c8b9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x106605262)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x63e)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf0dda3b2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x15e6b5294)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x138840)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1ba2744a88d) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(finish h)⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x121892)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x125e44274)) (leaf 0x3d83c0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf85e925a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1736df2a0)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe1dbc24e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x141e7c284)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10de14266)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a22c44888f) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xd7da8248)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x130e5a27a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1035ff260)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x18ff1862e)) (leaf 0x1021fc3085f)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xee5d5254)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1576a7290)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13783e)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 33 5 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xd2d9e244)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12be50278)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfcdf225c)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x1816fb2a8)) (leaf 0xe21a418829)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x113e2026a)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdd5b324a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x136e6627e)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x10960b414)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3105209411021441004) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf3de0258)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1656c3298)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11f63746c)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 51 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0xcad8e240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x124641274)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf75e725a)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x16fed829e)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe0dba24c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13ee764ea)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x10ce12266)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a27446885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd65a5246)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1015fb260)) (leaf 0x3a03c0700d119c33048050)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x18c7112ae)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xecdd2254)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1546a128e)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11762726c)) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 40 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 23 2 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xd1d9c244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x129e4c496)) (leaf 0x1e23bc76871))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x17def42a6)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe6dc6250)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x149e8c288)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1358ba)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x16a25449885) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xdc5b124a)) (leaf 0x1121b1)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x134e6227c)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x108609264)) (leaf 0x1ee35c69897)) (.fork (leaf 0x14621441803) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf25dd3b8)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x161ebc296)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e635270)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 50 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xce595242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13b8c6)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf95eb25a)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x176ee62a2)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1438d6)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x134838)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd9dac248)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e84c)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x104e02262)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x2b9)) (leaf 0x1021fc3886f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xefdd8256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15aeae55a)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11ae2e26e)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e895) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(start h 4 (by decide))⟩,(cycle h [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd3da0246)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12ce524a2)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xfddf425e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x184f022aa)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe95cb252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x14fe9828c)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x114e2226a)) (leaf 0x116a2b)) (.fork (leaf 0x17627c4e89b) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde5b524c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x140850)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10a60d418)) (leaf 0x1f236464859)) (.fork (leaf 0x11e22443883) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf4de2258)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x168eca29a)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x120e3a272)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c23045089d) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 10 2 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 28 6 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 52 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x120810)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12263d272)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xf55e33c4)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14e8ec)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdf5b724c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x133836)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19222443885) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd4da2246)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12de54278)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xff5f725e)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x1887092ac)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xeadce252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x14785e)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x115623444)) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a26c4981b) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x122814)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x128e4a276)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xfa5ed25c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1528f4)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x110619268)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xdadae24a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13365f4bc)) (leaf 0x1f23dc748b9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x105e04262)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x2bf)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xf0dda256)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14a8e4)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x11c63126e)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744681d) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x121812)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x125643274)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf7de83ce)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1508f0)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12789e)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x1428d4)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10d613424)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xd75a7248)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1306594b0)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x102dfe260)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x18ff182b0)) (leaf 0x1021e430859)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xeddd4254)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x156ea6290)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x118e2a26c)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e89b) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 11 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 29 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xd259d338)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13c8c8)) (leaf 0x1e23bc58871))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfc5f13e0)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x1548f8)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe7dc8250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14c69128a)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11361f43c)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a25442815) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13f8ce)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10960b264)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf35df258)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x14c8e8)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11f637270)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xca58d240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13a8c4)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf6de625a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14f8ee)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe05b9370)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13e6754e8)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10c611420)) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a27446885) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd5da4346)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12f65727a)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x1308b0)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x18bf102ae)) (leaf 0x1021c430851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xec5d1254)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x153ea053e)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x116e2626c)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [40, 48, 56, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xd159b244)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129e4c276)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xfb5ef3dc)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1538f6)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe65c5250)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14968b288)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13583a)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x16a2744a893) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xdbdb035e)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1346614c0)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1328b4)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12621441803) (leaf 0x1fa3b45e8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14b8e6)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11de34466)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 21 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xcdd94242)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13b846)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf8dea3d2)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x151872)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x143856)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10e615428)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1a626c4b893) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd95ab248)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13165b4b4)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1318b2)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x1021c430841) (leaf 0x2b7)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12b8a6)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x157ea854e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11a62d26e)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1422744a88d) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x123896)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12ce52278)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12f8ae)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1558fa)) (leaf 0x1021c420831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1468dc)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114621440)) (leaf 0x1151df)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12689c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10a60d264)) (leaf 0x1f23846c859)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf45e13c0)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14d8ea)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x139842)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1822844e891) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [24, 32, 56, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 28 5 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc958b240)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12363f272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12d82a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x16ced229c)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdfdb836e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13be70280)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x10be10266)) (leaf 0x1be36c6989b)) (.fork (leaf 0x19626c4788b) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd55a3344)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13d84a)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1005f925e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x15787e)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12a824)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x15369f28e)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x1368bc)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd0599244)) (leaf 0x3483905a0ac15029451024)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12964b276)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xfadee3da)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x17aeee2a4)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe5dc4250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x11161b268)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xdb5af35c)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x133e604be)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x106e06262)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x11621441803) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf15db256)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x15eeb6294)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11d633270)) (leaf 0x1f23c474869)) (.fork (leaf 0x1ba2744a81d) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 9 2 (by decide))⟩,(low h 82 [81, 84, 86, 90, 114, 18] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 21 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xccd92242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc214426849) (leaf 0x126645274)) (leaf 0x10f1ed))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf85e93d0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x173ee02a0)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14267d284)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10de14426)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1a626c4a893) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd85a9248)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x103e00260)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x2b3)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xeedd63aa)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x1576a754c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x1378be)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xd2d9e33a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12c651278)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfcdf23e2)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x181efc2a8)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x129822)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x113e2043e)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1aa2d44a885) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdd5b3364)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13766727e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x109e0c264)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1fa3b46e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf3de03be)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x165ec4298)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x11fe38270)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13e26c4b88f) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 51 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0xcb58f240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x124e42274)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf75e73cc)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1706d929e)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe0dba372)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ce12422)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x13a2344280d) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0xd65a5348)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x101dfc260)) (leaf 0x1151d1)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x18c711620)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xecdd23a2)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1546a1540)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x117e2826c)) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xd1d9c336)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12a64d498)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf03de)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x17e6f52a6)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe75c7250)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14585a)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x112e1e26a)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x16a2744a885) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xdc5b1360)) (leaf 0x1161b1)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e624c2)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14624c41803) (leaf 0x2023e4608b9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x12c828)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1626bd296)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11ee36270)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xced96242)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x128649276)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf95eb3d4)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1776e72a2)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10f617268)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x12581a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13e8cc)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x2bb)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf05d9256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15b6af55c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11b62f26e)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1422744a81d) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(start h 5 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xd45a1246)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12d653278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfe5f525e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x1857032aa)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x15069928c)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x114e22442)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1b627c4e89b) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdedb624c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1408d0)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10ae0e264)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x12e23c44887) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf4de23c2)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1696cb29a)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0x12163b272)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844e821) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 52 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331e31f866e998b1b6403e806504820252661c6e1078e1a1c2594cc18dd6096c0f88208997f1ba40e7821703c932f631f864102d532ee2658cb98d021a72659c2e105c631a263bca7118ee29ca651c93918ea24ea654cca510e632a46514ca5994232946594ca9994a32a44254ca1996e32844154ca5994232944174cb79046209465accb50db60ecc36c806f0dad32d603486d89967211c42888589943328464d881a994332845b9880a9943327465087fa993b32c464e87e899631f843f18cad809a1b6c1c780490dad32ae5b58cab11892dae45b8c7b117132ae6558ca9194a22cc450885116d6216c424884b107220b441180830db12dae6398cab193a32845b98ca5193622cc42888b5113a32bc444887116d61fa43fd8cad1016206c4174caf9146228443c872d10f532b664e8ca116e6326c45188a110e221cc42f886110b2211c5b587e90ff6202c40d882b1046209405683cf0db52dae430885f114622843f087e3015e0f4436d4cab98e632ac44f4c73912231cc4494cab99563294654888d111e21e443d8b6b105a212c6518871194f217c39588609947214442d4b6b90f621e44118725104932a66528ca9106532966528c9b103932966528b73101932966508ca50ff932ae64e8caa9943327465087ea993b327464f87d6993b32745ed8c990f821f0c3dc87bb0f561e5c3c887070f2532ae6558ca1194a32a464d8b7310ee214442d887510c2217c3f587fd101a2074419884b105a20bc41188251036202c3fd87e90fc21f8c05883d50db532a66548c9b103d32a66548b73101d32a66528ca90ffd32966508ca50fdd32866508c9f0fb1328664e8ca10f8d32765ed8c9d0f592f6e3d28c6d0f4d32ae655885110b932ae6558ca51952326c5b98c9f193a2134427883910762f6c3ec87ef0ffe203c40f88311066208c40e880d0ffa1fac3eb8b6b0f5a1f043dc80850db12dae3d28b6b0f4d2f6e6508c9d0f8a1f1c3dd87ad17b61e9a655ccab19362dcc6548ca5193e328464e8c99106a20dc411881f101e1ffc3f687ef0fc21f643e287c70f721ebc00887910f2d329664f8ca50fb5327e3e78c6f0fa132ae64d8cab1041326e4098c79102932ae5b98cab10212dce4018c71100932ae6548cab100132a66548ca50fe21fcc3f087db0f9e2dcc3e84cab995632a43fa4cab9956326c3ef4cab9956327c3e64cab9956328c3db4cab9956329c3d14cab96c62d843c74ca9993632943ee4c9b993e326c3e54c9f9946327c3da4ca3994e328c3d04ca796c22d7c3c64ca5993632843e44c9b993e326c3d94c9f9946327c3cf4ca396be2d743c54ca1993632743d84c9b993e326c3ce4c9f96ba2d6c3c44c9d993632643cd4c9b96b62d643c34c9996b22d5c3c24c95992a2c7a64bcb1d192b1bb458d4c899912281a649cc89140932466448a02991f32245004c8d991227fa645c9fd19131b944fd4c8780121d6c0054c8580121d640054c8380121d5c0054c81800a1d440034c7f800a1d3c0034c7d800a1d340034c7b80121cbc0054c79800a1c840034c7780021c740014c7580021c6c0014c7380021c640014c7180021c5c0014c6f80021c3c0014c6d80021c2c0014c6b8dde1b9c37f4c698dda1b9437e4c678dce1bbc37d4c658dca1bb437c4c638bf2002a630c5f70015317e2fa800a98bb17cc0054c5b8be2002a62cc5ef0015315e2f6800a98ab17ac0054c538bb2002a628c5d70015313e2ea800a989b17440054c4b8b9e002a624c5cd0015311e2e5800a988b17240054c438b8e002a620c00b0b8a002261fc00b0b86002261ec00b0b82002261dc58b000d30e62c48006986f161c0034c358b0a001a619c583000d30c62c08006985f15fc0034c2d8ada001a615c56b000d30a62b48006984f159c0034c258aca001a611c563000d30862b08006983f15740034c1d8ab6001a60dc559000d306600385570009305e00385550009305600385530009304e0038551000930462a18002981f15040014c0d88b2000a605c4570005302622a8002980f114c0014c058826002a601c41100153006207800a97ff10340054bfd8816002a5fdc40900152fe6203800a97ef10140054bf58806002a5f9c40100152fc61fb800297df0e940034bed8746001a5f5c3a1000d2fa61cf800697cf0e740034be58736001a5f1c399000d2f861cb800697bf0e540014bdd870e000a5edc37f00052f661be800297af0b340044bd5859600225e9c2c900112f461578008979f0ab40044bcd855200225e5c2a700112f261528008978f0a8c0044bc5854200225e1c009053e002a5e0c009053a002a5dfc0090536002a5dec0090532002a5ddc25900092ee612b8004976f09540024bb584a600125d9c25100092ec611d8004975f08e40024bad846e00125d5c23500092ea61198004974f08c40024ba5845e00125d1c22d00092e861148004973f089c0024b9d800a08940034b9b800a088c0034b99800a08840034b97841e00025cac20d00012e4e1058000972304f40004b8f827600025c6c0df00112e2e06e80089713036c0044b8781b200225c2c0d700112e0e0618000970303040004b7f80b600125bec05900092dee02b800496f3014c0004b77806a00025bac03300012dce018800096e300bc0004b6f805a00025b6c02b00012dae00e800096d3006c0004b678032) (ReplayFast.packedGroup 6 0x21c41c4caf995e32944288856995f31cc4588cf9115e32bc4424bdb97b6326466e87810efe337c3c887010f2531ce6398ca919de218442f8cf110f21cac43d4e738dba25240a5894a9ce339c437089c5099a271a738c9c50342271a737ce6f0dc239c437189d703622752737ce6f0de6275c27589d49ce3275c70489d49cdf275c70389d49cdb2a4463e8a929cd739ac36d8abb04da2ae2735cabb0b4e2ae2734cae119062b8a733caf31c6e2bc2732caf9190e2bea730cb3916763984731c6890dc1398659d8de71671392e5908e4b0de20c0c5914e4b964219045914e4796522cac7238ddf9bbe1bca723ce471c961bc272fcbb918c93976504850b1415396e50d8a1d0a46146437b4e598226042c72bc2b71bd13956010810a9ca701e403d86f49ca337a46d14e4f893a1b7a726c47702b61b7a725cb2906162caa724cb491699391e5948d33165539162d1869c9c8730bc6334e41832a1b82717c6d900ca38ba71fcde9022138f607b810118d138ee0a380e7026d38e609c8715026d38de15f82c30de217a43744e358dd614f43b9853a9c6709741328c649c630924717c0271b7138b61b886d69c5719747134d5b8bce356c3784e29993e32c2713c6b70de538960a68df69c47039c0b64e21941214545054e1f8a121b5a70ec14d02dd386e36d8dbd016e01d47074e198d721bca70bc6b30de53816281876709f938267048e049c2b1bac10287090411384e26f84e30dc2053436f4dd584ee09fc6324e019c02359c6ea807d0121384602f816a9c1f02740508c649bd303f407a8c689bab1b646ea8db90e3e37a2706c0c90db1382e0a6816c9c1306fc27086e09c0f06dc0e086e31c0b139436f4e03809602d2700c6d900ee017404c4dff8d021aec6954dfd8de21b046fdc64b0cf136ae28b851d1b5537e60548d7318c937de0cd80e702dd336637486d70a222e7c66c8cc903c60bb41844b718dd608045b882089beb03e407d86f49be7137c2804df18dbe374c0c0807b01f21bd26f7c6d706f61d841b94ddf9bbe196436f4ded84021baa6f5c3f30db537a60368c649bcf1a0c19286f29bcb19f46f1c5fb0d41378633b86f09bbf34cc18786f09bbb02f436d4ddb9876319a6ecc6f10afa36fa6ebc66f0de1375636c80910e0602526e9c17f0dbd374623884771b9f064c3704dcd88c2119c36e8dcb81d204ba6e4c6eb03ae08026e3c6f30d86193427186b69b8b1bac1018749040d370e36d83f10ec60fba6e0c12f02722e1c5ea8c689b7f1bc42f2866e9b7b02d436d4dbb85b204ba61ec41b08f2125a61fcc3f187a0b946d686f29b73023c36c4db78de61a0426f86bf0d6d36d60f286e89b671b6c1f8876507e536c630e861b18d536be0be86de9b5b18843128c6a9b570ef41e286f69b53116c22f86f69b4f1b5c1c6850906e1369636f81c11b39368e08686dc97931b740868bc91b430ac46344d9f8de218fc364866e9b3b05ec36f4d9b8dae1c2400a86d69b33136431f8d978b4635526c6cd8d153d32166428aec9b2b36345504d939b1a2a8a6c8cc8515dd363e1e383ee9b1b2a6c63f8a9c990b2ba46428aea9b17362c36e4d4b8862352a6c5cccb0e6a043a6afcd5f156536266af8ab49b0f357c55b4d8595860a1c5624d8396120b945854d818c7e19040b34d7f99060aaa6bec4df0a0535ee25b86e09af30eac1da8c669aef060c36f4d75821e1b726b9c3c901561b826b8c463199535be37183fd0daa13ea6b6c1e90dd135ae122823f18c935a612486e89a2f345c3378c4f0bbe31aa6b3c243047a31926b2c6e30d86358e2718502998f1bc43658cc69ac3163c2cb8c669abf2abc6408ab09a3b10d468e4bd397a62f5c09b4d5d829a066c0b84d5b858e1b726acc6750de1355e2cc8d558c221a626a9c5930b3e319a6a8c6dd01c603d46654d4f82921b726a6c6b50de5352e2178c6a9a9302d402186d69a8f19cc3be866e986b1bcc3588c350d6d2e1636e810b021a2e145e8cbd118d135161c685389a8715dc2b98c669a831b741628d3f804e042a69ec61305b61baa69dcc2918cd34e62d48c669a6f06bc0df8cd29a6b0de436b4d338caa193c36f83130de534c62a386ea9a5f01940b34d2d883e105c6354d2b8c7e1a82694c6d9004201ac0474d27826e349608c811f18d1348e2bd8579011e348601386e89a3f012c3754d1d886e046c6358c8518d133563718cd509f5346e06680cf1a3313ec3714d178de219d43bc86729a2b2d545b24d1396a62d9263bcc7714f5344663b8a789a1f31dc53b4d0d98ee29d2651cca3128d342e65189449a13328c4a14d0799462502682cca3127d340e651893c995732ac46b4b6b96d6230a680cb6b118133fe5b588be99fb2dac45e4cfb96d622ea639cc73113933e6639889a99ef31cc44c4cf598e6225a679cc73112932a6654888a99e332a44444ca5994a21ba677cca510d93286650884499db32844214cb7996e20a2675ccb7104d326e64d881899d3326c40b4b7396e62022673cb73100d327664e87f8996332c43f34ce599621f9264fcc9f0fa9338e64f87d297b72f6c3d54ce197b61ea264ccc990f31337e64c879699bb2d5c3c14cdb8dca077a66cc6e503b9335e372800c99ab032c36c4cd38a061b8a668c0170dad333e0c086de999b1bc4255863f0ced332e08986dc99931bb43788641060d)) (q (ReplayFast.packedGroup 6 0x29b463b4d1194d6344276dca691a21343e5338d0e9d7729946874d0d94c63432771ca611a1939be7378a2099cf339c5084e6f99ce2832644c9f919113b864fb8c88992727d46494ecd93e6324a648c9f1192132364f78c90991f27b46474ecb9d963232645c9e91919339e6738c8a9d97339c4f54ecf93863b3a75cc9c11d9d3b464df8ed09b1b26f47684ed393763b4a6cac9b91da53b964db8ee49ce326d47724d939b2639c276fc9b11ce1339e6738ede9b27339c4d94ed593363b526afc9991da93b5e4cb8ed69b13265476b4ed993263b626c3c9911db13ba64c78ee89dd726347744e6b9cd63baa773c9891dd5339e6738ee69cd7262c673cce712d93b164b88ce799ce2572761cce712c1328e49a8ca2990b24dc6514d0b9266342a6c8c9311a1534264978d089ccf24b46844d079256341a682c9291a0d3afe75f8d049ce724946824ce799ce39ca75fc92719cf339c4854e65921e339e67388f29d7b23dc673cce711b9392e4708ce799ce232a67ecce7119d34064568d0099ff22ac67f4eb59d6a33f267dc8a719f9339e6738cfa9d6b339c4544cf9910e33e267ac88519f133de4418cf69c8f391c67a4cf390fe33d2673cce719e5391e4408ce799ce218a657cce710cd32866508cae99db33b46574ce790a6339c41e4e2999ce21025edcbdb1c51344e5a88d1299c31dfc6704eb38f02338264acc951d65325e64b8e46992b325475a4c97992e392a760cec11d7939a67348e649d833b0475f4e699cd2399a760cec11b2139a67348c849d832b7c7604e6995ba39a2763cec71d853b267648ec49cdb39b47354ec79d8e361a764cec91b1139b67368d5e9d8f3b1c5564ec99d922aaa736ce6d15513b1e7638d929d933b246ca4e6d9cda3632763ca8f1d8d3b265468ec89cdb2a2c7364c8b93ce322a767cecf1d713b467688eca9da73b4c7664ee59dca3b82738ce711cdd3b7e76f89af1dc53b9e4c38ee69947328c75d4d0b9a163b6a684cd091db9341e6838eec9a0b34147774e739ce6248c6814cfb914a33ea679c87d19e5327664e8cb699cf339c6754c9d993a326a673cce719d1327664e8b7299cf339c3fb8ce50f7a338a670cce119ba1e526f3cde71cc534565a78d1516962d245a38d130ebe2d427b0c1a1099a1b82741c04b1d053a8e0b98ea29d53108c7544bc99792332a68bcd170de13ac675886dc9d57181c7554f5f995a013a66ccbcd19b1381670286e29b37366c6684f5d832e1b827adc18f0dc13d6628086e29eaf13fc3714f5589661b827a9c4b50dc13d460f386e89e9f1ac43794f4d87e21b6a7a5c1110db93d2608586dc9e8f126c36f4f458ce21bc27a1c6790de13d0625c86e09e7f128436f4f3d893e1b7a79dc3ed0db53ce629f86ea9e6f32042c64f358a761baa799cc7b08293cc663c83a69e5f31fc2b74f2d8a561ba2636cc6d07013cae0c886e09e530cec3794f278a5a1ba2792cc830ba53c8e1b986d69e43025436c4c7198e2015278fc1cb0dc53c7618f86f09a8f351c3784f1b87de1b6a78cc3eb0db53c5e1bd86d69e2b0ddc36b4f13816e1b6a788c0910db13c3e04b86d89e1b024c36c4f0b81321b62784c0b90db53c1e05d86da9e0b08143754f0398fa08aa780c2090dd53bfe00986d69dfb14a43744c538a4e1ba2630cc6118a53bee1fe83f09a3b048c68e4ef982a6121436f4bfb8dc22fec5fe84b89def00a436c4ef58a721baa779c07700fa3192778cc7d0abd377e0d781b30dc21a043794e7f8c52189c37b4c5398a639fa699cd331bbd31d663a813e97b72f6c3df4e739ce62532777ce73129d3bb673989509dd726744d04ee9933a268a773c99d133d39c673889ca9dcb39c44e64ee39ce22722737ce6f13b53b8673789dc9dbf39bc4ec4e6d9cda2a52735ce6b157939a67348ae49ccf399c57a4e659cca2bf2725ce4b1649391e7238b2c9cc3398459e4edd9ce6254a76dce7312a93b664ce89a49daf26744d34ed5933a26a2769ce71139d3b4673889d09d9f39c44e94ecd9cde277a765ce6f13c13b267368a969d8f39b454c4ec59cd62afa761ce6b15813b067348ae69d7f399c57b4ebd9cca2bfa75dce7312ad3ae673789e29d6f398459f4b6b96d6235275ace4b164d3ace7238b2e995732ac4764eb1856603f40884eaf81c203b46344ba58db22ec45d280949a670c2c69986f09d5b32b402580430dd61b5c28485990a71347e30486051a3e04c2755c6090c0a347c0974ea98a1e180c2e94ea786ca0d7c37b4ea5804e00a42934e9d8dba021c74e4ea38dc201f40bb8ea19c1e064a74fc6dd0db2026474ec17302253a6e36c8cb5075e36e474cc0210dad3a5e3798c2118461ad274ac425083631aa749c0631b713a4612686d89d1f19346f04e83995a3a2c6f585951d053a366f0864d0de53a2e656804b07d53a266298c6a9d0f314c5ff8c6a9d0b01c46324e8397da319a5c2c6dd021603b45c24e8197da37aa5d4cba918c939fe5fd8c6a9cfb18143754e7b878e35ea73cc6f306421b8273bcbe31af52fa65f28be91af539d6032808e99e30f041e38c6699530554072816c99bf0dd436b4c99836a13b436f4c7383d607cc37a4d5b9ab61b740a1810a993f1d2c14b4cb1814a3192657c85110ad32ae6558b6b96d61b646578ca1196e326c5b98c9d1962327c5ed87bf0f7231cc45788a119da) (q (ReplayFast.packedGroup 6 0xdac670504f81d6059a826c6eb07223faa825ca090a22282a6b6c50f1e493d467a887431ad941265248a4703f607bc37a504781ce059a81ac6d9004e40d2628ce1718a23532822c30d1ba53c4e7448e0f1e253f162398c6aa07b32b4812903c9bbf377c0d78fc50d3d32e62648cb8a087288c51b50419d660db4670503f9c1e40e281ec3e91b7940ee6de872b017d40e66ee87131e1140de01c809f1bb9380e81285990b36380c3755035849e36e2744c25f04de31925fdcbfb1d1140ce52481f9148d40c67798f20a05f20e41dc883aa05b1b7c7798dd306223192811c3cb204540ae34c87710d4540a634084c50d3d409e12d8c649fd71bac2a38feaa04b169c2d286db04d21baa708c1511c21398e6458a3d14ae3b6c7748a3914a6398a811cdf9078631fc633502187061bda754cc831d51407e2ed86511bc139560758e54a03b1434778501b8db2009c6b58db8a03300f402086f4a02f00ec01f86f4a02b1324809c6810d41404656185ad1589403e66c8ffea01b0d6c371500b8db632d40358f1907161b5a804ccf11ea5401e69c8d4ca00b37e46e750038dc61cec78f50018bfe18346354d5b8c923d0a64ccc990de53fb62168fec96d31b6400f8f1116d2332a690c0e70bca34846ad4fff8dd6084c17d8b951e012fe65fc86d69a6334c47564bf98a122fe46d34ffd9ef21ba27fdca4903ea291a7fcccad00963cea7fbc3a90762319a7fac3691bdd3fce5d58dd29fe31bcc6bd8f5318023e4a7f2c6f307823f946784be5986e2f927f7cac3158a09ec1418c649f1f009c7c78f489fdb10ac6354e319c621b627f5c5091de93fa62d186ea9fcf1b641248e2e9fcb34e43258d4c9fc7132c340869e9fc3054c0a68f549fbf054c0a68d7a98e701ec03c8c731de53f762ca85a11fb53a5e37986f10c963a5c6ac4fdb8db6319c67883a91bd53f667908fd11bb21ba27ebc35b0dc53f56656838d1b761baa7e9c35b0dc53f4636c8f210e1a3c2a7e7ccf11b853f3603580f102dd3f2e0418dd29f9333c43708c67029a0f0c6e74fc787960f0c6334fc5898a1b826a4c3ad1a913f0e3708155023239027e0c217052d3eee0358fba9f7f28240e88a0a9f7b242409089069f7703c46c04f478dbe194c6148f469f731b6c7078f089f6f137c70986e1037e333a7dac437086a31aa7d9cc471bad32fe374838b07261b5c3758023197d3ec637482191b69394638280ef1ca135c62318d711cae3d227d7c1c71a313eb636d84bf19e237aa7d5c7b91dee1eea5d4cb0b19662c2269dc8db01fe236269cc5ab1a7131ee63d8dac97eb2184051885e97ef2fdc5fa8f4097e72fdc5f98f3c97f32fe469a4be597ca34ea5dbc2971ea22edc5d44fa98c9a393a629c50918a53e9e6eb8f450c7a194c6334fa38bba3e8a7d2c14f02dd3e8e2f18c6a9f43053c0b64f9f8c86178c2838f249f133e243784e2b8c5e38aa7cecac31f0e2b127cdcb0b1b5a2c227cbccad0096010c7cb4f9981ce04ba627cdd7189e35627cbce2d0a121baa7c9cc6b1b623e4a7cac6110d493e4e3248e269f0f16d47c34bb1976235da7c8c0e702e13e3e15d82b518d13e36585861f16113e2e1a083530de6137c3618cd29f1319242ee8f449f0f16bc6334f85850a0a2437a4f83949214bc5234f7f945a28a46728f7e9f03176c3248de09eff28fc51d8a5514a23b6c731cebb150a2a0c7318ceb15aa3bba73cc4dd09c639e27bec6dd1bd23d2a7bdcbef18cd3de636e802705823d227bbc3510dc53dd679c8c591de93dce51a8a4e9ee328d45254ee9941e287a673cce71449322e5078a249b27364c6454edf9dbe322a762cec51dd132764b78ee89dcf3b147734eb592de3b9a75fcebf12bd39ce739895e99fb23d44864ebd91ea244a761c8cd11bd33ee46688e49c8f391c67d4cf399e633ea737ce6f19cf339c765cecb1b27364c735ce6b1d8b3b147618ebf9d7e39967328ebd1c97392c67e8e471d693aa62f08ea89c8f32bc7234bdb97b63272676cbdb19d932865ed8ca09ecb2f6c7b24e6f97b639ba673cbdb19cd3b2e5ed8eca9b272f6c6c94e6b97b639aa762cbdb1d893b0e5ed8ec29d7f2f6c75f4e6597b6399275ecbdb1d79392e5ed8e4a99fb2f6c67e4eb597b63ad2723cbdb1c8d38a65ed8e28995f2f6c6574f6f8b7a16ea7b6c5bd0a9d3dae32d84289ed31a3430b4f6785da003a652c31703c132866508ca49ecb32844344ced99da3d92714ce2910c9327664e88649ecb32744354caf993a32ba75bceb7168932565888c949ec72c3c64a4d039622340a64dcb0f1a053b067608b069ddf3bbc5834ec79d8e326a776ceed1935398e7638acc99bb3bb45664c7794b631da671ca5918ed3b7652d8edc99cb296476e4b73945e290a767ca2f148932266448a189dc33b8450c4ed59daa3b3a75cced51d71357e6af8eb899d325a44bf4cf592d22602651c91d194533e648f8ca2990b247c6424cab99562412677ccef19f132966528cf49c5338a442a4c9d993a215265bcb47169933863c88ce09d671e447594e699cd22c12764cec9196d326e7648ace99d73b245644e6d9cda2b1a65bce6d1595327664e883e994332746504e29993a38a275bcb371d6d398659a8e60992b2c6464a4d03962e325264bcb15192d3b0656d8ec09ddf2b647604ec795123b1a776ca871d8d31de5378c769dbb) (ReplayFast.packedGroup 6 0x37e46328ee71ff63b7c7bf908d228328cc8308a30a27f18ac6db8c271c2d44c689886e0a27b18fc1aa86f0a277353c23086dd00963e6289cc6e10de636dc7a086251a9544de0a380e71b7540fe36d8e1b1d1209bc030903e9cf71b843438e7aa26b0f4c65d513383361b82898c68109be35ea897c27904ea1bd2896c05f0db144ae03886d8a247448c36c4e1f804e387c3744fa98de61b7c7d4864d17ca3532894cd4f21260e3407886d6a24f1b64892807100be3bcc6b38f10a24b1b646dc8f0b00ee359a70fd0970042387c7164c5d98ba3532752c0211c3e3a9264acf0b174e3cfa84ed09d0dc139a67348c949a0739a46814b6b96d6240a850cb6b1201328665090a0a247032c36d83ff01aa1b8a789cf130db53ede2718fb69ca3394436e4f8f9f1e1b72715c6671c55369e0108da6a01701948054fd587163f5268fc6071a3d328e3208ca2a11342243515039a0721b6a820d0410dad44867268e40a23f1b246eb511d8c0a1a6288dc1791e3943ae51b8a3921d628ca6a3c24b1d22351a6d3d097004e369c37451198c0a15246a24c6f98de1bda611cc231bc1445e1a386f2a22b0e3478c511381d21b5a72ed05f1cba1baa888c19f0dc136663658d98a21f312c6248e2c9a7f1b740738d3ea1d343a436d510d996a01948644bcb9b822f2c097510b8a961c447558eaca213406409a51078dc613747ac51059cda2b5a881cdaf1a663d0a880c4e31eb141363758599209943fe6ab86eaa1fb011c09a50fb89aa358434c4e559caa1b7287cc9591df2256a87bc0ed060a07546bf503f8db6067481f50f58de61d747944ba79b722e9c78550c38dbe053486150f38eba0bea878ce910496375a618cd2b18621a62877c6110b221a6286cd0d90db543b671b8e6f1bad43ae51890611dd143a60ce8fb8a1cf3cb43b98efca1cb0adc6bf50e38c22164434e4e778db601cc02290d897c32f8473b509d98a235346a5864b2139438671b8e6f1e89437e3548d58a1bb34447638a8321b73aec68790551499436678387291b79435e3aa8296a1ab1ce422850d38506434a7d4cfa90dbd434e13d8f8718f231926d4c36306ba36a284ecf5320f6427270dc6db033a386a7a0c6e10d023d027f9cbad1fe543468008c6b0cfa1a826a2c6eb0a123512823d09b208d3cfe5be8c6496d32da436e4c2d9e7a30b479f4f938de61b047c94ff19fe21b0437950c98db60ff426b90c8a19f1b647798d6b1e21348e69186d8a19b1afc80a50cb8b361b6a864c59b1e3137e6430885f20b237e437050c7992e431656990a39cd22c3267fccff2145430e7798dd2a183076c36b50bf935a12c44d550b9921210cc4834ec7950a3b1c67590b8a17742ec50e50bd82ae05ba85dc52114353efe2b8857518cd417636d8ff720b9417e82f8fbf0dad42e656a8eeea16f236c7f688d89d33108420e8e991e913a4e0108e92a16b194433d50a79e7635ec65a90a69ab717746ad50b39c2a3c147808cad1c5a144436b50b195aa340c5698e68a15f2c4c6c18c9aa15b287428f8a1aa15709a46de50a9a1360bf434c50a79df205a2852c49302dd34066a98f1a97af2e1c5eb4ca39c6e0c746eb4e6f857a1b727d5c6e3097e3d62731c6f30c9616d4847c6811a9936c630386c71b6218ec80a4bd582722f54097508da11a423c7314f7fa11a423c7bf4ec9a11e3b22825d04b1f5639ba765d04b1f563b2a735d04b1f5639aa732cfab20963992725d04b1f56392a655ccab194533e66558cf8990b32ac6424bdb9f562f6a676cfab19d938a67d58e28995f3eac6574cfba09633ea723cfab1c8d32866508d009ecb3eac7b24eeda11e3bb2673d04b1f56339a762d04b1f563b12763d08f1d8d3b068468ec09d87412c7614eefa11a3bba734d08d1cd133768478cdc99d7423c6754e6da11e39b2773d04b1f563b9a6c9cfab2096364a75fcfab20963afa851d04b11a1428682588d296d72dac4754e7d84d239f48504bd597aa2e3463450a184da09ac34c509f82861b7284ecc3318cd426e32083030de1426665a83af02cd425e77b86dca12b1b6c6788f4c9fbb1b6c2658fdc97a31bcc3268f4e97af2f5c5e84f558dc23d4c3b68f54a12732b41c9812ea123008436c4cef9dc634347b8d0551ee1329e2ca86870d39411e65a8495208d3be60ac8ef90dc132ae5b588f1195532867d58ca110f621e46538ceea0ab297482a8a5ea11f2a947488aa6a11b2c0c69e8b0096d72dac825c8c701e623227d5cfab0db933be7b28cee9f7f3efc82586e8983b307c60e8e2ca10f0544843508b9412074c5054ea19d421b82844c76b0d3d2db66de8b6d1e11421e03b8dd2a10b3acc1b38ce0a1071b5c0e78efea1032d9c37a4f939f261bca83fc61d1c4d41f66a5907b9ea62fb47a0507997d62fbc6bd50778dc2352c7a0507581ce3aaa64ccde10eea356263dc0ed18f53e960708fa49c0f381c64c4fb398863eca839c26104e23bca838c14f02d141be5f58d34a0b71b5c65a905aa0db3c645f08f1aa0d71b6c1c58dc31e3230dc7fb50698a263c927d0c0e51f41418e36d838d20c5419e6788d7aa0cb2c2c63d8b08a0c73fdc78c4c7b98f632ca813c263204d418650e87451435417e50481db141541766788f3aa0b703c40b3505990c20f2442f5057907201fc41d505594921d1c5235053823a00f409950519d66)))) (q (q (ReplayFast.packedGroup 6 0x3c2c8f083b7183e477c36b8d5522aa39dc3754f0b8de63c2c36c8c810cfe449434f916b004a409461786eb21b23c245b6809b013a405c6b38e17193e38247098b971be135861a786dd196a35848ee8e37057a1bc4691863f1bae12ac7eb4d61a3b61b241ab86f0a3bb47746b084ab1fad35861aa86f0a3bb47741a386f2a3bb1b7465a83550de2348c31f8d590db247743258d61076e1b5c1498e92a39f1b8434091cf1e8241dc21e8647202947a67b4846aa3cf1b7c36e91e5996a0d6c7188355068e1b8c8ed86e90de21bcc252863f23c7193464c4e518dba00847284f0b8db2007c03d8f0a9f2b16647ca51639c6e0b048b18cc6a3c3192c8ee8c66a3bf0edc60f86d70d3234f46e551dd875a395436b501785ce0ba480b4e0f8482091c7074fb18dd2009c7d84d619ac2473463351d9a3b21b728edc6e30d961afc37883430de546968d28edea3b337a46c551a5a34a3ad28ebd05917b547568488d791902449275dcebb2325474e6798ec2a3a340c436c51cf891611e48009014a243448437050ab819a42aa6f1c6851bc5473633f869ea39347243714f7d85a60b7c7be51cb8dd60b7c0ec8deca3931afc6be51c783b23bfa8e0ccfd191e39cc8d08eb514523b7c8e04e518dba35446b88bc9020639428d6ceeb235947165a18d14a16333ac73690b0a38746846478e711dd625cc8d18d071f7a33f26e5c0431b95470652091be9f3f107c7cf51bf991628f472e91bd94ae31dc86e4b899f36326a863cad5218d2e1e5c38b891c81372e0a38dcaa3773b8c8cf51b98cfe438a8c3d1871c9146de6469196a0bf24247da89069cb71ba45188e5b1476417a8dac59922c946ce68291a2a3632f6c67951af8d7e1a048b551ad9ce246ae64791a097eb2fd442f51a99d7a34148d189731dd63b4c64691971d8e468464791a79ce23b944d58eb51f7a469667e8e7299d3010c0974cab8de20d5c37150f98d0e164434d507f8de641dc32b907e99ff15243744e69991628f472e8a5121b629348c98ee319d6467c56a8e6d15a639a46c190a2a1d72c2c64d4e5d9cba43aa845d08b19fd45e68bc908b21f232aa825d0f9211639748254ecba1f2422c7654e65a1163992725d08b1c95391e8458e4699e7422c6794c899cba3222774ce5d1dd13bb68bc8eec99cf43e48458ce6991739746454ec5a1f2422c7624cdda2f233726c9d0f92116364a770ce5d1dc13afe84590f91d7d39ce87c8e72990b321487c8ce899eb43e46428cf4a34743e44b151a19cba284a8cfd17915014286850891899433284474519da142246a8cdd0f912c9466687c8966a32f397450a51959cba285a8c9d179150546468bc8a84a31f3284473518381c603bc6345043a15a410a5fac86117ea460a8b3c0e91e913a1602f8e849f531b7c2548fa89eff108c20c8c6a9b2f136c6cb4ec7a2f228b45148a4114aa3b6c63b8ec71efe2a0c8a091669c43039c6934cf997ae0bea81fc06502dd3db67b686189cd7415c36c4bb19762333a842c5791b7d32766428ca12142397484590f9123236444b3897b1eca33dc67f88e911fa2454733896512ee3b5c6c68ecd142e238c47c89111a0a258c4b98ed91b2a323450a906119d23ae46448b730dae2f6c6798ec319fa39cc64e8e71191e284c5148a3b14ae31dc86e8a371446322c72d8edf210a39aa662d123198a40fa82fca23146e43768bc90dc996306a4073914499df3dcc67750dd94a64372653c4cb194d2dfe6578bdb19c2218442f8df916fe32c436d4f519ea21ba2642d0a1190a417c3708cf92172248282fd0a11f7a3212850cca111e2428272ece5d0dd2417c71086ea990b2464642518d8a1e38b26f9c6e3098237ca8c5cef71e914626108821d0de93286650908b9146448c4504e219c42422c36b511f8de215e488f5187a15e3ada8c2c6850d39317e6318c5f1c4d460e1e686e0a3033ef44885061945a28fc5208a3120c2289a8bfc9771b0d43166758e6d15aa4312860c511218145de0a69176a28f1b6c2d19146a2fb2f0c5de8cb71d6e2ea464d517b8b42191434c517994fe087c53e51778336388a8bac4ab1fad2e865d08ef31e2145ce80c8f04a11f1bcc274908ea2e3136c8054d498db632d46a451598de212a48ac516f804e425c873516d8d32315c34f516b8d3e1ddc3504fe78db203247f34bc5979e04bc5e28dc0a2d3179437480270db9413e035904ea2cf288c75d8a3d14a1459636786989d273a4c36c5157a2ae1b62740ce81092d3a3e3608e8ea2c715e43744f2b8dc2408c7954d778dbe35dc3a08dae9f3f183c7cf5161a246034c68c515f85623d2a64ccc990de13cfe5dc8bad1e7d3ebe8918d4f1f5d457636f8df5199e36bc0dc80810de9456e36e81471ef14566378864d0d8635628abc0211b714556812826904d635543755091875e424436b5153a246070c7ac51518bfa1664352514f868a1bca8a6c4a90ca63d12873d0e70dd1452e6ba81731e15452639e8168a28f0e4c78c5145809636ea8a1c6d9004e3c32846c59521292dae6568b6a9dcf353c0a18d1896d7169c0598f189957417c6558ca119da33dc67f88e916d624646c8896719ea357c77088fd122a399c4b2897d1b1236347668a1711c623e44888d0512c625e46c38d95191a28545168ecf195e33cc7618cfd1ce625d47758e71191e284c5148a411dba) (ReplayFast.packedGroup 6 0x3b02777ceed1ddd467e66e8eee9a1b34348cf519da33a342a850d0a11b2146468ce8d909943328447f4cfb994223f28c7d18f11f9391e7238cfa99e733cc67d4d119a224642687cd0f2325324e6499194992332448cb4d0b9a1646626c8cd9123313426684919a9ccf399c8cd4fa989823ea2707c19f1c1d427684e86f29fb30bd47ec4ddd9bba1b6a8f2d1e50db533161fe8cc4a273135489c51638956458a6b7cd6f0dc5453e8a786e29c37448c70d514da29a1bc25e8c0f3084d345610f854ca223353c2344f0f9a7a18526cecd9d0dbd38a66558e28a317353c8c551539c12454a746ccab06aa0d1c74650c78db2359c81850ab8dba039c0d490aaa23b168c88e500d869e4032697c9090246241a806c6d9201a34bc65590c70dba039c0a38f790dd23c3c36f835523c53c3e80686d900ca06a4073816f1c263be40a38d2f19563c3c71286e122223b0c68a50c7868e1bca68accb10dd533be56190d31589468e37582690dd6012c10b8deca027389478790130dc1418651f90611465341e68391a2a1b7436c6778eb72326467c68a8ceb1cda431c5a15185898246126b7c4d71add3176379864d18ba2f42762c269042e435a647d0d3193d41de37084c920ed34be84d81a90dba039c69786d89db73b6c8c84ecd9d9a46528deca372379414682886d6a06740cc76350c5a1b633bc86251a185de2e126e3c1ed03ee37d282ace371e91411603e904498ef03840aa816e9dbb3b7463b905514a940fe3758a5f207d3a8e3488d4c9f531a046db8fa918c212ea86ecf9d21b9406e6568dec9cb73e6c72d8c9aa2371c8c88d4b9b8db22e645cd806720353fd67fa86d6a05f40bc6338839077620ea655c34919561bca771cc8b1cba28f45298a4d21b63b8c862d193233e43127dbc4df0dc206747098e090dbe0c6418082ff1f6e374c8618de9064e3a8a6b1c6e3094a358a6adcd5b0de1386e65683e31c35315e62a8c571b8d470637089ab20be39c48e051c98dc613048e44e0f849e383c6ee86e8991b2c4c64d4d058bfa182c6354ec3898246ba714cde706561a82845c1a91c053c567538f1499571afc35d8caa99d303c46744cf7a14236448cc918f1eca33dc84588e311fe2454733919b12fa21447148cf31d8623ec4888d05234625e476b8d8d1d9a465436c8cfd1ce625d476c8d95191a465c76391a1191e39c47758ec520ae260a5d9cbb317723c22843d0870dbd479e8f3835b0dc5377e3758a5f20923b1a8f2c6051a3e1bac0c59038a3cf0d548f351118dc240542208f40a157353c7be913aa3cf06a48f3511799ee422a783cd4f1e0d3bf617c82f71ca93c9e79387611df940fe7fd8ec69adb178c6b64fd98dba0bcc16a82cf1c7d478e37884a923c5479e36e904723cd325636c8f05017e37b45dd8cd903ae008464a51e7996a1b748f3834f1fb23c3c71286e1207e1bac8d79116a07f479c7ec86d90dba039c81f8ef9196a38948558f0f0de21b2c02591109b9b3be47098f40a22303241a39155207644c437950ab996a1b748f3834f1fb23c3c71290470dc2051c65886eb235e0d1c3794f07a2463d5a8dac60523693c3e2608e250dc1307e70986f29fb31bc436f84a90d961b747ec8fe70dd2326432683470de53f660d490470db941363758611209945d68da86eaa00f1bcc5f09006a0ef1b84340863b20ed431e8638e6098a7314c36b514f8952441a629c027212e45a462986e8a3cf479c8a7917509a20d6c37151b1a3623b0a8a7c6d30de21af48a74d49922246cc4b950438dc612ac68c50dda1ba410c63351d58dc612ac6694bc580861b74074802122ce2f1466551678dba00848b34d75a246031c7ac5175869e45d288dd11b1e19368e36e8da30e6235d28bac6d9019245d283ac1a920e945d61aa86f122ea0d54378863f23ce475473e86d90dba32d46a48d3d0c0a1bac0258fd9004e085c1248c1f1e1e0a5c6f68f07039a3cfa7ecd1e71a921814375804b06aa1bc431f86dd196a1ba46ec8fd9034a3a6c8554fd986aa1bc437491e70c7e36fc2b98d490c0a1bac0258d3d0dc63f641d783e707be35e436b869f1a321a1c8888dcc9fb3479c1aa86f10c7e352430286eb009639f465a81a91b79352636e8cb51c62479c1aa86f10c7e30c434c83e71cfa1ba46df8d43035235228eac3550de218fc8f386dd196a475430286eb1fb212ac25386e30dbe47940d281431bbe3c7a7ecc04b0de218fc36c8cb5210a1ba40138c1f009606a47ec8ba71b7a40e45be8e88983f32d41d780e7210547561aa86f10c7e1a642cc86eb07ce409465a804b035236f2842d0850de131d60a080f9022e31d28f2c1a51c0537762a590391bba476e37586051d59479e36e814723cd3f4636c8fd100ee406a8f3c49123cd32ce65982faa3cf1b6406491e69b3b367439f8dae9ac31b7400f80fb1b45479e36c86dd196a479c6b0835b1c620d3c1aa83470e961b8c8ed86e90de21bcc255863f23ca326432591d5183e38dc6a38cc722ae3c8436b807d00ee0eb47198d430cfe1a7c8b58c330dd63c2c24691309e17012c86c4c1f8dba1bc437986e3095632d471886e923b618fc64c86d9183e34f417d86dd0de6192c8ea86490c7e1b8c25591db1e161b848e484df235e473c65886ea983f18fc6188699183e47828eaccb523a93c2e36e8cb50de61b64699863f033e)) (q (ReplayFast.packedGroup 6 0x1b3426891b50dd6012c6ff86e1198a0af48558f7d02863d5c7db8dc09bff39f473b900d09a2466c24791b50dd6012c36e80e70db201940d484ab0de237fc15982b9063605c40a38bd49bff39f473b900d09a2466c24791b50dd6012c36e80e70352129436f86d90d9a42ac7be81431b82137c8148f57224637fa6e0d00d233612ac37883450de5476e2a5804b23b5442e15e86dc9d633ac47a5910b1b81446e80686dd0db2009c6d184ab0de2093c25286df22363c727becf7d025d466e8cd80c90db1466e73b86cd201a13448cd90750de21b7477380e70db201946918d0b1b3d41d636c8065201a13443668e7723361b7477390752152039c0d48e0d1c0605c434c834d067a307c7ac50a9a01a42a40b2908aa337383473b86cd201a13441fe86d923361b840cf90350de2421437486dd004e01946ff8d231c5e2e6c5d38d9f21d2348481c83310d3140d673b86d907fa3834366900d09a21b7481a8d4f1a821ba407380651bfe41d4885902b0d3140d673b86d90dba466c370819f07fa039c03290350dd2152c6ee832d205605c48f28eac9bbb466c370819f1cee1b6403283fd0dba40d43748ddd013a383c7908b8119ba009468690371bfe039c80684d10d9a3dec70691b50d3e1a643758de720ea0d6c68f91e500963b147899045028205c45d98ba50de61bd417f8f2905d634928cdd1e71cee1b6470686cd201a134436e919b21061b5c61e86f100ca37fc69191931a2d420e36e8e770db21b34706919b210a1ba401386f123ce0ff480684d1008603a4031902b236a378c3759083187a348c68b502b835a0cc46de519b8dba39dc36c8e0d1cfa1b34806919b1a9e350437481a901ce37fc83a910b20560cbc0974f8b83523e2a8c9c5fb2325466e1ab83432335350636c903502c63502762c06704de4362706d13d201937fe032908aa39304246dc4e7786b61b741aa900d1cee13448e48d4f201a1bc483a834f1bfe0d1c37951c9a01a0d5437884ab1cee47241a386f29b8306b409782dd1b8139de366900d09a21b840cf8e771c1a34f430286eb1d8a44ec68d4ec59cee40347628e910ea61bc466385e50dd2092436c4ec59c1a1b840cf8ec501e60be47554ec5a3ce383430085fb1cee1b840cf86cd201a134476291df0de218fc24b901f1f89477e30286eb1a7a1b3480684d106b20d14379913b1ac53b1676286e91c1a18143758d3d1cee1b840cf86cd201a134436f814d06aa1bc431f8c992276477c6998f7b199e39d408286dc9d8b383430286eb04d239dc10b8ec5052e1bcc370819f0d9a403426891a309c647441ad8cd2a3a318143758d3d2275468e30286eb009609a469e82171e0a2ed48d181cd0dbe1b6403291d09f0b2b0c7c28ac49c1b383489e900ca33f467c5288ad51d7633aa706ce0d0dba0d547148e771d420d1c3794ea1a01a1b6403286cd1fce1ba46ec91570dae106c7504e299c1a38a436e4bc5a12e449a714ce29068e1bca714ce7706aa1b840cf8e291a9e40342688e7d23ce125c37886cd0db23f9c03286e9178a0d3c5dc8dd90ae61a646188e75207a3bdc60e4e29a01a134473b835523ce125c77c8e290d9a1b840cf8f7b1b9e028480686d900ca3f42750c6cd201a13447508f8118d619f41a786a09f033e043784ea18db231142128d470dae00846dc4fd186b60d3c6698d630d421b7c3548fd119321ba27bdce09038a334a60ecf17183a3dea822d00d19a6358c70490451d413e2e806849700ca039c77c81709cef403425583550de13c7625586f10dba1b6416280271e3a39dc788501fa03e1bc273ed00d09a20d54378863f0d9a11842558d1b1cfa107436b86dd1d26376437482490db139f61ad900d09a2118430383550de218fc36691d51cfa403425591e71f1630bc24b4e7da01a1344366846103520d5437884ab23aa382480686f10c7e39f43708cd52086181c8f38e29092e448486a812707c6436403286d89f6f403436e86d9094a3edc0a68f90a08b411436f4bab97564572617c4ad0d4144965e286d69cef12946d181790dbd3c9e79386e8a3bf41d436e4d0d9a1a1b62726ce4d0dc1478623f849699471bc46518f489ad71b640138db8a073403425586050c6a1bac6b7825f20721b6404e8d6aa39f409419986989fd7010c36b8cad1c063faa785c1470db942ce5da90b29c6745f46344d27977e349a5bed1990de53c2636191e2a06340c436c4d7d897a35f2834c42320d12ee63688dbea33747243794d138de61b2c31e866121a6466283ec6e1215a42ec83e8c669aab18f42ce8d54a30f461c689517da2fa344a724ce491a2532de65b8d129a4f0b4469351998d02137c6a651858bfa46128afc6eb0b4635127d2cfa51bd2457c63450819e963d245c8908099cf412c6738a3914a63bba689ccab1a25465e4718ca097672ecc79f8ba318c93bbe7b98eeea32b453c36f51938d0a1a926c8c6e307fa3eaa5e4cde91791342e71b8e5da2d23d228a5ce9f0e6a452a629c02118a5322e6458e5ca16b17fc8008fa3216941c607090709ceb39d436c5187a30e1bca819cba918d240cc64d4ec187fa135c7ab51e5a246479266ec6d922460ff47078db89ca707b40fb8e52a1bf437c6694d0d803e36e2777cd0f1dde2b547648f71a3763dc46864ba397463c82882d10519b947961fe91e49ddb3bb47604cdd99ba) (q (ReplayFast.packedGroup 6 0x3e8c6138f42a2e3403436d917101ce059a85ac6e120f22fa467890b4a19744948655113a226424a7bac0270dd2008436b85091eea3ce47d18c3922e9467e64d8a49233d444e1c691129bb73be40b651b19eca445c67d89151cce238c47c8911236625e46c38ed9130625d473990572361306e60d8dda9c07449426b86da9f4f1bc46a18fa6a34b1b844d68fbd23493e5e07880471b75339e676911719f6245473389771b0e36548db88e311f224448d989731dd639c48d58a29147642844bd8d891b1a3b346428d5f1dc228b476790611dba41441e1886119cd340668086daa11b304c8464d0199e234028a4d14902cd4416811885ea02334f416b8e449d933aec7b98eef23762b4476490112209413626984cf1f17403436d513582ce05a477c873d1c2644c437091351ead44fe37991250db6135c37091310d02137c7f186a10b420f4c678913f1ead459e8928cad03fa07fc86482969ba339c48d389ad23ae474a73cc6e1224a1b6c26b8ca7197616846788c67090644c271cc19b1a4a38e288ac6db0b464452698c19b1c15446637585a3223142960798cb52149397e36b8fd51e31363e36d85951b1d3fce61d8f1aa00b40143704dd59c12375437984e31c26137c7f98e5f1b9d41be36b86db1fee319c8378f3a9fd736bc0828f10a23f3a148184db58dd23c8c78b81d1212e36d26bac0d1018a1bd271ecd4f1c7942de85b86df1a761b726e5d1250db6135c8d791329b571ba46d58f269f7f1b846788c670d0e3d4a8acc25b1c2933a689286db09ae1b3488e4ec1a24a1b6c3678ec0a0c328b48304d578dc2137c37091250db6135c35f8fe30d023d5c1e98f529c43066c7104f958dc60fe42738f56a2871b646b591431d3a05a27adcdcf0e6e3d6a8e7d09b239d43ee89286e2a16b11ec7984fb38c863ecc6b65163856e4762658d0971b7145d66a18ea4a3cf18cc71350eb85ce43aa8d8d1b119f9471e36b80ef238d4496892900d095645461aa86f0a24b44940a386dca24b40341aa86f10c7e1b6489284d122a2479c8ba8cb1092e11d423986dd22c634fc1a790b50dd132c68ba900d224a0d5437886d9083a1b7436b91631ca945d68ba8cb10db942d637886cf193215e432990b521f545d68a8900d06aa1bc431f91250d9e134437591751f2a355c67491e7067e125c379847522b219fc7df4ce9a24a40341aa86f122ea1b6436e91631d3145d689286eb0b32454480683550de218fc36c84d122ea33a4370819f0dba458c6e5806523ce125c07384731a7e04bc3748d75223e3fac7d14dcb8dd6403489283550de233a4370819f09a218fc8ba86dd1b961b5c69886d89aeb40341aa86f10c7e1b6489286cf09a235d48a980af1cf23742674d00d09a244941aa86f10c7e45d48a886d908e2479c24b81a919d234c436b51518db21b741aa86f1201a44948b1915122ce1b5c7c5904d1f2e032436c900d06aa1bc431f84d100ca067c36f86dd224a1b3c6918e0321b2356412f907304de09cc69991650d3e112c1ad8de71a6e437c87a8ba31a353e5e80686d90dbe1b741aa86f1224a458c7c58e991f2d3e2e8a8819f0dba3e2c07391449f171b6436f86dd06aa1bc4806912522c6459c36b9151033e134431f91750d9e1bac69891e71f1534c680686f10c7e03cc20d8f79025e1ba4698911f0bfa3e8a74cce990db9454637086df201a0d54378863f0db2449436784d122a201948cd86f309be2f2c375804b205236f25e5c3550de2403489286dd22c618fc36c86cf09a2479c7c5519ba01a13441aa86f10c7e466c89286dd22c645d4879821b1f2f1b641aa86f1201a449436e916309a218fc36786eb23ce3e2e36e91670dae039c7c58d3f03523d247a5834f0dd2425c07e8d571f2e2f2a8a8c6d906aa1bc480691250dba458c8b386d709a218fc37086cf01e6107420d8f790dd2447c7d1868522a232c43754dbd9aea06a46de835b1b2138f671e8f4aa09b012c095904d1ff934c60258d309c7b38f46418feca053403481282732051436636c900d09a2019489290d907fa166c1c583af07ea067481d4e799bce39e434f507380fa01dc8398e8921fd346e8438c64a2eb34f416c82d722e9455636b83ad092e2fbc78b4feb80961bac2fe8feaa24b0d3c8924e3f9c7e1b72892d00d09a232ac8f38355068e1d2c1ad86f10de618fc25586dd224a455468d84970352039c77c86d91fce032403286e902e23264325864921de1bac02582d9192943be8778f9f08fe434268dc6f1201a107422684470dae34ac68d90df1d223a4a892c6dd028e40341aa86f1095618fc1a386f306b61d2c8f38cab09a206a40738cb10dd645ac8d786e1224a125c36c8fe7019201943748c9923c61aa436f8f5919460974132828f2061328e36e86d91df201940b880c919463c846dc8297175a386c70f4ca38dba3a4411e82431946369c7dc5125868e1bcc80684d106aa1bc431f8cab0dba051c65886eb22d619f40d486d91fce1ba480686f1095632643248e9522493556748824b198d43be8778d5518cd442e5999186a33740348cd84ab0de2442c8cd900d09121b640328e7d0dba039c25286df09561bc48da82fd1aba134419e86f322621b8426f8331069a06a473b86cd22361ba48ed8eb11e0e40ea8dad00d23361b7473e80e70db2019424781a9094a1b7c25586f11cee) (ReplayFast.packedGroup 6 0x1dbc1ad86e1090e44fa6e5d0931682309c36c824914620d6c4f284ab12d623c436e84a90dbe34ec8c7900d10f2214482b8ced222e238c47c8917233a25ec64289851b123b5477086db047a090c6fc8bdb23a63af468489771b0e3b447668b730dd21c9c7488e0315a20d54598876f16260d1c3798cb71ab63adc6e586e113563f8c8d7868109be417c6ca85a10b2a1bac52f86a119fa46dc6778d0712e63bac83e8c9b1f363b4c49084410896355a83ec9ab1ce246ac5149175145a47048de907d124138ce36e814701ce449c6c58f49207e03f407a82b71c65372e61384ab06aa1bcc701900d0db61b6425486df1b96168c3758c8b85b233026e5cc270db212ac25486df0ede0d5434c8d3d1b96330636e80e719813b4e69d918f10a21b6482b8ced222e238c47c8917233a25ec6c48bdb23a63af468489771b0e3b447668cfd1a0e25cc7758ed3236e418473891ab145245d452b8edb190a3b547708b731ce63ad476f91bf1916294c75d8ceb15aa340c5698e6d237629347b98ffb2096449c010904099831bac10d814d049208f436e814722ee37dc0358e85011a33646c58f491982395a672c14d0dba039c0a38df7033602348b1ce3b1b163d2408f8e569b9734f461384ab09521b7c0a6900d0db61b6436e876f1b2e372c71d80e7028e37dc08f808d22c5424e1a39092a2c7458c7a45093a1262c4c61384ab09521b7c36c872721362b4433086690c76090c31e8cef19ca24848a586d706b627944c2896b11e21b7469d918f201a21e4428905719da445c47188f9122e46744bd8d890db608f46fc8bdb23a63af468489771b0e3b447668d49236e41848d989731dd637448d58a2922ea295c1248a31190a3b547708b731dba45dc37080e716823a44701835516621dbc3798cb71b6e466434084df1d6e30447ca84f51816439c2d185950dd60b6486e8fdf22623d4c5c48168a1bb28c43748cf107820ef41e28c2521ba408464d8f2d1612419428882ef1afd439e6058c110dd21b6c65d8dc318aa33c41de83c5184a408479390e717be3c3c7b68d149f2b304437084df0d024184514917514ae28c41ad89e5184e12ac4b588f10dba12a436f8d3b231e403443c88510db2415c676911711c623e448b919d12f632144c28d891daa3b845b98edd0c7a18ec84d86e91c061b6c3b78f951eae0fec65c8cbb18aa2fec6068cf107820f1c1e28be5184a437464d8b091f3618a473f8ea7204231b2606c6e109be1a047018c270956403436d91311ea6429c6008c0d0712396a65ccc270ede0d6c37084df1c063d5c340863b213612ac80686db0db2168c34b83d3226a44c47a98b899d0a300481f8b88a127309c25584a90dbe426c330863b0dba45dc3708e03201a1b6c3b7835b068e1bcc6db868109be18b4319861b1976424c1e98ff0a397011c8e54ce599ca32e41a386f29973309c255900d0db6168c3b7861109521b7c84d86dd197245dc3704ce5984e1b64121863d19de2d0436e84a90dbe34ec255900d10f2214482b86db047a37e45ed91d3049228c43748ad106aa2cc4672808d068e426c61384ab0dba32dc75b907f01ce05a2672cc270db2092437486eb14be12ac80686db09521b7c393909b22961b5c1c582430c7a33bc31d86690cc22d04518835b13ca25ac47886dd1a76463c43c885120ae33b488b88e311f2245c8ce897b190a26146c48ed51dc208f46fc8bdb23a63af468489771b0e3b447668b731d222b441aa8b31224e32047fd83470de632dc75b8ce518ce3fdc8288e651a0e25cc7758ed3236e468485c8db71d7e3ad477291ab1d8e46b46d88f9b191946b636b84191fe946868bb86e099cb309c375834709561b7425486df14be3fec8a586d719ca45dc3704ce594620d6c4f28c2709522614255896b11e21b7436f8d3b231e403443c88510db2415c676911711c623e448b919d12f6362475e8d0912ee361c7688ecd0dd242b45158a3f14aa3b6c65b8eb70de6321476a8ee116e63394568876f217246646db8cfd184a341c79389730c623bac5898ed3236e289c51d8a511d7633ac56a8eed193645f458482f1234141fe3798c270c7a18ec330835b13ca12ac4b588f10dba12a436f8d3b231e403443c88510db2415c676911711c623e448b919d12f632144c28d891daa3b8475e8d0912ee361c7688ecd16e6380c36d876f1df2384c0a686e1135644e489890770d0242e46788d95161242ec83f8cfd236e289c5898d071476326c4b991ad2379452e36c86dd00d60084075914b02d143d636c80c500f23c42764cb9919de40fa6c9c1d700da3bfa810c385204142d660b86e109be1a0485a51d799da445c47188f912223af47de91d323ae1b826a4cd951da626ac7758fbd1a9146f65158a23147e46f2638c02501a20514020821d18e1368e36e801f01f6368a8b2c6bf22ca1bca673d18f19da445c47188f9122e46744bd8d89122234244bb8d871da23b348d989731dd63b4c8db9061145245d452b8edb190a3b547708b731dba4144673885f1b26412c6458a531d9134de0dc81bb209145961a186f0a0e71cdc09a50d98dd207347d85175947a28ec8a08a2299df361467786f2a3071b74010918323b13ce63458d7aa127137c3628f56984f0d543784f99995a353c69e84491f31397e36d8cb500d6397a601c6f107ae37bc5f58c0318ce))))) (q (q (q (ReplayFast.packedGroup 6 0x34f421e860d05f63abc60a91cd0cfe3efc6a58e2718f64522757c3a9196a1bcc7fb8d430c9635643478e271ea60b841718eaf2291408627b86dd19761b8407391489a8b1b5c1c583f90de613d427b84f308b6117c82686eb0a12365c8dc90690c22352c6a18d451c6a317c7c485451e2b31ac7bf8f149e07353c72a835522a213e487d911f1e06426c69ac6f309ee13d464c86490c961b6c279904d1a6a40842ca85a1069e3a5a810c34f0d3d34d636d86d707160fe437984f708b6413433f91ad1e7640746078c38a35b1b5c33e8f7f0cfe0e2c34a85a10d26319c6b691ad21a13c0e27c90fb0db6353c72a835522a2447c37984f509ee13cc89186dd069e1d2c81f90250b4616542d082970dd636a461686f31d2e352c6a64da989f243ec36d86d707160fe488f86f322463e1c13d85b70506434c7428da91e0632c48608d349d2f1b5c1c586f319323a5c887864918ce2f768d69000985b1a443408f090dc245dc36f503f8db61b5c1c583f90de613d427b845b209a3cec81f869d0d3235ac616867d0c7630e4375915f1c6a15cc2a28bdd1f1240845fc8c6aa07f1b5c37984f509ee13cc22d845f08c2353c69e84450c1a0bec6f78beb1d4e40fc33f868f1932192c80e8c66a07f1bcc826869f1a96389a753cdad0c4e3a9a616c6d707161bcc27a84f709e61b748268cbb0d3a1a646b586e10cfa19fc31d8c0f0ae63e247bf8c6b1bde2ffc60291771859447e36e86e90582353c69f4c0f84360f3c1e886d90dba353c6338beb181e1ba412482c11b6a03cc7bc4c0f888e37ba61cc6d70dd614243088f351dea2f7461c8c0f204241ba804c67f186e0d1c6a64d4b8c9a1b7c31f863b0c7a192c3248d4b213645dc36e4d4ba24a1b6c82686e109be352c3409008a0ef384c83b51af9bd202146ce4c8d8956309a674c63f19d1339e656838b025d2f667168bd91e453f061248fc0a21f1a843b486a29ccb1b6442890571cc93f1e4308fc710bd42f602f90bc9ad718f42d08698a2c71b740738e250336022c8b14b998c7a168434f4c55869e2d041ad89e5184e12ac80686db10f225ac254898510a223c436c86df20ae1b7469d892123ae46cc4b98eeb1ba246ac07390931c062b441aa8b310ede34a436b8c5518fa2e640388263178a38946b590d7052e26ac51886f3196e137c3408eb71cc633c48988fdf1ea605a40b78c01213633648b591cd2026297c6338ff71a7a316c6f68cad024a443c4838f9b1f26339c6464c55868e309c36e84a90dbe12ac701834f18aa46bc84d9177212634a436b900d0db60e342d180e70de6447c26f8681214d46be8d783470de5315662a8c270db21b74638834f16820d6c4f284a9130a12ac4b588f10dbe34ec8c7900d10f2214482b8ced222e238c47c8917233a25ec6c489211cce25dc6c38ed11d9a321476a8ee11a9246dc5168ecf0db6475c8d989731dd637448d580e72126380c568835516621dbc81285a10b2a435c14b8cef0de6344c86984df0d02466470b8e630d4234cc6788c671a7a3f7c63c903f1de6449c6328feb1b5e007c13e828101f237d480c910916ee3c1281fcd3d196e3adc36c86dd18e240fc13c8bb504ea3c140a3862d007a2da458986f519360ba45844c55869e424c61384ab201a1b6c25486df0ede315465a903104b6435c14b86f31a263f8a62acc270956424c36e8d290dae0d3c5a0835b13ca12a44c2896b11e21b7c69d918f201a21e442886d920ae33b488b88e311f2245c8ce897b1b12248473389771b0e3b447668d49236e418436d91d7236625cc7758dd1235628a48ba8a57190a3b547708a2d1d9e3b740738e0315a20d54598876f1de2370c1fc83fb09e20d1c3798cb71fc632ec3408eb72136198431d863d1c4e45dc6778c551fe22c4c8ad8c0ca03b15dc80e4ef1984e12ac84986dd1a521b5c80686db0db212a436f83c1078e447c86b825b2062449c742802718fe1ba46788d430a1a18f4778511fa126309c255900d0db61b6425486df0ede1bcc7f1863d1a2633c414b8c7f04b6447a710c2b11c4136ae6a18daa9f4b1b7407381471c76048c7d25093869e372a834c6110c76178c834517384ea2ed413c91729b97309c2558dcb0ede403436d8e032126405475483470de540562d1860b0d313aa61ad89e5184e12a44c2876f095625ac47886d9201a1b6c1aa8b3115a2380c36e86df1a7621e44289057047a090c6fc8bdb23a633b488b88e311f23af48c789171a1225dc6c3919d12f636247688ecd049228c46428ed51dc22dcc8498dcb1d221ba42f18f430c963aa45899015124246cc4b98eeb234e46ac6a491b7239a2d0439386eb19ca0d1c3708fe30d02137c2d086a119de319c6258c491c6641e45f08ef70042337a80ad1cd1682365c30690150d4245ec37089ad0d4e1aac6338d95161632dc63c91b71d6e359c64d91c31d913aa68498dcb184e1dbc2558e030db2092437484a90dbe33a430086eb0d421a043708ce51d523bf436b4ce585b233926fec19b1f99372e6e583470de5372e8498dcb184e1b6412486e90bca3a4425583551c06403436d876f1bfa0d1c8e68cc10b42356c6334cc199d2309c2558355201a1b6c36c84a90dbe1dbc34c8fe31a7a330437051cd8b2a47326adcc270db212ac1aa82490dd21dbc7488d5b1c0637946358ce90dd612a436f8c8b184e) (ReplayFast.packedGroup 6 0x1b7c5f688f10dba34ec8c786d920ae2cc45a08cb71d6e21e45688b131a9e32d4035807100be402c8a386d71fde40942d085950dd6297c6338c7f1d0a37e47fd8f65222e238c47c8917233a25ec6c48d8d1d9a21445bf91d31d7a34244bb8d871b2a46dc8308a2d14aa3b3c6718edb01ce3de47ec86e9146242b45138a3b14a23aec6758ad51dda45f464d8d7116162c2484b808b011a30fc3108c9f1efe42ca860c6eb0dba1b64379845b08be0b6422380e722b645dc71186e90dc204b48cc83bd078a37b42d886f721822f62809c35b06aa0d3c89283470de63a643788ef92026426c65e812902d1404e8268f0306b644941a386f3069e0d5437891010dbe3a6436e844b202531f65618ac51f3a0a2c146827b18fa40c25f1c4610e960d541a7835b224a413478186f1068e1bcc88086df1d322fb436c8c3108b6117c6a78be3196a2fbc78d90250b421654633864b1aa235846c98d591e8613bc6e58cc91a7a310c34982fb1c4e353460882e11b5a0ba417385b5185230942d98b8517fa301464f909718da31bc6ba4cc9a0261b726c9cef9213632f409481689aa30d1c37983550de20d3c1ad91251e06413488086df1d321d2c5f68be317de3c6c2d0859518ce192c65a8ef9186238dc7a1909b197a04a40b44bef996a1bc436c8d4f209a0e2c22483e50dae1a6472a8d4b17b92f8e37886d91e06353c8268deb1e9a0e2c2d085950dae319c0358e550c962f725f6cef90dba1b647818d4f209a31e45f68be317de3d348a38deb204a1bac656838b0dae00840358e5501d639446a891c702d233441798d8b1b26332478280fb061207dc7b38cd69d331b648268f030de230c46a78c8d0c7e3d648768d59239a1aa474c864b173234ac6bc8c6708923a025eece3718621b647818d4f209a43847a184a921361b7c8ca872722953a8e3798c2b21f613bc6a64e6f986238dc73790e11e8613bc7515101895244028d6c6d7071616848d68c6717ba1a82618cd4f0db230c461384a90dbe394c375834f1d221b743a58ef3004234a472a80eb1ca2362c14882f301f603e470a81ed03ee35d2779cc31184e19ac646900d0ede413478186d71de615cc7f9844718653bce36c86dd1a9e1ba41608d3e9ca730c4646900d0db6309c3b7866b069e365a618c6dd18620b0436c8d4f1a7d30c61a786e90dba1b6461891510ae6403436d8e53196a3a44781904d0d960d54779909b1b2e32643758ff30dae00848ab80eb01a6362c6cd8f59068e1bcc8e68f090d5219246a186df0d4240041b78be301fe111421e8f329fe71b6c7fb838b0b2a3fca779c6e91ca632d461886dd0db24544365900d0db615cc7488f031a9e41348ca86d71fee0e2c6c786e101ce45228cac6dd0042455c0758f0d01a645240b486e11d3a4652618d1511ca61ba42b9834f18612e2e24c8cce98633c0c82691250d9618fc36d8d79186216542248ff39fe64222729c6e9088e454436c8e911e061b746a7904d224a1b6c61980211caa34a403580eb1e1a0ac415b80d301a2362c7298cad07260e2c77f86eb1716075c10d8c69059e0d1c37986c31eb2138c36f80f91de631cc8ac4e53a24a3c0c8268f19228e409436c86dd004203ac6c58e911a5203440698d4f1caa01ac78691511e064134375821b0d963d641a382f30de6385427186df1ca203e47294c338dae1b6c1c58def1e3237ac5f58c331a852e2e6cd8b8b1b153c0e36c83471e060ff489286da9e07111c78150fb8c9615cc7a24f039e0639bc71b915109f243ec36d911f0de613d427b84f322461b748268d47213644f47fa90691a9618f47a2857320124724833d14902d21b8477c868120cd402689184f309f243ec36d86dd1a521b5c1c58f031cde454488f86f309ee413465a90091e7640946168c9f1b523532804d11f22a23c0c7378e3709ea13dc7a2857309f243ec36d86f309e6402460750698dba13e487d86db2246351c7fa8d291e0639bc8a883f9223e13dc22d904d20d21bac87d86db0dba448c69486d707161bcc2bb8573069e46e42d18ff718723cea7fac6f31e06454427a84f71d22352c8704d478dba3c0c71b9151223e1bcc27a91231a8e34a436b8ff50c1a35b27fac6dd09f243ec36d91230de63c0c71b84f51a8e34a48a8911f09ee39bc64c86490c96375c826834f0dae0e2c8e690d11a863fdc7fa4f039e06447c1258d4f1caa13e487d91511a8a0d3c7574d4589f243ec36d911f22a23c0c1258e911a9e39546a290698dae1bac284838b09ea1bcc27b8f8907f213cc22d845f0b4618448348d4b1c6a3bd47a28c5f0a8a149478a4d4589f243ec36d8d4f1a8a395436b838b0dba447c37984f71e06092c8a883f909e6118422d845f209a0d3c10d8eaf2136352c31d9021207e0f4c6168e271a6a37bc75382d905f534d66a780f308723d247a9808d22913abe36b86db0de613d427b904d193247347578d349a8b3c0c125915109f243ec36d911f0de613d427b8d4f209a0d3c31f8c99239a192c6bc8d44a20b44144304f039e060d548a884f921f61b6c88f91230dba353c31f8e9b1a8b395469a4f0386aa454427c90fb0db6447c37984f509ee448c6a7904d1caa1b5c7818cb507520f74658834f1a8a086c810909b19324734757c64b1fed40861e786f30dae0ec41d483dd196a13d427b84f30dba11846a7904d2042)) (q (ReplayFast.packedGroup 6 0xd6c6188e05212634a41aa84a901ce44d465a909d21363bc43708d9702ba1b7c7ec8c9f22b631c466c8b711e022ed45c98e8505022eaa778c6db0de641348e686d70716424c3408ef1204a327c8698e6318a2456c8d686e8a13b44d465a90cb209a30c465583472016448c80686db07fa0d6c3a59151069e366c70284a92126039c69486d707161b7c379915b1a621ba437086811de240941e98c9f1ea642746898441087e35b2778cef11e75427637990d3209a1b843408d13213a3f8a89ad0cb186232ac1a3900b2246403436d83fd06b645441a78d9b1c0a12a484980e70dbe1bcc81891350dd6096c8668c9ea19730c465583472016448c80686db07fa0d6c8a8834f1b363814254909301ce1b7c3798071226a1bac1318c9f219b403436d86f3209a389437086811cc633c48338f53213611048665135a01a1b6c618904d1b2e184484d91349b37366c80686db219601ac36b838b2016017c0388cb5068e1bcc27186df069e45448918cab209a18f42d08f3b203a1ba401390cf1ae642226cdd0cb00be01c41a386f309be1b847098e09201a1b6c80583fd0e96448c6cd86e9004e0b041248f1122ae409464f8bb71e7e3d6a8abc3470de6138c36f90cb00e2403436d84df0dc201ac36b838b196a0d3c655904d1e76408c844909b22ed422626f86e11c2638248448de71eb5366e1a386f32196402c278834f06aa32ac6cd915719321aa48445157868e1bcc27186df09be1b8484d91769b37403436d83470de6137c0358cb509c61b7c37084f1069e0d548a88cab209a366c84d91769b37165464c864b0c9246b2865c3470de6137c3708e131bed402e8059025184e403436d83470de632ac618904d2196168c2d086eb06b61d2c1aa834f220234647ab86df2126382426f8e130dc2366c1c591571c2a32d40388deb2046039c7ec915b22ee066c66c8f5d024e37b270accab209a0d6c61883470de63d5c70984df1bee1b828abc74b0dd60084075806b22ae362c78681691fb2034407c80fb1c2a31cc1828dc923b200dc0f68d749b371d2c37586d7004203ac03591571b163c346cd81691fb2034407c80fb1c2a2dd46398d75060a07b48ec500b995641341ad83470de630c47ab84df0dc2402c7098df6986332ac36e8c3105260a546948e9918620d3c1a386f30e96404c36f900d0db6454436b838b1a961b74379900d0db61b5c1c590c907623c0c82690cb20da34e48cc86e1029a1b648058df6a0274544781904d22030d6c1a391010de53a661ad834706aa0d3c37991251d321b6a618cc31224a1b6a618cad118621b6478186dd1a9e41341ad83470e960d541a791250de632dc3788b31168221e48808eb70dbe34ec82b8e99202632d4035807100be402c8a386d71fde40941c58deb1a963eb463f8d6b1ef235843748a311c6e43847a1909b10a22dfc8e9907f218135ae07386dc9ac3413478183550de20d6c1a386f322021b7c6a786d90dba3584892834f1d32404c3a5806b0dae0e2c6a58fad18fe3a1465a91470dd6402c8128f4b1e923f6407c808b011a45cc64f4fad996a413478186d900d61b5c1c58deb201616542d086dd1f5a319c3708beb1ad6039c8c584471e2d35ae61886dd1c6e3d0c84d9176a027404c1ad8355069e44941a386f31d321b748268f030de2440436f874b15a230c46b58e511a963fcc71b90e11e8613bc84d863d190e039c8334c878dba0adc158835b06aa0d3c1a386f31d321b648268f030de2440436f874b1a9630c471b8f43213641c46348c8716622d0465b8eb70c76438427782c10dd21b5c82b8d3b10f2116c22f8c1718fa32bc7598ce120820d841b38c6b2272146c7378f4f1e5e3c6c3118bf10ded3fce89286d9202639445688d4f1fe641dc69f86e8a0ef1b74230835b06aa0d3c1a386f31d32413478186f122021b7c84d90710c7a18ec3a58d6b1a961b5c22d845f1a9e41dc7538d4d18ce363c2ca867f0dc241ac34e91491c3234f40768cb29a9b1b5c60c83a91fb637bc37080f322913a9e7538ff718ce2fac6f54ea78de6165433f8f1b20d61a7470c83bf1a7a3a9c17d50778dba0d6c1aa834f068e1bcc74c86d9209a3c0c37891010dbe1d2c6b58d4b0dae415c69d8b31168232dc75b88791862116c22f8c1718fa41dc28d8f8909de32bc7598ce106c20d9c89c8f4f1a9a3cbc31186910dee2fc478d51398b6616c437b4caf90a2426c36c8d4f195e474c89c8f7902d228c483f513981ce1b7283bc6dd0de6039c84d8169229241da7f9c4610e960d3c1ad9125068e1bcc1aa86f10dba1b648268f0322021b7c74c90131ad639446a58c311a9e365c6ac8f430dd613bc7f98f791fb21ba417d85e3227205346fb4ff381ce1b726a5c6d70db23c0c36e8d4f209a352c32586491b2e47347f986eb1bd63c642d091ad18ce1ba45f582c104923de40798db49ca30d6c1aa834f224a0d1c3798e990dba1b648268f030de2440436f874b1862353c0108e5501d639446c582f317ba352c6cb90ed0dd6372c6dc90f5052203446e38e149ad71b7436c86f11a9e4134656839307161124221843b0dd61b5c6b580211caa03ac6c58cd11c6e2f7477f80ff1a96192c32481db239a3c9463390d106de3cca809d01308c20d6c4f28355069e44941a386f31d3225ac642904d1e061bc4880898517c642fc6af8ee10e96) (q (ReplayFast.packedGroup 6 0x413437485070dba3bdc64186e122e2349463491e118963134622819b1c06055436c90a500421b5c2128c77195201c41aa86f10ae615dc2d19125209a1b5c1c6906f1e7630ec79583291a5531166268c4506aa32ac6eb51e1a09a1b848f08cb52122066c63b51718dd245c482686dd0dc2066c36c80211b4e1b5c82383550de2182c6b651718dba051c6268c4501e61b741588f4b01fa1b7c7469150a3c341346d386d89b67449443c504da24a1b6a618c6e3186241346695125a24a0d6c3715181a302342272fce5f02cd40361ad8f56a1bf18fc36c90df201a06ac6d950dfa1be1b8c8f086d90c7e403436d85a30c7a1dec84d8e03168245c44908db303361b844d59133229e137c1a386f2a29f403436d89e5229e26144b5887920b23d9488b86df1a76465c8c8897b1b1236347668c851abe3b8447188510db2415c5ed91d311f6245c85c89771b0e36548db8a2d1d9e418476e814701ce1b8c84d8fab1eae19a4335866d11e2456c8eb91b312e63bac73891ab22ea295c7528cf1212a3f7c5db4ea58dd228c459886d9215a288c51b8a531a223a945688ba922de30941a38ea2975323c4589896b19963d2472c80f5056e34bc5d48cfd1ce63ad476f8ee91dde45f48578d8521b53a9637486d90a8e16fc7528c251e4e1b5c0358e9ea26718fc36c900d1b66066c3708681068e1bca8b8c6e3201a1b6c2d18e030c220e4c6188e451e363d5c8b884af2265437e073863f2136403436d90df0dae44540d19098a1bf1b640d1904ea3c3478407390dea3c3478436d90b10dbe19a41ad86d90c0a168c31f863d0ef6426c70180e71b6635f40d586e11c8a3d3465a8c210dae370c2578f571a9e119422e90190e4e450c37485491b55308670180e70db200840a38e9f82d23a7c36c4f4d8db2478436d85a30c7e1dec84d8e031e9a445425786d71eae01ac6a790190e4e465286fc77b0c7e1b648f08e031b66066c0d186e1229e437c36f4db3a136413c82391150dad437e30291e10db618f43bd8e030db2437c32f8db319e230845be8f0d095e0d047224db39c0618f48f086db0b461b6486f8db30db6009c01086e90dae15cc7e750df8db2437c0138cff18a5437e8f086db0db218143bd8e031b663c3426f84af0de60d047224f0da3c21b6c3bd8e030a0a3eac06990189b671b648f086db0b4618fc3bd909b1c0636cc6e18cb50dae05a40a38e9fa32a1c9c74f5019a1361dec31f863d1a9e4064232845d01ce3c348ad86d89e1b1b6480686db19e21ba42a485e50ae63a946d586d71a5201ac1258169229a3a7c36f501986b61b8a85cce671a12248485c89109b570f041e38dab19e1417636d8e030b460e3482e5165a24645947ac4dc58dd63714780821120313a7636e80e70db234a47e6802100d63a747865073a0e604ba5e7cf49179e332a6bec19b21621b7c36e814d1c45375636183550de13e2e26184c71f152ede65a816896f71bc43608f80a20f068c37186cf220d308e6118dd69fd334f416c8fe91ad13d1671b8f449c430adc7104e4d88fa3932718c3450de543663718c31209a35928f0c35b224a1b8a8baca2922e930de1ec8c369f53137c7d450679c06419a8b9d1730dd53ece2128fb297eb304c5fa4d2d9bce406a800c59b1ad1333681282671ad13bee89286db0b36380c77d4cdb8dd61b5c28a8cda9a57380c34d4d639c061a8280dce030d3d35a670186989807380c34e4c37986e300a7d4c6cb1f513dd67ba86eaa14f40348534e5f80ca397a8b9c25b22e5450e8a186dc9d07380c7414fb39f661bc25e4cbc90db9396672c86dc9f7f380c7df4e019c021b6287dd0fb0de12e667018b98a39b380c8e64d55991a3552693cbbd1a4d3a3e74786f09bc7380c6f14dcd9c06373288ace0322293d6e7ad86e0a2cb1b2c8b24cb1a24632c2784cf090de13dee6558f7aa263380c8984e7b9c0639ea7a0ce031e81331e6468cc69987380c6614ec19d821b8a864d12521912fd660a8bf4a16312a46134f178ede309a72ece371cb9301636b841b092e301478b4bf597ea3f1c36d4f718bf618046354d0f86b61b8a887c63b0c02443a8e5d1cb0dd5380e7018fd29ee73dcc6878f71216137f60a68dfc9bb337646b44deb9bd636cc80d4d979dee38dc7a4500b8db20d1c379900b191a32ac618904d06b61d2c1aa834f1a32334c37891250c7e1b6c6cb91cd07fa1bac6b1902507ba16846958d591d223332695c63f0c9619243548c671a5617fc8008d2d23c13336646904d1862458464f86f10c7e333464c8e370dd243640138e311e222dec5db81611ba9358e1a7900b191a32ac8268c3122c2449436d83550de218fc6cb86eb06b60d1c3798d630dbe35f43708cd31ef61a7c6f386a921be333464c8e911c6e1ba465f90d91d36009c7188f3b1e2201f40a681612009402e80686db195630c4805912307fa0d6c8a88d9b1c0a424c69486d7226a18f42d083b1203a1ba4073915aa26b403436d835b22a232ac6cd8c311c0a12a436f834f068e1bcc89a86eb1b2e18442d1909b197645dc3705135a26a32d480686db20160ff48268c3119560d1c891835b22a20d3c6cd8e050952424c36f8d290dae0e2c379909d21364734865902504b6473c79d8e85224e31fc0138c670dd22fac2268deea197432c80686db19560d1c805912307fa1d2c1a791511b36) (ReplayFast.packedGroup 6 0x1bcc32590b49c470d5436c86dd01ce456c3748f09068e1bca7edc5730aee3f6a881ce37020e440a7e6d12f052d42d6370868109be0d5437886cb0db2380c7618fe31732358c63a86eb171633c45f090b520f241ec6bd844118b63be460084831f9a388c36b8f9304363e641ad8c069f3331548918f98980f316c2208e031f523d646038d6d1c9a312c78791e92221312e6258c491e453e4e8878f9298eb2e648008c669c471b7c370868109be0d5437886cb0db2380c71186dd01ce0d043aa8339066e0cd47618fe31732358c80086eb204a2e2c6788d3d18ce31c46bd8f531fbe2f8485a8ddb18ea05bc7e68dd300e201e4041807b18e63f0466c8dc49f33380c26f83550de21b2c80686dd069e1a047f18d631f323f72711c6e10d02137c1aa86f11c06426c82e863d19e23f7c71186dc9c8b18147224fa986b6381287ec0e921f9334e7bd86d69c0300847004f3d97b6474a727ccb502d5382e0798e0aa1b31b2c6b450c784c6431a7bcc6dd01ce3de26ddc3550de21b2c7018dbb0dbe3c2482e8ddb22020d5436f90d90de21b2c36c8f091b020b647dd86d719ce42c4271864d1c9e3cf465a863b0c7a41747018d6d069e0d6c1a38cd31f5230243708d2717ce37bc5f986dd17a238847b58e3d08da19f48f3911097cf1bc4784863b0c7a193427190b10d962f9c5ff8c5718b92ffe5ff86f11f463a1c61a8fa698bb19f462e8c031852390a86cd0b10de20d6c86c4dbb9b76402c36e4dbb86aa1bc436586d904360b647018f97026e36ec36b8cad213243248a78c830c76178c7d98ddb02da382c0b38fa11c2637343708f392262048c5e78d431bae31540458bc89f670d54378914f0bc618ec7cb86d7213236ec65686cb0db2380c6468fb3231a10946638d5521f615dc6588e83092d453e16c813706aa1bc4365914f191a417464c8649198e05c46ae904c998f0d5437886cb191a417464c8d331e12057c66386d91c06454c7e54cc786aa1bc466385771d221b7482e8dbb1f2e1b5c84c804105b204dc5b786cb0db2380c5b4834f239a350c85a8e211a4e04548b38e3e998f1b7482e8c8d06aa3e5c36b90991b76010416c813716de1bc436586d90436331c6df8e371e92368c17d8f4b011602345e98b911bd2459e897916721c9453e6dd8cad06aa3e5c36b909921920b6409b86f10d961b6410d8e031bb605b47058167229e384c6e686e11e7244c40918bcf1a863e2462a808b1cb1453e09b816d1c1641368268dcca0033114800518d8dae10948c65133a2321b5a6d3d1d50d9e3caa800c687203544be8978e8504fa0a0437a510da21a3e648004f2b9c06353c0e48d1899531ccc0b44e658c961bca79cc6e11c723ce2826cfb50dc1417631f83550de14496892905c99cf339c8265105a20a4132887d10f209937ae8928deaa00340048265067a0ce41326d9cdb31cc930de61b904ca0df44948375119a232413288ad12522292e665cc904ca02340448264d01a24a3402802d005209937468268db31ba146c66d991b0a3af41346d991d69f7f3efc82650b5a16a41327e3cfc7209947368e6904ca2bf457c826511da23a41328e9cdb323a533ce6d98cf2a22f36cc88b4d6f9ade413267bcdb319ed329e653904c993b36cc64e5091a12241325b5cb6b209936666cc904ca2f341346d99178a25344a48264e7b9cf6413284cd09920993f768928fdca12b449484a5059a0b24132836d12520d9408e811904ca0c744948314fdba24a3f6a7f1cfe320993f267e4904c9fcb3f948264bf997f241327eacfd520993fde7fb904c9d9736cc7654e4b9b66392a722ce4520993a6e74d904c99e333c48264e8b9d164132741ce832099370e8928dc29c0b38148264cc3998641326a9cd5320993cee8928f3a98ef0e4c82650a58b424132622c595209947862d1904c9717166c8264f7b871a413265dccbb209947561fe904c9c9b0f8482651af87b64132626c3dd209935b61fd904c9bab0fe48264d9d875e413277bc4d920993d7e8928f5e98630f4c8264b87879e413271cc3c720992f3e1e0904c9e37449478d4f19a24a3c62846d04d224a380c60a908c9f533ea43795015a09a18ec80a4ccba2461b6489582431e4205d40b44fe9a09a0b5c7f45113a22641328ecccab1bad3a3606986d8a29b15cc8a64dd9849637626f3c6e922e20d6c37183551bce1b746418e8d21621b7c07391d89d1b1b743788c470bc6320c07391d91d1a1b7a6f3c34f209a0d6c64186dd01ce0d5437886e30d9618ec7019171202a358c3758de7199642c48ec86de99971b7407386e103361bc437186cb028e1b8c3708ccb179e31a471c8b871c1230c28b8c35b0dba039c370819b0dd245c477b86e3191a42c478b8d7d0dbe1b6484d8e1d004232d436b850f069e413436b8e030dba039c0cd8c83202a1bac0a382d91faa38fc71684231c4145c61aa91709aef1b7c0cd8e1d029a343c0428d771b3a1bcc6998dd51bc145c636e86e103361ba437885e322e21bac6b68c4d01e6320c6558c991a661b6401086d7084a3a3436f91af1c3935b637486f10c7632ac37885e319321b6401086d70a1e35b40cd8e031c9a475465a8e251d1a1b7a8ead04d03361b5c2878ef71c5a32b41c591369c9b41340738d3d0dae34cc6558ef72122125c7168e4d1f32339c0a181050dc647547bd8b8aa2e3)))) (q (q (ReplayFast.packedGroup 6 0x3f4c0a386dc9fa73f4c0d186e306aa1bc436c873303363fa47018d77191a399489183470de61a047f184df1d862e6481286eb043640345618cef1b0a398c0388bcf17c2419c5cf8deaa01b0d1c37986811ac634047e981a30dc639948918e0309be403431c8b131d861bac10d8fe317162b4452f902506aa1bc45cc8b31168232dc75b89e51aee32344b586dd21621b7c69d905910a21b6482b8bdb23a6261449088f123ae46cc4b98eeb234e46ac7bc8a31033626ac7b2911719f6464467a8d5f1dc225ec6c48d8d1d9a2dcc67691b70dd21ccc7f490011dba40cc5e18bc1029e396471f9183010e022c36b910320e215cc66c8cf11fee37aa76ec3470de61a046b18d011fa6068c3718e652246380c26f900d0c722c4c4f2819b135635dc8588985124241647b2911711e233ec8c88c8d12d625ec6c48d8d1d9a214436c86df20ae1b7469d8ced236e41845ed91d323ae46cc4b98eeb234e46ac8ba8a571d86297c76d86eb04363f8c5c58ad1204a0d543788b9916622d0465b8eb7018a03447bc8a3119ea357c7708b731dba1ba46a787331fd2320c5de82b72396310472c8f4b05f6022c07c8b711bbe336464d906702d23e6c2b9864b1b9a3f7c5fb8c3716f940ce8198bbf1b431b746d08e3e9ccb3f4c0d186e31aee39941a386f29ccb34047f18ec3171639943754d779fa6068c37183550db23de437486dd0de2066c7018c991aee448c1a386f30d023f8c26f8ec31f52192c6b18c4d186218e463a8d7b1ea641e42438c5b180e3e8c7354d779fa6068c6f983470de53f4e7e98d7722463a346f983470de53f4e7e98c269ccb086c62a4fd39fa639947f183470de53f4e68086d91ef228c47e9835b13ca248482c8f65222e23c467d9191191a25ac4bd8cf5216226146c48ed51dc21b7436f8d3b11c623e448b90b912ee361c7688ecd16e6214482b8ced236e2f6c8e991d7236625cc77591a7235645d43748355171e3fa4073812f195a400470191230e4e3a7436b8fdd1fb63d0a7eecd0106aa2cc47f480e7025e32b43328fdd0d020d1c3794fdd94621ba45a0901b1ac62e645c58fdd15a2305c8568c2b0c96361479386371b152e3e36e80e7171e397436c4b8f9a023fa436e80e7025e38dc71d8f4b171e2d9c3318b6f1bc61b647e98d75042a43cc17d82e71b6d378e7328fe3068e1bca6bbce651fc60d1c3794e6586b61b8c8f086eb1a022e2c10d8c5506aa1bc436c86dd01ce39941ad86e306aa47843758d011716086c62a86d91ef21ba464c8d330dba44dc01e8f971fd238ec63890a5204a40046338cf1068e35dc3798de319b23c2485a86df1c4206340c48f0100f23ffc6f84de39bc61b8c1aa86f11a02380c379868116f6137c6b1910f0dba3e4c69e80e7090e04dc7da84ba9e0306340c48dd29ccb308c71b86dd1e92009c3748c99068e3992680c35b0dc6402c36e4e6ba1e234a2817d02f1cd61b7a7c5cf8b18ee34025b8cb711e022e546ba4ba18db22e846dc51698db238dc8b485e51ea236e47888baf1d093ea637886c309be3ea2620cc4118b23e6c8cf4d2b9a561dec6014d49988a38e479d4b679e962d9c7a44d4f9956353a6c5c6f3230e46f48d5834b13c930066008f9a9a9f1b646a786df0dba007c07d80e71b15441e8838e5e99db33b488b88e323ae23e448b8d491a1245fa6a7c3551a9e039c36e4d4f8db2353c00f86dca20f066c88386e09a9f1bc470191010de242c4701912306b60d1c3798d650c9a353c5b48f491d223d1286cc63f23c2341486c4d859b0a3e743794ca9a13632a465e4f4186aa1b2c3784d77828e039c6dd83470de5456e1aa86f10d961b6470186dd01ce051c8ad86e91aee18f47dd90470dae3f547a08d3d05aa0b4416c915f0dd61dcc8f090111e6a3cec61d8c6305e63d2471f90970dbe2fe48378fa322993d066bb86dd01ce0d5484d816d0de21b647dd8d8122561d2c80586d90dba039c8ad86e9028e04dc0978b6f1e820adc6bf8f4921e600943798dbb1ebe336c65280509e831b740a380e71e8233e47a54d778dba051c07391d506aa0d3c36c8d771bf63a446e5808d20aa47626fdc8f106aa1bc41a786cb10a21b646bb86dd01ce051c6fd8f49010a20e4676911719f600947a5912316d201ac36b8fd5225a47548958fef196a3fa48ad8a310dd22c4c4b58c8506b627945688b411662380c1a3874b20161bcc65b82fb124204dc0978f091d6e2e448c88b6f0dbe26144bd912f1a76362414b91d71daa40948d98ee11a5a3cec80e8b8d1fc625cc0ae86e1135a3bac7de91052046363473891b117b6373c76691ab1b2a474c0dd8b73236e46946fa9061145246fc8754dfb86aa1bc41a786cb0db23fa436e80e722b61ba40a38e37068e402c3798e21216a15cc6fd4b8d86aa1bc41a786cb1e123f8c36f8d310dc13d0677c82b70562051c073834720161bcc09b8e211c263d045c6812318d135de1aa86f10d963fa436c86dd01ce456c374814723aa448c0b3816f1df2388c7908f99178e35dc85884f10dbe38941a3900b0de63e947a04d77a246475436e80e71c4636e40a386d922b61ba40b78f211f32041c71b8d77068e1bca6bbc3550de20d3c3658c2301ce1b647848d7721693e661aa8f4b02e61b7c78483470de5388e1aa86dd01ce1bc41a786cb0db2456c3748dcb1932388c36f8e25068e) (ReplayFast.packedGroup 6 0x4452680c35b0dc63a4436e8fd30dc23234680819b01ce42c436f8e1d196a353c7f486d91c061bac6388fbd22b6051c7108e3b226e3a2c5b5905322c63d2408a8b8b225e023464f4fbd86b627947e989ad1a0224843708fbd21421b8c7488c8d12d625ec85889851b12363476688f10dba1b7c69d918f0db2415c4288ced236e41848eb91b312e63bac73891ab22ea295c52f8edb0dd631c47248a2919ea357c7708ecf0336039c85e8e1d00e23fbc5988d4f1fd22d047c68e411c1206e40de81bb1a6e32dc75b910d15a2377c7b18e3b1dc6061c8d2885f1e7944361ad86e31d221b747e986e1191a066c07390b10dbe387436c910d1d81390636c835b0dc63a4436e8fd30dc232340cd80e721621b7c70e8071196a37f436b814d1afa3fa47208b8b0526432477d8d2d19ce40145ce8bb1052a04145d04e419a023f4c36c835b0dc61b840cd8e9121621b7464686df01ce38743758c711a9e3fa46e58e411a5a409410d81471c76414c8b181151f993906748835b0dc63f4c36c86e1033642c436e8c8d0dbe05340738e1d00e21bac6be8d4f1fd239047e18f5b022a047c5dd90c31d0a34cc18a8c7f1a4a2f1c5e6835b0dc6353c36c8e910dba3f4c3708c8d1a02066c07390b10dbe38740a68e41022a31c408e912f1b9639248e68cb51bfa1b5c3788fe91c06086c0a38fd51f6239748b18f43052e15dc8128fc91e752eee37586dd01ce096c0538bbb1b8a051c5e68da09c930d6c4f28fd3135a340449086e11f7a42843718e91191a25ac4bd90b1130a36246c68ecd11e21b7436f8d3b231e1b6482b885119da46dc83091d7236625cc7758e71235645d452b8a2919ea357c7708ecf0336039c85e8e1d00e23fbc65a8dfd029a2cc47018b410de639240de902d1d6e2e74191900516fe3d6c77d91d317762b448d28a47237e29448c38d11223a297c7344e919d220d1c3794e918db23a448788faf0dba34a436b8e031bae1bac88e8fe91fa61b8468081471c42066c88980e723c235a48b58c231bc21bc41ad86e3239a19243548ff720c63414702915b231630126ebc6dd1bae1b646808c7106b61b8c6a78fe91fa61b840cd900f20a6039c09b81151d2243c47d78f971bc234cc8408e09030a38147c7912f1bce3a3c80d9189052e18e46664de7868e1bca7c7cd011fa61b84807819b1fd2380c0738137023e046436c8f970de20d6c3718e091f1e379c7ac81851bae04548398cad1d2243c47d78d2920a637846a78f21196205bc5c18e9b231230147c086f321ae06f466686df0ca23dc27c0ce031f02379463550819bae34047e986e1201e066c7f48e0301ce04dc08f81150db231c48298f97223a3ebc7488de11a6643c41ad86e31a9e420474786df210e053480d8dd3199e462403e8de9204e0a5c8b9912f21860c140b84dd79f5e3a446eb8fd30dc2066c378835b0dc61b646b7910d1a4542061a386f2a01f0be47cbcf97028e1b727cbcf97068e1bca7cbcfd30dc21b647488de11a661bc432686df029a406c7cb8c710db9406e36f80790376374a7cbce911bc21b641ad86e31fd23f4c3708d011c063e5c70286a922d6406c812900e9f2f1bc47488de10c9247346808fd30dc2066c7cb86d71bae1b641ad86e31fd2380c84086a90cfa3d6436e8f7922b6039c71086e91d2a339c8c591551a85420636c835b1a023f4c3708fe90dc6380c8b5901b204a403e0cd8f9720a6086c36e8f7901ce38843748dbb05f6403c8404faf9d2237846998c231bae3f4c3708d0116621bc41ad86e31a9e279442886d912423ef48508cf5135a380c5a091231f5e0344062916122a63d6414a8ad122521bac52f8b790dd215dc7e38f65222e41b460d901b188a350c81790511c96391c47d8ca1122e4604488897d23663ae44bc8ee11dae36347668ecf1ac62c4c1a386f3196e193435686af1c263adc36f8ccf16162b1436e88f1193634ec07c904919ed358e1ad8e912246380c36c91611bc23d6460d86391ac5306e35483470de541b60cd8f96a2533f4c370819b1fd2380c8f0916b22523c6c8368c1b1e312de636c8e0306b61b8c7d78f789d231b740a38e031a023f4c3708fe90de2039c7488b7911e238dc0cd835b0dc6353c36c8d9720e604dc72e8f4b1caa34fc7a48cad022a047c37491712122301464c85dd21b231ac375916d0436409462290a505f643cc8178bd70de643dc7848dbb1f0a1b7c0b28cd9173a2dc48184b7996f23a447e986e103361bc41ad86e31a9e3fa47018da71f5e3cac0a0915b223a179437586e922d2085c12d9173052d2de67488e031a02039c71b8fd30dc2066c378835b0dc6353c7f486d91cba41cc09b8f4922b6045408e8b791a323e647128cb5011644bc5b58c9e9c4b066c8ad8e2522021b7a7cccfd30dc21b6469f86e906b61b8c0cd8295221a3c847cc8df69d2334040738e371fa61b840cd835b0dc63fa436c8e911e16376411e8243049235646278d971caa04dc4788f490dd2047c044808d22e220e47c282931c453e167e986e11a02380c073819b1fd204dc08a835b0dc6353c8398b79023a3e146568b1316621bc44f288511f7a26b44908b41212243245688c0521b231ac3758a5f22da086c62290a521e61bcc65b8f091f36192c75b86df130a319c64d8d3b18f241448bc5063a0c60d546114ecf9d9e2dcc8a08a2a9fa7)) (q (ReplayFast.packedGroup 6 0x34ec36c905710a2475c8d989731dd637448d5918f19da46dc6408f171c062b446e58c55051a2b0c644806b232932264d5918f232225ec6c48d8d1d9a41848ba8a570dc21b5c64491bd215a3fda655c6f11fa6426c36e8cab182632d407391490dc23b64823816903463be41a386f31be62e1c8984ed9869e3b628a4c6dd01ce32d47e9909b22920d3c76c4c138db23f4c84d86dd028e380c60980e722ee44048ea8b8b220d44068bb8cab0db2304c36e81471ef21ba407386f11fa6426c701834722021bcc6b286e1033636ec8ad904f226535968bb86f1068e1bcc326835b1c0635942718cab220235b47e98c13069e18ec36e80e70db2402c340908f1b6e18cc605915b2222066c2358f691ede39e47a38bfb18c2315c7aa8c311a5539e637984e3069e18f431d909b1c0639e48338cf10d2e315c0358f3b19a63c3a7b7c6dd201632ac37891771c0644046b6835b068e1bcc6b2864d18260d3c6db8633181644442378f6f22b6066c4d58b13211e304482c8b31168232dc75b84e313ca37548918ad11fa618f431d86d9028e3de451886e901ce2144490905d213623c464090571a76332c8a58cef21a616e48a68c291c6e17747a5905f01fe32742518c9b09023e6a8bbc6f11fa6304c1a7863d0c7632ac36c86dd028e3de451886e91682039c428900b12422cc482e909b1c0623c436f89851902415c69d917723ae463c37089ab23664644676897312f63bac6c48dd11b1a32446498e5f15a20d1c1ad86f3196e279426f86811d6e46ac8b2914b1f522c4c6448ac319de398c89590669f53380c36e834f06b632ac36c8fd3213645dc37083470de6137c8b286811f521bc431e81471ef21ba40738e2b0c6618e417b90fb1c2e34ac7a49067204a02340388c8e991341848ba8a57145a32144d58d5f231e46444bd8d891b1a322476786e120b22f6c8e991bd217642b48e08c6719e2326c5f4907920f6300479851bd990a357c8c7919112f636246c68c891d9e416451191bd146e326c5298b0b16123e6c6888f730c4a4104774905f1d95397e6558e0323aa2e2c72f81a31be60d1c3794c138de218fc7e9c355069e1bc43658fd29f070d6c371900b0db932061a78c8106aa1bc2640cc8119563e0a76cc63f0d963b62640cc811826305460c905b1ec2068c0cd87331e821b8c370909b1c721a1c36c8ca71f7e3d547f08e0909be05a4379912d00e240b2653d05b03461b8c7a08cab0356066c3708ca7188e316c7b0908d1a92113c71c8c030dd631147fc8d3d06aa1bc434387330dba051c09a84351a3a3ed41a38cab0de6137c3248f931c4e30fc3a582b705f5423682d81a30dc642347a0819b0dc21a1c71c8c4521361ccc7b091af214e137c1a386f2a11b416c7a08cab0356066c3708ca7188e34f436c86871c72311484d87331ec2300c375908d1b863c6c36e8cb50dae32b4227816900423f848e381471a3a43f282dd05b06b61b8a82dd05b19563204701834f06aa3b6437886d9188a426c6c08d311bb632d474286e11cf6330c6a4807d212a329c26f84dd088232b48918d3d0de604bc18891270dba04146d2505b81ce1b7284acc13182a38e484a8dc320b53d060d581a31db23d043714c0398061b5c7bd834f18ee0d6c3718b4122163b6484d8c151832354c6fe867f06aa1bc431f86dd1c0645dc0738e109bfb0d1c3794c0386b61b8c63b834f1682442c36c8ed92136300c6fe835501e201ac3708169166238e43438ef91c8a44c48c3510b8d9a442a601c34f06b61b8c63b8c031c8a33a433f8e310de1300e5a0910b1db218fc1aa86f0a2171afc365910a9f0718fc76c4c77869e32ac76c8c770c7e0d543784c7798ee0d6c3718cab1db2380c60a8c191aa60d543788f83180614cc29b8535178a437c36e4bc586aa1bc484d91d5068e1bcc5e2819b0e6638463708e3909be429a5e2cc8122462f1484d86d91c223eec6b38e39170e1b847058e2c9acf320436c8d671826306479b8f3b1f0e32d48638c9e9f0719fc1a386f298ef0d3c1ad8e0318ee29747c18c151832354c5fa8f65222e304c6c28c810dc6279477b8f8b12d63d041aa8c851db21bc436c88512136405482b8bdb19e6343c65089172322399c4bd89771dae3b547709151224647545688ca90dc226ac34391851b1a1b7447890b71d9a039c7008d8723a63b3c8d486d7130a3dec26e90a69953380c0a68dfd19521b5c65a8f7b1e75454637183550de23d0476c90df0db9391670186cd1c893e2e7c5863f22a13e2e6558ed89def38e437086e31e820d5476c86f1213618fc8bb86dc9a1f23e447d88ef1a76474a63bcc151832354c640892118ee343c77b8f8b0db230ec78d8f3b2246367436b8e010db930ee61d834f1dee366487186f10d7e3a427c5c9211a1e3e2c37086e31c9e1b6406986e3035e400a7c5c6e31c9e3e2c0d786e31c9e3bdc60a8c191aa631dc71c8f3b1f1606cc379868b1c0e3ce42458f5308823ddc87c4f8b982a30646098f8b22461b8c84f8f1e9c9f06640d386e10c2232ac6534d0f9a1e248463b8c151832354c701834f1e823b64871909b0d0e30ec3708f3b029a066c7274e91868a1bca82ed05d12d53b661aa8fd29b0f361c76c898312e6415c8eb91b29fa70d6c37186d91fa61b84701819b1d22323485886dd0dbe039c6fe8e1d0dae32d4680911d22b6) (q (ReplayFast.packedGroup 3 0x33b44bd8973236e36247758d8d1ba23b348d58ecf20c245d452b90df224613c48ea914b15a21b5c62a86eb14ba44648f091251ef63b6c5898c17215a36145118d8b237a28dc3408cbb1d6e294c8538cb7238a3aec6c18e6119d6325c56a90c521463ba45698edf1cda3ad48dd8e73149a36cc67e8a49208234bc2988f751cb1315610d8c54a1bf32ac646834f0de23f4c36e90df0dd6086c31e863b0db2051c7bc8a310dd22d0484d8d7d0dc2198478b835b1662417470183470de632dc6db84df0d023adc7ab86331626372c7f290071df5372e646834f1afa1b8434084df06b62794858898511e23e0c49086dd0dbe) (ReplayFast.packedGroup 2 0xfd306b61b8a7e9c3551fa64174642909b0dba051c70188f10de22cc46558c8d06b63c5c85889e50db2214436f89851afa0d3c0738f79190234ec82b86e113562d043748a31231e475c82c8f831abe18ec31e8bdb12423b848e991912366))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000001000100000200020002000000000120200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000001000100000200020002000000000120200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000001000100000200020002000000000120200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 56, 97, 113, 129, 152, 168, 253] 0x2000000000000000000001000100000200020002000000000120200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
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
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
