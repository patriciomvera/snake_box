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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023f4788c1)) (.fork (leaf 0x15623c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xeadce252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xbc571238)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11562326a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1b634c2d853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfedf625e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd4da2342)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12c651278)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x111195) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xf55e33c4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x120890)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12163b272)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb0d5a2b2)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ae0e41a)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x1fa3045e83d)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x13766727e)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 38 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xf3)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf0dda256)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xc1d7c23c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11be3026e)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1722dc548a7)) (leaf 0x1121a1)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105603404)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d88d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12e8ac)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x122894)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13b8c6)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10fe18268)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1288a0)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x14267d284)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 5 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x5b036)) (.fork (leaf 0x1422444788d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeddd4254)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbed7623a)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11862926c)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15229444885)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1025fd260)) (leaf 0x1181d9))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd7da8248)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x13d84a)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a624c29813)) (.fork (leaf 0x1762744d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf7de825a)) (leaf 0x3a03c0700d119c33048050))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x121892)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x124e42274)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb3d60234)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613266)) (leaf 0x3bc3806f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12789e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x13be70280)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 2 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 33 3 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2744a885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf35df258)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc4d82302)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11ee36270)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b46e8cd)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x108e0a412)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x133e604be)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1422744681d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfc5f125c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd2d9e244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x129e4c276)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb9d6c2d6)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11361f26a)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe7dc8250)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1448d8)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(prev h 37 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023c4708c1)) (.fork (leaf 0x15a27446885) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18220420831) (leaf 0xec5d1254)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbdd742e6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11662526c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ce38c33863)) (.fork (leaf 0x14227c4b88f) (leaf 0x158900))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x130830)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd65a5246)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x12d653278)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12d8aa)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xcad8e240)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12363f272)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10c611266)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe05b9370)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021c430841) (leaf 0x1408d0)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf1ddc256)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc3d8023c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11de34270)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x17e2ec5b8b3)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x107607262)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x13e8cc)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xe21b41882d)) (.fork (leaf 0x1422744a88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfb5ef25c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd1d9c244)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb8569236)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x111e1c268)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe65c5250)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xc3)) (.fork (leaf 0x1a626c4a893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12b8a6)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x119e2c26e)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d232454889)) (.fork (leaf 0x1822844e821) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x131832)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x12fe584ae)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762744d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xce595242)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x126645274)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb55632c4)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10e615266)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x14621441803) (leaf 0x13f6774ec)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x9a11406805)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf45e13c0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc758730c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11fe38270)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc7e8fb)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x109e0c416)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde5b524c)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x134e624c2)) (leaf 0x1fa3ec768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ba2744681d) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12f82e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd3da0246)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13c848)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbad6e238)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x11462126a)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe8dca252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x14585a)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 19 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 10 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 3 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023e4788c1)) (.fork (leaf 0x13a23445885) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x12a824)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13683c)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1021fc3085f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea15429845) (leaf 0xffdf825e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd5da4246)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x12ce52278)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xda1341680d)) (.fork (leaf 0x117195) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc9d8c240)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12263d272)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb1d5c2b6)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1338b6)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xdfdb836e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x13866927e)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 35 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(inc h 38 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x7f07e)) (.fork (leaf 0x1a62cc4d893) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x107145) (leaf 0xf15db256)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x138840)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23a45c8a9)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x106605262)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdbdb024a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x13165b4b4)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422744d81d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xfadee25c)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128649276)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb7567236)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x110e1a268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe5dc4250)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x143856)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 2 1 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x60040)) (.fork (leaf 0x340580a012223044010) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xeedd63aa)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xbfd7823a)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13783e)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13a25446885)) (.fork (leaf 0x1822844e891) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1035ff260)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xd8daa248)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f65727a)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x16e25c1b817)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf85e925a)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xcd593242)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x125643274)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb45612c0)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10de14266)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe25bd24e)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x13e6754e8)) (leaf 0x1fe3ec7b87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 4 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x3205404805)) (.fork (leaf 0x13a25442815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xf3de03be)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc6585308)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11f637270)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023f47c8f5)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b414)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12681c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x1346614c0)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19231c24847)) (.fork (leaf 0x17a2744a81d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfcdf225c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x123816)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12a64d276)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11c808)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x113e2026a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x129822)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x14968b288)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x4c018)) (.fork (leaf 0x13a2344280d) (leaf 0x14785e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xecdd23a2)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11d88a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11762726c)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1021e438869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1015fb260)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12de54278)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf75e725a)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xcbd90240)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13a8c4)) (leaf 0x10e1ed)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11a804)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10ce12266)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe0dba372)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x13ae6e280)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 23 2 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 7 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf25dd3b8)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xc458123c)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x11e635270)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a2334648c5)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x108609264)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdcdb224a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x13365f4bc)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0xe214424811) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd259d244)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12964b276)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb8d6a2d2)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1358ba)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe75c7250)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 5 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x6604c)) (.fork (leaf 0x1a626c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11e80c)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11ae2e26e)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1822f45089d)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x104e02262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x1306594b0)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf95eb25a)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x126e4648a)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb65652c8)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x134838)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe45c124e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x1428d4)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 1 6 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb21240c809)) (.fork (leaf 0x10e195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf4de23c2)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc8589310)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x139842)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x119882)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10a60d418)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb636a)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x13f8ce)) (leaf 0x1fa3d4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfddf425e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd45a1340)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12be50278)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xbbd70238)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x114e2226a)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe9dcc252)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14c69128a)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 10 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 3 3 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023f4708c1)) (.fork (leaf 0x15626c4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xeb5cf252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd219431845) (leaf 0x115623444)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1021e430859)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xff5f725e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd55a3344)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12c6514a0)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xba1340e80d)) (.fork (leaf 0x114195) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf5de4258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc958b240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121e3c272)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb155b2b4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133836)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x137e6827e)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(inc h 38 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x7c078)) (.fork (leaf 0x1a626c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf0dda3b2)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc257d23c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11c63126e)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822e4588a9)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xc216424819) (leaf 0x105e04262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdb5af35c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x13165b27a)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15229c14827)) (.fork (leaf 0x1ba2844e89b) (leaf 0x151872))) (.fork (.fork (leaf 0xa213424811) (leaf 0xfa5ed25c)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd0599244)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x127e48276)) (leaf 0x1e23bc58871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11b886)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x110619268)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xe55c3250)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x142e7e284)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 34 2 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x5d03a)) (.fork (leaf 0x1a22844888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xee5d5254)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbf57723a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x118e2a26c)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19231444885)) (.fork (leaf 0x1c23045089f) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x102dfe260)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xd85a9248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4981b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf7de83ce)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xccd92242)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x124e42482)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10d613424)) (leaf 0x1141df))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x11621441803) (leaf 0x13be704de)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 20 4 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x10a20c02803)) (.fork (leaf 0x1aa2744a885) (leaf 0x14b866))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xf3de0258)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xc5d84306)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11ee3646a)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x2023e4708d9)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x13466127c)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xa213424845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x154878))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfc5f13e0)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd2d9e33a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x108175) (leaf 0x129e4c496)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xba56d2d8)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11361f43c)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe7dc838e)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x148e8a288)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x42004)) (.fork (leaf 0x19a27446885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18220420821) (leaf 0xecdd2254)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11d80a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1d638c35863)) (.fork (leaf 0x1be2844f88f) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1308b0)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd65a5348)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x12d6534a4)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e25c43817) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf6de625a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xcb58f240)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13a844)) (leaf 0x3d83c0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10c611420)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x13a66d280)) (leaf 0x4007e8fa1e83b06e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 17 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a25449885) (leaf 0x14a864))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf1ddc3b6)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc3d802fe)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x11de34466)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1822fc5e8bb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1328b4)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x13365f27c)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1021c420831)) (.fork (leaf 0x1ba2844e895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe218428849) (leaf 0xfb5ef3dc)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128e4a492)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb85692d0)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13583a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe6dc6250)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x64048)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xefdd8256)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc157b2f4)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11a62d26e)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c230450821) (leaf 0x63e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1318b2)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13065927a)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d81b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf8dea3d2)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xced96242)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e22043886d) (leaf 0x126e46274)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb5d642c6)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10e615428)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x142854)) (leaf 0x1fe3ec5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 18 2 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x11e21c07807)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x14c868))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf4de2258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc7d8830e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x119802)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10a60d264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdedb624c)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x13f84e)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1021c430851)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12f8ae)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd45a1246)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xbb56f238)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe95cb252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x15222442809) (leaf 0x1458da)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 3 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023e4708c1)) (.fork (leaf 0x19a23445885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12a8a4)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbd5732e4)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1368bc)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ca38c32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1005f925e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd5da4346)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x12ce524a2)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12223c0880f)) (.fork (leaf 0x16e25c49817) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12d82a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xca58d240)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x122e3e272)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb255d2b8)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10be10266)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe05b924c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x140850)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 35 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a62cc49883) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf15db3b4)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x11d633270)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3b45e8ad)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x106e06262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdbdb035e)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x13e84c)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x152874))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfadee3da)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x128649490)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb7d68236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11161b268)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe5dc4386)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 34 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x43)) (.fork (leaf 0x1a625c4a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12b826)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc057923a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1378be)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a31446885)) (.fork (leaf 0x1c23045089d) (leaf 0x2bd))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x103e00260)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12fe5827a)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc216410819)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf85e93d0)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xcdd94242)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x125e44274)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb4d622c2)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10de14426)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x12621441803) (leaf 0x13ee764ea)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 4 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11221404805)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf45e1258)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc6d8630a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11f63746c)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x2023fc7c8f7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x109e0c264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12689c)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x134e6227c)) (leaf 0x1fa3ec768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe21a428849)) (.fork (leaf 0x1ba2744a81d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x123896)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12a64d498)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11c888)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x113e2043e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1298a2)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x15222443885) (leaf 0x149e8c288)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 28 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1478de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbe57523a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x117e2826c)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1021fc3886f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x101dfc260)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd75a7248)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x12de544a6)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3205c0a813)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf75e73cc)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x121812)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x124641274)) (leaf 0x1131ed)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11a884)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10ce12422)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12781e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x13b66f280)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 4 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 20 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 33 2 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a25449885) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12c828)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xc4581300)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11e635468)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1f23a46c8c9)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x108e0a264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x133e6027c)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xfbdf03de)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12964b494)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb956b2d4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x112e1e26a)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe75c738c)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x144858)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 31 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(inc h 37 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 28 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x73)) (.fork (leaf 0x1a625c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf05d93b0)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11e88c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3745e89d)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xb215424819) (leaf 0x105603262)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdadae24a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x130e5a27a)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c628c31823)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf95eb3d4)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x122814)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x13b846)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb6d662ca)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10f617268)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x128820)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x141e7c284)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 1 7 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11e22c0780b)) (.fork (leaf 0x10f195) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120810)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x120e3a272)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb0559232)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ae0e264)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x136e6627e)) (leaf 0x1fa3d46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe5f525e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd4da2246)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12be5049e)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xbbd702de)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x114e22442)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xea5cd252)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x14ce9228a)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 35 3 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 3 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388c5014e2593ea37d44fb4e239c46388470e89f113be26347128997130a261c4ba896912be02ac4064e25995a388c70a8e19196e387470989f1131a27cc4ed8e29138e26b47128925126e389c4a3895712d538a64f089df136a21744db4e279c2a386465b8e1313c2277c4d689af133626744ca89831c4a249449b894712ae259c4af896101aa117c4074e25933a266c4f089df123a247c06b8461101d388e6568e2313b932b64e78ded13a1388e7118e1d1c42272c4e689b5136e32b44b489871c3626b470fc99b10b6267270dc98d132d32b64db89b512be214c4b04e219c3a38844b74e1d9c3a384c4ac4e1d9c3a32dc4a44e1d9c32387449c4e239c2a388a70cce151c32249a70ace151c2e244a70ace151a76384447e88ff11ea23dc47388d3119a20dc4674e239c46386470e8e211c2632dc4d9898d132e26c44ce899b124e24e44a4895912de261c4b4896b12be25844ab8947126e249448e891f01b2119c4074e219c42384c4ad4e219c4232dc4a54e219c3a388449d4e1d9c3238744954e199c32385c48a4e199c2a38644814e159a7638544744d3b91c2379c4714e239c4626344cc4e239c4638747108e13196e385c70a8989131625d44bb8d3b122a24ac49d894b12b625b44b7895f12b2252449c8927122632b447488fd11ea02b44064cad91c232b44714d3b9c323854480890311ee23a469d88e29c47388c7098cb71c42387470b8e191c2a38444b8897312be256c4a5893b125224ac48e89151202240c47a88eb002223344694e1d9c2e387448b4e17921637a44864e239c26388c4ae4e13929e37cc4a84e23996e388c4a64cb7927e37ac4a04e239c42388c49e4e219c423874496892f123a245c4858cb71219388e7118e211261388e7118e131235388e7118e171211388e7118e1b11e5388e7118e1f11bd388e64c8c97119538867098e1d1231384e70b8e13120d385e70d8e1711e1386e70f8e1b11b9387e64b8c95119138767098e191209384e70b8e1311dd385e70d8e1711b5386e64a8c93118d38667098e1511d9384e70b8e1311b1385e6498c91118938567098e1111ad384e6488c8f118538466478c8d1181383e632881f18c5380e7018b489c1b380c5a34e0b9c062d12704ce031685381e7018b409c0b2cfc701c81716793806004888b001537fe0048889001537f60048887001537ee0028881000d37e6002887f000d37de002887d000d37d6004885f001537ce0028851000d37c6000884d000537be000884b000537b60008849000537ae0008847000537a6000883f0005379e000883b0005379641088191061378e40f8817105d378640c88211059377e40b881f10553776399800a9bb71cc40054dd98e5e002a6ebc72d00153756395800a9ba71ca40054dd18e4e002a6e7c72500153736391800a9b971c0c0054dc98e02002a6e3c6ff0015371637e800a9b871bec0054dc18df2002a6dfc6f5001536f6379800a9b771bc40054db98dde002a6dbc00b0dda00226dac00b0dd600226d9c00b0dd200226d8c00b0dce00226d7c00b0dca00226d6c69d000d36ae34d80069b531a640034da78d2e001a6d2c695000d368e34980069b4319f40034d9f8cf6001a6cec679000d366e33b80069b3319d40034d978ce6001a6cac671000d364e33780069b2319ac0034d8f8cd2001a6c6c667000d362e33280069b13198c0034d878cc2001a6c2c0070cbe00126c1c0070cba00126c0c0070cb600126bfc0070cb200126bec0070cae00126bdc647000535e629180029aef14840014d758a3e000a6b9c51d000535c628d80029adf12c40054d6d895e002a6b5c4ad001535a6255800a9acf12a40054d65894e002a6b1c4a50015358624680029abf122c0014d5d8912000a6adc4870005356621380069aaf10940034d558846001a6a9c421000d354620f80069a9f10740034d4d8836001a6a5c419000d352620b80069a8f104c0014d458822000a6a1c4030005350620080029a7f0ffc0014d3d87e6000a69dc3f1000534e619980089a6f0cc40044d35865e0022699c31b001134c618c80089a5f0c5c0044d2d862a0022695c313001134a618880089a4f0c3c0044d25861a0022691c3090011348618380089a3f0c140044d1d8606002268dc0090602002a68cc00905fe002a68bc00905fa002a68ac2bd0009344e15d80049a230ae40024d0f856e0012686c2b50009342e15980049a130ac40024d07855e0012682c2ad0009340e14880049a030a3c0024cff851a001267ec28b000933ee143800499f30a140024cf78506001267ac281000933ce13f800499e309f40024cef800a09ec0034ced800a09e40034ceb800a09dc0034ce9800a09d40034ce7800a09cc0034ce5800a09c40034ce384ae0002670c2550001337e129800099bb09440004cdb82da000266cc16b0001335e081800899ab04040044cd381da0002668c0eb0001333e03b8004999b01d40024ccb80e60012664c0710009331e000806d00053316000806b0005330e0008069000533060008067000532fe0008065000532f60008063000532ee0008061000532e60258000996f01240004cb5808e0002659c045000132c60218000995f00a40004cad804e0002655c025000132a60118000994f00840004ca5803e0002651c01d0001328600d8000993f00640004c9d802e) (q (ReplayFast.packedGroup 6 0x3f6e194832d10461c7c40d4fd9903a1904456863e9faf0b041648dde9fab0a8c7e9c03f1e893f461f2880a9f9f1ddc7e54fcd9c2e38aa7dbc80f00aa3eda7e5c7e910493f260bd8e4a9f8f04240d34fc5969618245a64fc396be2d841148231104d3f06172829305f53efe0bd81a89f5f3ebc7d54fbd901e3d3407080931f313eee3bb87ec9f73058443481689f6f02447a64fb58fd620927d9c7751dd53ec60bb852f10293ebe40e88970c893eb6286814110253eae320881c9f531f944124fa7901e01fc06280e29f1b17d444e85ee9f233e447c64fa5811220327d1c4bd1f430fe427b4f9f903a093441c824e9f3b172c2e7881302f620427b8c2d905c2377a7c3cf871df63dc405180b49f3701f40d24f99818603246ef4f97823a045c6f14f71901a3d747a2884f1ee13e5607b880c9f2705ec0d34f9183fa17344094f8f83ea07fc40a8f8d8ba220427c5c05d01b93e263b98de49f0f203404b807b01793e163cf87ef1d653ce630786131e713e0e0688f051bbd392e0ec81090351396640d880b0c0633e472c8e4b044a0d4c1b94cb5903a092c65a824e9f03046408d88269eff172c2f94f7d902607740e84f7b90160fbc44983e69ed33da43c188109ef3092c40e4f77901a0a944114f758252378a7b9c483101d3dc60458dde9edf1e841cb88249edb208c38c8eb90f293dae3ca88229ed33ae41bc88229ecf039c4074f659b5a37827b1c497101d3d86411868b1e9d3d7e3c688229ebb203405a883501713d6e0dd88109eb307444094f57903a08741254f55904a1fe43bb85cf0fd13d4e109824a9ea3203c240889508fd3d3e41187170f193d3606e880e9e970cf40af4f498a7215727a3cdb51b5e0d4479d88249e8b02cc4064e4d904616047264f43904a1e7c2e587f30fd13d0611b881a9e7f1d543a98de49e7b06e44084f3b8eb21d6c6f24f39889e11544144ec7899e3b1a79bc80b081617ec1f24f3590461dac3fe878c9e671a2c155881a9e6306dc4084e4790461fdc7234f2f903617ec1fc871d0c921872796c5c30ed63b8e35a8ee29e473c8c5f44f219e4230da795cf2317d53ca67918bec9e4f3c8461c4f2588ae11fa791cbe51bf22f9a790cc331bfe30d276ec5071db93bc67788bfc9e3f3bc45ff4f1d9de2300278dcc0d05da303a78ccc5306a2315278bc8230ffe1e3478ac76b0eda067a789cdfd06153c461a483411bc53c3e2e585f49e1b16744094f0b885a10dc6f04f09837e2042783c23d10353c1622c80d310253c0e40a8497100e17b2780c81b047621dc11e4eff8476206a77ec29f052e377a77dc29d052a377a77cc8150ff23bde2e785f49c93208c3ff8e489deb136409188109de71a843558de09de32fe46fd8bfa9ddf12d42804e9f8a163a7a776c5c10b72169c0d2817b10253bae3c988229dd3202c044810f00253b9e1c787210f193b963568ee38e8e1f02770c6a50d6237826bbc8250fd21f9c6bb8d7b10513b7e3f388249dbb14146f24edb81ba01544054ed98f2222dc3c64da7904a1f8c6d387e89daf34b46f14ed5881618f2769c6850d023782768c03707f6202a761c67f104a1fbc3418ec29d9f1d2419f881c9d9b36746a48de09d9736746f04ec98d763782763c4d71bc93b16223856c9d87378435d879d0fcd3b063858ebf8e26379275ec1ed03fa395275dc3ed10153ae63bf877910220dfc4124eb78106067a75ac4cb096e3792759c76b0f913ac640680331d5f02240594ead822a057a755c497101a203c02b808101b93aa60b38ea7827204fc6f14ea5904a1e6c3f987e91b9a1f22751c6890d0e02cc01f881a9d43017440e4e9f8a1a04ec6f28dff1bc53a7640884cf0a6615ba72bc8151cae17b274dc5ed10293a6611f881a9d2f322c64d4e1b9c362f1274ace1b17853a4e70d8bc09d23386c5df4def9bde2a1a747cdef15093a366f78a829d1737bc5404e899bde29fa743cdef14f9388e7118a149c4b38945004e859c4a27fa741ce2513f93a0671289fa9cff38944fc4cad995a276a73eccad13b139ee65689d69cf332b44ea4e77995a274a710ce21139139d671089c69c3b38744d54e739c3a26a270cce19130139c670c897e9c6338c44b24e6f9c62258a709ce1312a939b67098952996f32dc4a24e6b996e250a70ace15126938ae71589229cd338ac4904e179c2e2442733ce17121d34ee69d88e69ccb34ec4724e119c222352731ce1111a5398664688be9cbf20843c24e5d9042153a72dc8210a99396640b82229caf03e44064e558bea2052729c015101539460de88109c9f208c2bf8e4d8ed61e52725c81f10461db41b84e498ed61e32723c7770f1d391640680a301060a6405c4e439032202c40e82210c15390626884db1bc938fe40d821304be08da71ec76b0eda069271dc5b10f3e1f1271cc09d005e02fa71bc811103634ac696834b069a08e40dc8c9f104d38d61a3834f1bc538ce04181a49c372eec6f88bbc9bdf29e46f78a7a9c4338744d78e211c3538b605280a71022377c2268df71bc1387670c8e1d1c59388670e8e21130d38667188e1912cd387670c8e1d12d538c64af89611c5f38bc4078435101a02344054e2f810e2032716c983131a265270cce191c26255a70cce19196e251a70cce151c3224da70ace2b1c2a2492715c91d123e389e02f880f081a016c4054e239c4a) (ReplayFast.packedGroup 6 0x268a70cce191c5139c67388e289cd7263c73589789f9b39ac4be4d3b9a763f3274bcc891d2d399645d8e649c1f22f47324ff39fe6383c7fb506fa0de41aa809d013201d41be837906ca027404c808506fa0de3c9a809d0131e4141be614906ea027309c8095075a0ea41c283bd07720e5405e80b9014a0eb41d478e5077a0ee3c7a80bd0171de141d683a8bf6a0ef41dc5fa5017a02e2fca83ad0751e5141de83b8f2aa02f405c791507597b241d283bcbd720ed405e5ea90169c0b2c9c702507da0fa419a83fd07f20f14206840907aa127424c847501ba0364062846d08d15de424284acac7212937be6f790689d1f3a3c8444e8d9d1a422a745ce8b21353a26744909ca03b40745318e869cff278c73f4e77937239da70ace151c6139ae7358e6e9c2b38547094e6b9cd639b270ace15196d39ae73589331cd223e47334e659cca39844684f6f9ede4032882c1df0b66204a71bcd291c6d40e602e90389fc716e47f1505d835a4172777c03f1ddd3f9e0c98fe6a0c31cfc8304d419c5e10ea755c49b1d5535d66ba8d409cb3347c72c4f8d9f1a2052881c1d5102544060e78812a1ff072c40950fd8be6205287dc5f1102943e62f788149bdb37b424750f78b2e204a87ac599102543ce2cd8812a1e308e440d50ef8fc62092876c481101d43ae2b58810a1d31e3c41150e78f2e208a872c59f1025438e2b78810a1c311f440750df8c86207286ecdfb0d3d436e6f984289c5b02647164de79bce0fd286cc1cd102537f66fe86f6a1af0f9c40550d58172203272fceb91cbd37ae6f5806ea1a7083440a4ed99db2208a868c47f101d433e23d880ea19b0fbc40550cb87d6202a864c0e1101d431e05a880ca18b02ec40650c3816e2032860c0bd101942fe071880ea17b039440750bb849a207285ccdf7051142de127881ca16b037c40750b38026202a858cdeb082942be310881a9b8f37646e350ad892e120274fc1431d3d42ae0c08545102135964098d651ace167a854c8150b6e125c2f950a7901a026403e80b8a14b203404480350165428e38a870d1bc9428604b80a31bbd40d66fb866c9a0b34146858f9e9b8f371c81a4f698aea3b1c27f4eb99d723da284fcdff063934ee69d88faa03b4074546509da03a2a3a84dd01d1521426656e8ae0a12f2b74571509595ba2b7a80dd01b1615424e80d8b0ca123406c5845019a0322c6a847d0191639423680c8b18a02f405c5ef5015a02a301a809d013185d40468088c3ea01f403c623508ba03a2a4a844d01d1529421e56e8ae4a10b2b74573508395ba2ba2840d01b161d41fe80d8b10a0fb406c589507ba0322c7a83cd019164141de80b8be0a0eb405c5f15073a02a3022838d015181541be8098c30a0db4044620506ba01e3122834d01d152d419e80c8b22a017402c63e4e259c4a284a7fbcff718d53fce7f98c709c47388c5164eb986ee3ae44115065827a01347dc4eef806a0104777880aa0c7389c02e8055103a202c2fd86ad0c7941863a0873d1d42057a82fc3d1079620a282ec813014606cc82dcf9903a13f8e40781e90b7a169c7f18813021e01540d081c701cd41664068e2f08623d14019880a9d5b130425d880b00aa3ab282bc4c1101541564128d931b2e1f9a829c0811e89358e27c8d6309ed4146153880ca09f1c64826c52d09ed412e3bb8f6aa073389c8218f730d4e40e2824c6cd1f69411e7b58777104940de35a9036a08b3b1c6f284b509f5410e713805d08f541066e38de4a07f371c81ecd691bc940ee0478ddea073355c6f04cfd99fa377a81bc73d0f9940d66b28de4a0671cf440e5031898212ec262880b00aa0582817c4571e1940b66ec8de4a057353478650299a9e354c7865027810602ca812c45108ae3782811c183020a069a810c3e91015407e0f985db102139d64088de51d8e151c2b74e2190f60bea7d3c80f1f4e038c731c0cd1bbd38461fd83f9101a206c04180f7195b0a8c7a24e1782f6061c408857b0eee38ae763856e9c5326344c94e239c463896712880d1c5238647188e13196e38547158e171a7623ec47a8cad13da277c73880b112e938a67148e1d131a264a714ccad13de39f44f68e29138534ee69d8e111cc222f445d8e63119a20cc4674cad995a3884739899d133639d44da885b136d40765448fb11515406e80d8813160a16cc583501b960a077c5835019a032204c80d8815162e07bc58a5019a032209458b85d91629406e58b8f911629406658b8f8f1629405e5ed8df717b9405680a880f180a0b3c6015015980a1ae46015013985637f46165011987a3f6c61d500f98863804622500b98f231ec805900d8f52204a805cc7b1ede31e27fbcc671fee208c1b58c689fef319c3b68c689fe731b46378ff31ed33da44124ff39fe63fdc411500982f606927d1c71d1f45401e16682cf0f89367e3c78d9f0c3d35066a08d3d105140166878ddea0072d2c2fe8b4ca0032d7c5b086170c2220a27ffc09b013a209a7fec56d10213fee6fd8de09ff314dc0c588109fef31b41bb8c6e9feb32146434ff398da3ae46374ff18d6a1f127f7cda31bc13fb60e988129fa720340418fd29fd708b44134fe9902607ec0c581d29fcf055c0cc8f4c9f431c747d04fe582e604240b34fcf9f9e20927f1c10f00aa05a27f0c169108a059a7efca1709b228627eec4d51051))) (q (ReplayFast.packedGroup 6 0x43528dbc089021e06a28dac0ab1eb546ce81288131bc205ec2298f58a363116c2298de09f9f37347e751af805e209a76dc42f1db546b627f889109f13ba640580350426016477451ab9026060c8d4c1391fd9469e39a873b1d8d469619e881ca347355486651a184be0bea8cfd0eb1aa6438a8cec8250d7e1d5c7da5195811246528cdce612015396e40981871cb546665a582151699465e5248141148d455e38e9156a32b043c78a4d499a9a35228c9c08910153f762698fdc9a9335247fe519190221df46ce90eaa31f0f2440a518d901e3e6485f518b8b963e7440981fd1ca13c467888e351ea94626286850b1bc9461e10790b89ea720741308f52a30b0c7c1308364a3071dbc3548605206938fe40d8409081e202c40e80391c7d460640d82611e8145fe1038e9aa2fb203c2d290251ee545ee62a8e3518a545b65c98b9122da189441451799432047c50b51779016389c02e8fd10c1220727f5c2271fd53b2635e8ec8a2eb3bd47ba51739bea3cea8b8c10522e234a46f15171820a3b5c7284f53903a01647a9516f933a032c4cd516d972618b45c84ecb96c208bc5af4d319eb634c47844f539ea6207266accd51ee9353e6a78ecaa2d7359c87551699016408444b90cc99fb0bec8788d0d19f9459e3bb8ffca2cb3d7c87487690efa37828b0c70922c1458e0be81a8a2c31c446f2514da29a208a8afcc0d2296303a8aecc551e76314a8aace2700ba01548aa515b8212057a8aacfd10bf6207279fcde51e7e45528acc7470f99455e135881aa2ab1dcc7e5514b8d96452a8a9c1f9104d454609b8ca3104d453e1d683c1104a172c3fc8e54a29b1dcc38490e8a2971b246f0514990263a7c87251479a1a377a8a2c2e905de209a89fcb930c522e4288acb7316de445489f51438e0a45063b98f6aa27f2e245c28b9f173638c488cce87179e2f3488c8e67183e39b289ec5cb102544ee6958de2a27335646f05137877e205284dd09b173144d65be8b98a2672df45ca513196a22d92735ce6b16d538265a88b6aa0cf419c704508da11a3822702d0671c09425e8468e049e3f3c7c84b512f955e425a84acf1f2129385655790949e433c8454f501da03a2a7a808d01114993a065198a4ca01f40445294e379466294a78eca0b143939fe5058a229fef3fdc73f4e779cee39fa84dd09b2117422c735ce6b20334064833d0671de33bc478fcf1f1e3a3c867938f209a4b349471b4f279e4e4046808906da0da403c7404fe38b7e3f8a807d00f1fef38a47fb4d3b9a763852738cd3b1ce1386669d8e18a23734ec88d509b9a76426a845cd3b211539ae69d8e6aa03334ec80c50679a76419a778cd3b1de13c7e69d8f1e9e3b34ec78e4f219a763c82793cd3b1e4d404669d9010a0db34ec8364e819a763a02807cd3b201d3fde69d8ff69f9b34ec7e64e299a7638a2896c5e10f1144ae2f08690a2531b5434751278daa1832892c6d50ca9448e3b08652a2431d843a7511f8f0e110288ec7b1087d38763d785509c33386470e511b9c322692738ce7122353f367e689a09c2b38544d0511b9c2a269a714ce151c51402e8058c809fe7316c7f94cb798b632da730cc59196d41be8378c509cdb39b46285075a0ea3982709ce131cc1446683a8c16a22f384c60b4e1b974a386a737cba51cdd44565d18e6ea2272ddc5c6511196ea2e32887cb77171d380e7018b5ca0fb380c5ad5089a1122d6a841d08320f93c8e791907ca11f420c847510d9e46423a885caa9157d44265548ac09bdf29746f7506b94be37ba80aca5f2029388e7118a449cfb388c5214e739ce639f270ece1d20d53f367e689909c2b38544c851079906321a732c8cd1cc940364678e649c1f23347074e69919e383a809d013189d41de83b8e689cc341dc60c4e67a0ee304a80bd017182139a680b8c149c2b38544bd4e199c2a38627e6ce151f99402e63b900a9fe731847f94cb798be3fca837cc2520dd39b6611906ea0eb2f4c83a4e1397a241d270dcbb91c3539be5db8e1a9d2b2ed474a4e3197663a52749cbb11d253a1e5d78e929d232eb4748509d97563a4284dd09b16fd422e8458b66a137422c5b14e6b9cd62d4a845ce6b169d380e59d8e02a1132ce47014e0d966e3832834cb351c19382e5998e0aa1232cc47054e09965e3822703cb2d1c11406680c8e069c0b2ca47034e6b9cd6381280cce6b165541f6581907ca11f2c0483e507f95fe41fa83dcafd20fd420657d9080a0f32be4840509395ee424a80dcaf52125419e833901aa11b2bc480d4e6b9cd64232833ce6b15e5420e56d90829e472b64841508595ae4212795cad52109421e56990869e532b448435097959e425a84ccacd212d3bc67789098a12b2b2484c4e6b9cd64252778cacb1cd739ac5564f1f956239ae7358a9c9e3b39ac5504def94ea37ba80aca771bdd3a3e5398e8ea0e729c47474e8d94de3a32838ca6d1d193a2e5358e8a9d1329a47454f219e423a2280eca651d1139ae735901c9e43299c735ce6b14953c9e5278e6b9cd628c2808ca351cd739ac50d506d943e39ae7358a089d0339ac5064e8593d63a12741c9e91d05403e8078e809cff27947404e6b9cd639fa807ce6b13cd39f64e28e7ca0d7270c73e4e7b938239ea73cc9bf1cf53fde7fb8e789cef26ec73c4e6b9cd639da7fbc9bd1cd739ac4cf4e299cd6) (q (ReplayFast.packedGroup 6 0x496c7fb4e199c323a1288dd25b2235426e6c6925b2135384e9678e12a0cf363492d90669cd7363492d8e6a9e3f363492d8f1ea0eb4b3c83a506fa59a41ba78ecd8d1e3939b69668e6ca0274b348095117a59e445a733d2cf1ccd405e9679016a023496c6c69010a12b363492d90949c0b496c6c68e049e43496c6c68f20a5e7363450752f19b1a2842712ce25145540ce165903325d94bbe2c1904ea5db0b3c16687c0a5d71cfc3a0815ea5d31db41b58822a5cf38bc218819ea5cb3ae41c290e8a5c73e3c41285cf0b96204475e88129d8b3b1440850ed901e409487652e18ed6488a96fc6270c4620a2668ccd1235d4b7618f8de2a5b720943bb90ee9daf34dc76b52d9886213042ae50f5902643cc45490f4a5af389c207815ea5ab086c2fe881aa5a72e4c3158b909ce709b40188dea9c3f42747489133a5a244ca7a9c6a70f4e1f128d2d1a51ea5388e717855b24a542ae0c390ab102539f67128e7d145e388c50b88631431386692d8e19136e26d470f8e72a5a32e9c9348ba8a59f2fbc8288bf0a59b31347678c4a9c4b38946c6ca050226281a92dc8f724b6206c1fe88f4a4b723dc406804111e9388e5148e229ce7446c7395199a332496c40d4d8f9b1e36347e852cb9b9a3ea2964d1731f954b1e83091a7022613ea937d19724de204a95cc17f25714b1683b906f183e308460d9205202d4b0e25a880aa07b370c81e52c19c22202a95fcb4b04362d3282dd05b10254af62b492171ca14aee45387c699633d3465890bea573025c7ad52b7871a3d7a95ace0f07a63992959c091033d4ac610990b2a2c704148b14e419c8213fa957c6350c66432a79fcf3f10494ab68798d5721c94aae6aa8d591e194aa6412919f23f54a9e0849060a54b3ccc7a252a39ed622bc7754d299a523942950c1810aae0692797d0a11e5d407e7c7901ea53f3b1c2a090e2a53b085440d529b858a0b4c8504f2fa37643543448f2ea5330cdc09f81629d77355475d5277901638bc93b5297827204140b45295a19e352c8685293898e181c6fe5291824a07028d4c813031246a2942c71325094a3e8128f0ca51b3984945cc5522e6314a944cbc904de2f1a8b9d1731c6948861639220a50f35bc6f0860521ad4a162bd87770ece1e62941d16910394a060a48a60a4ff2d8443a8b5ea4fb2d2c1108b4c999b203403e81a9199a435293dd02521c149e60449277821e067a8c9c80d1da20fe48c98f44a4eb2a648558a9aa4c7446c4ce899b08b6498a939c99d08b2266a938ca19242e285a937ca491d3e291a936c975014a25da931c98d1ce2498c4ba526b805e027c8634d23807a348a934cb9310f22e42933c8110af61ddc908d0eb233e4842932c4c109f5498e4c6880d1ce2446c4bb899b1e0a38b2930c13d009e058a92fce0f07ae399292ec10d033d496e5a58603169949663008dfca4af43c44398efea4ab2e4c5c882490486209a929c109033d370e7d48dc31dbd4946383870f1bc9493e50c8e41142d49365b0822b16bd43268208f992191492e2998de4a483389c90e92409ed315d47b48ec711321402924d01b179a381c7438b55173a491e5b48b809c5b111c71652459c1e0f6473252439f3248ea920c4791e9948fe27e88a109ed48f67a6885b01d148ee7b38843217d48e66ef8185034937b63608deca46f487435686af1f16207291ac80d07f23b4440d82a91e89410616182d11bbd35966b29040a467130c2598de4a4631cd439d8de509663da2691c2631bd533d604f8cab1bbe33d478051af807a46ba670c81b04ba0d948de8ce11a463a6282bced1006a415c27b4e478d0e391a917cb93048e2e42916d0a121a948ae2eb877721c548a618f8364a44f25d42238976a44b20448508f5b06fa377a909c45b2425488e3cf85ab0f8d488615f8ddea43f2a9455b521d8d721adc40782cb1039486e0bf8f9a9f9f20943cd8fcea4331e7c3cd8e171025471e8e388109c8f1c7472352179c8238048ba51199c122e1c5d08e3122622e0c5ce9118a1cf439c41152158992202a909cf8308a637e46f05211889a3782907c705241b1dec7b550358bfe40d2905c80d007e3bf47a25209809e014c41352078b5e1e7c3e45205981a1b0c607520387922052900c0a71bbd47fe4078e2f0112433c204880aa3fb1c2c87451f39e660a8c8f990e8a3f73b2476f51f99f063d62873ceeb114a439a869c81510d6434a8fbc7390e8a37928facec70ef6438a8f9c71d1035407e80f8824a3e311347fd8ddea3df207412d836519ba42da8f6c3cf1bc147ae2bd8ec7235947a65c982451721397e38c857b234e46b2896c5df225a397a8f3ce2700ba43828f2c42b086637828f1c3d51ef5478667f8f5a9d5f20348d684f910163b447574d538f3a1e6c76390e321d6354c6cc8de0a39b47346f251df9046209440887771dd63dac76186d70e161c4c76f8e758f3639d28ebd1d71bc1353e6d48d4ea3bb303460782dd05ca377a7eacfd51019476e35a881ca3b335546f051d79d9247563ba8edea3a716c43cf87c6a3a306040bd90f4a39f06040bd8f0ca39b43cc6b58f0ca3972094411877520aa3baa8e4c80f1bc240942158f72a38f152476251c59c4e102c7a5881ca38718247a051c1879220528dfc2a31f820bec16e8ddea37b0d2c1a18de2a377203486a883d218146e640680a3052e) (ReplayFast.packedGroup 6 0x10bc9a253c98f8e22c43e453c79da2203292ec08924b94f165b48e87170e2e6a9e1c8030f81414e829880ca0971fd482552a5a6ee203476892a4a783204c90990d8a77f204478488711e794ef640682a321494eee6f58826a2eb20447288f9722ea13fa665c25d104d34069bb80fd1d354a8e9518822a41b208c385920c9a1f343c6808ccaa7733dac2b184fea76f4ec440653b59a523a9a8bfd3771f6245fa9a2c53b0ab93cce40690d51eb63ccc9a2538190223e047288f3d03ee02a4413537ba1424dec9c04cd1901a46ec6688f44a767208c3bb87f91dd53e3e0fe8f8f1022176c41253b181ea395a971c2011f624b8c72a53afa6ee080c87e4e838e6e1ab43e64d2999ae34a2701cac51c3228947128a3b14b641cc5538abb1e5641ec835910b221a41a47018b59223639e498a8a21146e295c8388aa5156e3ca483c909116ae2dcc8878d3b1cee3c7471b8e8915462acc84c901b1c0e2d545b78b8b1cde3a0a9d6c5790efa43a29d5cf3321a94ea629385831ca94e9e43681a2a28f01747a54cff99fe451a9d2ce270d72036c8674d39a20634e47ac53a39d4e34567f68d1522053e7e1fc8f9ea7432dec93f8b789b373d0c6cd8fa8a7334e64409539f8ed60f0c411539d8d421e743e2539b901e3ef482082d100fe490a817c8130f4e40ba9ccc79f0b963c329cbc2db05ae209a9cacfd71f794e4e03e880ca723023c406538f82f63d629c6c60910154dde9bb880ca717209440891670eee353c76f53899f624b5c205810f10154e1e4069385011e01f48508efb218d4e164068f452182025c77d538387f2413a6eacdd51dbd4e066ef90a1014e459a9bfd21303da440a9bec78b09c6438a9bdc09922cd4de60198ff39da213da809d0131fe532de8098cb69c4b389452052f19c4a28fa70cce1925e138b64ba897724da38b4408537781f2203c24c80ff1029367e3408d9ea57b3ae495e4cf5812a33d2864d0c9101d45c66909170a317173c8c552f380664bca742cfdb1d094a8697492a0a3ff020c8ff5057807e415a915d22b102145de02a9176a3071a0c8c151c5881247126fec4c31bf94aee95d87caa47748ec4075245a48a202a9bacff91fd94dce405840b1fa14dc63fe8f5e995b03f4656536f8e7a1f029b6c79f1e194d0e5c08b8326862dea76cc2a520a23b629b5c8150a5a1fec7c65249902a14b44028f8ca5e73b4401f8f3710353b5639e864b1da93a0e88d8e791d064bcc4088ac524da3ca469d90791cee424473f932916ae29445b68e89170a2a8c5d08ab31c624264924930aa6d3365c7b54fcd87f23cda73ece7d221638649788e25147e29648398aa71576423c844911b1cf23a0c9798a27147629548388aa5156e421483d906916b2444c7e68e771cfe28dc5288e8915462acc843907921222d5c88a8b551c0e406c84c912f158a2b0c80e8fdf24da40429b3c3b310494d969b288149bfb1d0c2fc8dfca5132db45b48b8517022e8494453658a5a15f474d53638816433a9b0c10b1015400e93e900310393cb63ff8f2ca6bf36fc6de8fd0a6bb2ea431c8ba6a6834d04407535b9c5e020c9905359902a171c87e5357a02e30829aac8230e3a160c7af53539ede1f1a9a8cdd31bc94d3e2e790fca69b3b9440e534b953242ac54d5243901e076c9215313902205ec9895349911e0d929a3d051054a3d7a99ad335101d4d1675c83871dd54d0e5bc927f22614a265ce8e95266e4a229a0c1db23194cfe1738826a5134c149448bcd26154cf63a3902b8d461f128b5c8110eee45ac8b34d4b9a9640aa99dc7d31dd54ce674a930b179a4cde7438e9325a22e5a7dbc80f03ca3eda99ad0bd10b23d32999c88505f54cc667c8ddea65f219c28c532b85ca4caa996cd671bc9459e8b38810a6570b748a58df31bbd3ef640781db1f794396409879f21c9478668091e09b9347dc6f2879b0f913b5640e85fb1da9388e9748e229997332c6ef4dc59b8a37247e55329946e28e451791791e393cfe41287f51e7d4c8640784970b7e4c82993c80d21423bf48634ea39d462032992c7f3240d4c8e4068ed1218d4c8635790cea63f2f345e59075259d4c764ce899b24e63e0c409531b933a3c144cd5319a026315a98bc975013225da98ace8325e54c4e8508f5aa6230884405530f95da1644575521f949214245235275a0f641fc5768f2924ea487a985cbcf20ea399c98551998cfe1a0c6f0527b901e479493d527da4fa4664405530da0ea41dc985cc1f1cd94c26412879f23f5414e0199052a5f343847868e2f25f14c1e72c8f789f3f3e7c85d90b71c4e3f44301880aa05b370c8168fa8a60b317478c8e609bfb1c543b88dfca6072d8430a8b5ea60345d450b52ff9d8e13ea97ec2cb1e994bee97483670f814be685581a2a5ef38bc0898559033d4bd671781130ab206a276bcee121a1335e66b8ed69d0b1c748ab8f409bdf20542c18e9aa1173e3c0f890fca4c720542d290fca58b20943ba86cb259b1e7c76f52b3821e4aca967d2cf259a4b1292dd25b24c5446696692cf2231445696692cf222941de96790769b1b363492d908aa033363492d90189de3363492d8ef09e4f496c6c68f26a0db363492d906c9cfb39f46f7506b9cfa41aa80ace7d202934ee92d8d3a9ce3496c7384fcda4b63f32714d25b1c51403e92d8d8d201d39fe6c68e7e9fef)))) (q (q (ReplayFast.packedGroup 6 0x4f9aa3cd2df21bd44b689685dca8ef0ecc41254759c623a549688b9aa8e719fc8cc8ef30f4e1f1aa38c1e51f62043c9ed546f84c20cf41b2530da7ee36347358b83173a4cdc70f93f9280a4c32958c03525614ae695c8810a8db07940cf546b853250e2903c813240e144487252439c8a490aa34ce792629519e8f4930aa4b31c4492c54658ace43f2a23c8230af2511aa31d0ab1f3a4392a30c73d2835517e2d38fc9102544760b481c701d135764069451079243f42368d5d093a350488e849ea8bb506c40e51fb904a352c8fd545b902607ec7ac8e630192489292bcd0324ad51662bc9358a82f505c78e545794a250645595455902a15fc74d5303a6724c0c6f05453902a15fc72a51f192ea25dc05391f0a8a34ddc07a90fca54f07949534f4f9e9e208aa27d21d0d5a4cd402e881ca0c7193491d8f67103a1cf48314fa9904a3b247d4520b901a46ec04b920aa89b20542e7857321f9512e798886f1e7951268358e60a88f1ddc9514fa9904a3ea4877879d0f0237828acc6ad22b1511614c82a11f31460640d803f2301510e77994351bc147c64ba8977244e4c5c8f8543f9cee50faa20cf9122054d2e9a59096a87f425c78e934ba6963852a1ed2731a753a1e74393f8a87739dc78e5439a45a20329bad375102550de350879d0f95494627b85011ace4942a1ac79d0f8d50ce40a87f31e1d40367408e07203a501c70a8b6f212e4032a18d40716de4032a17d2df1fb14c2641287f1261150b65b79118a857381ca038b6f284950a6a048e8b232e3a02a13ceb91ca140365c594249cd3202c734900d001a003c41354259c122e1c9a194239742386c99c5421a13a5012982d3051fe9507e7949087158a2acc7ef94091e3a38dc744541da1224ff29f2ca492312291a99fc2eb267d446688c8e0927422e1c9f2541b8d5a4f0aa0cce892811502e8488e0727fa502aa0bcd3b1ced50563f9879f2791504e90e92ed11721f0aa08ce07280d503e753940d020e3ee2a06cea71bc60cd40b1540ba80e4c2a885c0c11ecd4bfe97f899a9c0738dc744940915664264840909127fa4c2ca038e07257f406c8498aeb1c2a465c9a5ce8120394f6e02a815ea633208c1e288149e331e9c35187c2a027404c78c9318a007400c9ed531fa0064c7a76cced926964afc8018e029cfb3b6480192bf269639f29a1d00326854c5695f9314a233400c76c91189b1b4d2c95f90031b1940669a592bf20313bc69a592bf1de13c9e95f8f26a0db4afc836500fa57e403a7fbd2bf1fed39de95f8e76a0fb400c83e509ba0064d2c95f909aa263400c8984e139db2384a833d34b257e419a735d34b257e39aa704d0031c113c7e9a592bf1e3d445e76c9116a0234afc8085095a57e4d2c84a4e05a6964afc7025089a0064222790d2bf26963c8280ed34b2039405680a934b221544269a59015221150269a58aa2a80f400c5aa54059db22f2a712ce2514b1386670c8a26a807389452d5401a6962a929ffd34b154d4ff68018b56a7f7400c5ac53f99db22f329fbced9179d4f1670c8a24a48f2e145b493e597424f92981d303248d4bfe4ce916f25fd40ee03e903aa71720442bc938aa22b133425c8de49dc71714771530b9db22dcc5b78b8b173e38c470d930b222a2f349d093c4a7eb042475453f3a6ee4eaa9f8c17b27df020c0d453eda2e60d929f5d3550d0e208a9f4cf9121f14f9e0bd8e32a56b49b44064f4f8d0e3d3a85ac083102605ec7288f5b2626417468380c92169400680a8e191c4a400c95f934b14b241cc5538abb223639e498a8a27147629548388aa5156e421483d906916b2288451b8a511d122a8c559908720f242445ab927f2216423c83e9113101634ec73b8f1d1d024074897901b1c0e2d545b78b851742386c99c8b8116d238248009097256a3bc2980d30114314f965c093399db24ce29f1c0a1104d3f1602e8162a5e3125c40485f69c3f44d470f506b9c324afc9a590031db2289451d8a5520e22a9455b8f291ce239e498a8a21146e29447448aa315664264840909116ae204c576916f203634ec7038e7716aa3c745b78e81170a40745d08e151c36425c7048b8126732e7499c527d90260614731c81301863d627a9c5b11ea538ae7158810999f38a469d8e65133a266c98e8ccf1cc6203a92bd25710354056712901524fa204c835921f14c149f671291972029389670c8e25144a49f440892f122f228ba93ece191c4a3f7c5125003a006206c93e8fc51039405652c9014a7c3151c2b84f7f902a169c7bf53df84b2099c4134e199c324afe4f0937713bd39ee7388e791cf626d48b78d3a9f8b3f1495f880aa7bb37e481251a5a7921f1c90e91a4a6e3208c34393709f5737346ed8faaa60b4c1480553db903a2e9c969931ea6db204c2eb936c9baf1e943e24ddb9bb6375c7e553d985964cd297fc45d1025428e85192fea7af3a349ead19714a149fe5b98b8917162de493f8b6ca7a72adc79452c7a34e4b1c7d884f8a737203c2d3881300ba4e6a988c60326213f1e0bd8fc6a63f3b647048bcf170e4d0c5cd8b971d0e427498f4ed9979209bc5e34fc783b23f1a915c4e324553fce7f98e2f1db23d129e8ceb921d14f3e90490baa59b20942eb92cca79b17148ff5191a322467c6f04edb901e38bc76d53b3904615e49d953cb8f82373c3e353458982) (q (ReplayFast.packedGroup 6 0x3e226c8c8150b0651dc98c8f852916076c4068e2f25d236449f388110eee173c6a48d4108861114891912b25c214b4293852b28f6388c405911f0f7e1ed43de8fbb27b20f0c1d9887b1dbe3d546bd8fd90e3a138c32791911b4a3eba7eccedf103a43a482890550d1a37841fc8da50d8e3f641ef84071fba13ea7ddd47726323e14406948b27ce20443bb88150b06173c6a48ec907663b7a88fce2f28ee4c647c2881525c2149c974948b28f614ac6c8880d27ce20443bb85830b9e35246a0911f094210f470e89b721fa3eec6ae849d0766459c8b58d5f259a396a7ddc815101a51dc98c8f8529164ba49f388110eee160c2e78d490ece36440ed8e2f1d9248dc7dd83af1c7a486476f4fbb902a51dc98c8583101a3e14a4592e927ce20442e790fd092636443bb8d491d922c94555916f223639e498a8e191fbe288451e94030a4e298483993ff157640545618f2b210642248cb8a5520e249d483493fb28022adc79481db1c4628bc51b8a511d1250245599099210242449fe8b73221e202c2968c5d0a5614947d8915f077a1d9c63f8e97131a38bc6398fbb0e3a4df42718b7b215643ac5c481a1022204148bd94830f8a4e743cf8de124ce2bb472d8da112ea406c9228b611c0e40646c68b6d280e38245c28b81174251d45ce93371c3e386c9fb93f9280a445c9678e6120160ecc88354838f660ecc76f4fbb901a51dc98c8f8529164f9c40887771a92076c1de8e2f21d246643438ec30dc24e743ce881b074e3eeca408dcd103a385c76381a1290651e2970c80d28ee4c647c2948b25d24f9c40888150b06173c7178ef921f216f43df87b50f7a51ec40592e11b22522c406947726323e1497493e710221ddc2c185cf1a92350488f84a10ece38bc9ec83b31eaa3b7c6af849d1a8e35147d78fab1b4a3b1c8c852e1a8ee4c647c288150b062034a4592e927ce204477c85cf0f6a36443bb8d491d920ecc76f51019ece44040a3815106c9522e1de94772632203471785810ed6522c23b889b08621f1c405879d01ee3c2c3ba9319101a0f0c87392a325c1522e1e483bd0ed61604a3b9319102a16e4a4588110eee173c74e83c3076648347268ea51d7d522e40680f72915523e0ee80c7027a440aa45d47726323e148b7911b136e39e498a8e19131a20349368d3b1cee39fc51e94032652295c74793ff22124f5ca008abd077a20542dc8b250ed6160463f8e971c5e522c62e948f18360f0c1d98c73220e402ca48852714c207748cb93d914a220745d38e8927925054a04879d0f362bb455c908f210a422483d906927f63b6c6cb871d0e2613cc2718ec110362dec9278a2f0546444c78e8e811e8a407401a8ab5101649148438f1f087241e480d915f1bc24244703877527fa501c8738b7316de36646ca8b89170a2d847378ba128ea2da49fb8b81173a4ce499b8e6127f2315473387d7183e32dc60e9017280a387c8989097212a2b142aa85709b2f39247268d8b1b2e378276dc5270b7210bc76d880b28263b3ca385491a2de446c4db8e79262a38644c6880d24da34ec73b8e7f147a500c9948a571d1e4ffc88493d728022af440a85b9164a1dac2c08e2f1d7a3be472a9433158a2bb4795910d20f6422483493fb2922206c5bd82a322263d1482b8035007e1c2c389880b145e465c217843914a2457c7ce94931ede1e743cd87d70fa637849278de518aa439c6fc8d951e3a49147308b611d023c845b88e8b03b62e24a048fed1cc62ae455a8fd71e52426499a90792036424470393fd280e054c5b6942514c2425484b5493a7924f6440e54918ed6160495187d327924f6440e548f877a51dc98c8f85078620540ee85b91c5e48dc3b587c70f3a160440693eb10360a8c7a28035101610bc21c8fb2a91b1c743438798a9170ef440a85b90ed61604a3b93191f0a38bc38c852d1caa0f0c2dc8e4d0fa64f249ec881ca91333847ff52e1a0a2206c01a8f44a5971eac9655449a4e251227c2cf851026169c8c74d5b9046404480e912f2036381ca038b6f284a425c70a8ef1158a28bc3bb84f31ed53e267c488229f67208c6f091991f653e267b58f8910463d7c75192a51ac53e161e18f84a3f7079491b50bda17e210485e4f858792208c40994770f3e203471788150b96160ca1994511efe14ac23683bd07663e140f291fb1ab64f243e3881d243a3e2a6adc8130f3e172c6a58d910ece350488f84a1093a356c6af939921e635ac81651fb83ca11b440994770f3e203471786df05ea1f1c85f92e91b2247ea7c2c46d1026172c40688230b0651447178f8525c222c490e881d00ba07947a65479822613ec1fb83db28f147ee6a5881323f61ddc3ba88111bc238cc22e91ce9ce720542c1852d28653cbe797880ca81f044494652df903a437c8658d3d25bd4c663f987ef2631495e92b90c4a7b301749ec54859d4e52146f152938e261d0c94954879036076c01a810f00aa41947dc81372216521c9ed835506ae0ce4878940f1ce63faaa43c13710360d741b0817921e23d047f582191d4d442e077910aa90b0e4c7f653db821e4f6aa40c33d2901520e1f183dd09f552060ed914700ba46140888105281951fe0ed881102f64f9ca2d93ef1fda33de67b814b266939ce0798e72a8fb076c0bd81fb27de05347f6547b83b6043c0d080551ece071c7dc53e783b6) (ReplayFast.packedGroup 6 0x350422283b322561a348e58d990f3645ac8a04d219c5e51dc98c8f85102a0ef469085bd1fe64f645d3881d18362c942d38aed29162aac80a8a61232e389483993ff1576423c8448d9122de446c4db8e79262a38642c181db18fe3a5c4c6880d24da4f9c0bd8fc922c634ec1c591b703524bd45178e7718e6202c0888a3b1cfe4ca4708929314aa4f5c528904f24e24a2ca008e8918ba3c7455b9409076621ec7409085283e2acc883901d20f641e4805912f20d24244730901b27f64ff47038b73280e443c5b78b8b1cde4cdc56287772766511c7b5905110363f6c86a91b9012e06d47eb8cf7266a3f9c0ac83651ede3c4299bcd3b1cee3c74740901d174e20542c18b251c2a425c7048b8726862e84a3a8b9d266e4fdc80193f9228241d49679245280a4c3484e93a121353fce40a83bd1a4236442c1947726323e14a4581db101a38bc91b8ff310221ddc2e7948d10364b841c581a5256646ec855880b22ce029c9cd881d2526486470f8e16a5c351dc40a85831b223fcc40887770b9e35249d983b31d853fce7178815077a3484a3b93191f0a522c0ed92371b2220349f3838b27d6206c8dc939b103a3fcc3cd8e1f8e6e1f2a7f9c8151fe614b462e8d210bc651dc9028b25077a169c576948b155640542de8a6126323e148cb8e2520e64ffc55d908f2112364440693e707164fac5bd916f223626dc73c93151c3238bc7e48a2f147629544c6926d1a7639dc73f932927ae500455b908520f641a49fd9113103646e49cd8ba7283e41e484893fd16e62e247378a511d12502455981db02f64fbc08891b71016207494992711e3a3a0480e912f2036381ca038b6f170a2e84a3a93f7222e4a2c8dd80a518e6160c63f9141248a3bc484b8e0917022e7499b93f91c3e1ddc9d981b51d8e33dc9f083a31d8545066f28ec122813fcea3b9205164a20541de8d210b4e2bb4a458aab202a16f453093191f0a465c712907327fe2aec84790891b2220349f3838b27d62dec8b7911b136e39e498a8e191c5e3f245178a3b14aa26349368d3b1cee39fc99493d728022adc842907b20d24fec889881b23724e6c5d3941f20f242449fe8b73171239bc5288e8928122acc0ed817b27de04448db880b103a4a4c9388f1d1d024074897901b1c0e501c5b78b85174251d49fb9117251646ec63992370b0631fc7f990f925c21f2c7b7879b19ee3e240da87191d822b1462e92451cd62e045ce933727f2387a970c8150b0651dc98c8e2f077a34842de8f852916076c91b8d91101a4f9c1c593eb16f6206c8dc939b103a2e9c7f990f9240a2c942d38aed1556405453091971c4a41cc9ff8abb211e42248b7911b136e39e498a8e191f9228bc51d8a55131a49b469d8e771cfe4ca49eb9401156e421483d906927f6444ca0f907921224ff45b98b891cde29447449409156605ec9f78111236e202c94992711e3a3a0480e912f2036381ca038b6f170a2e84a3a93f7222e4a2c63992f518fe4b8439b8c5d1f123b049228ef1212e38245c08b9d266e4fe470f93b31d8e4a942804e1fa32e2bb44db8aab22de4c6474b8ac51b1a387ca0292cf1cc2402c88383a9074651fa7f9cb25102a0ef469085a715da522c55585bd14c251dc98c8f85232e389483993ff157645bc88d89b71cf24c5470c8e2f1f9228bc51d8a55131a20349368d3b1cee39fc99493d728022adc842907b20d24feca0f907921224ff45b98b8914a23a24a048ab303b605ec9f78111236e202c6c8929324e23c74740901d225e406c703940716de2e145d09475202a423c84491131cde4a2c9f3838b18e64bd42c18c7f1d2e17942ea85d30b9e4a145628f6f074638543e59107212e1cdc39e900b18ba398498f8b9317223fcc70886250c6218d49578ec12162417a690cd91102a160ca4583bd18fe51dc98c8f851d2e38bc690852b19a2306c1e183b327b231cc883881d20164f24a0a90bf10221ddc2e793b31ed635246c584e31aba43aa85fcb25155620542938a61232e389483993ff15764054576908f21121e6c7b793d9103a14b462e916f223626dc73c93151c32160c0ed898d101a49b49f3817b1f92458c69d91b727de28bc73b880b022228ec73f9329252645ec52a93d714a249c473094011d123c7455b94091d024214a0f8ab3203a41ec83c912f20d2424480d93fb27fa381c5b99407221e2dbc5c590bf1ed6439c9518ec120a24eac40d92451e8a027404b80a3007a356c67b8fd7181a303c0fb8cb1228942fe40a852714c2160c59287730fa2379460792451ab54a164068f8f0b9e33dc0518f3299a320546c8858328ee4c647c2948b03b60ef44068e2f246e1f1c668838b07220ebc9f381a521aa20448558f9d24321ddc7628ec325093346a3b83bd2632364471788151f0a076c91b87c70f3a160c66888110eee173c9d98d49233133466c8881528ee4c649f5881b291634847c283bd1c5e076c91b87c70f3e1f047678f6f0a5a3ec42c1880d27ce05ec8b191b927de33dc7c881f721fa3b9e37182f505ee3b9c6588ce119a133de7f68cf720b534866c888150b0651dc98c8f852916076c1de880d1c5e3be472a943310223e3c7ce93e727de3ccc97a8d21012e028c7eb90bf231a032414e8cf9270a3b4409784f70a023f6c38e871322ae485ca498e9923163dbc6978ea71fd94b8638c873b0e6a))) (q (ReplayFast.packedGroup 6 0x41a49fd8de900aa3f8c803911c9bd34c6441287770b9e3f2c76f8d7b09ba149c530852b0a4a3f7c2c19477101645a46f48d511a8217ac70f504f9c662b0c55588111fbe4f14974880d1d6e28bc51d9403231e51b42938a6120e64ffc55d8f2b26323a5c883923f0a5a0f0c63983bd18fe402c1e48b2518ba14ac2928fb101ee306c3b48767104a1ddc2e7898d0b0651dc089810f02220414937928b14aa3984838927520d24fec8278fdb0e161c749be84e3103643ac8cf82a322be461c40e8ba722d235046b785eb1d823e3c3cd8e1ea30f21ec4129319230e51bc71a92daa09f48fc8c7946d0a5a0f245928aab1c662b0c4088fdf278a4ba44068eb7145e28eca01852714c241cc9ff8abb1e561d9c088926f14aa41c493a906927f64c6474b9107078631cc1de8c7f20163174412928b1cc2043c405811310f614ac29280f718361da43bb85cf010626342c1947719a243a476390510f363f3c6ea8fcb20aa35ec6e3904f22d23f045d38de91a8217ac6af87c51fba1a8c8f64d41964a173c87e8f7f0b7e204c57689b722de35026f4cc0d22be1b3c6f44fc1821e044c0f2947700ba461c165881b1e6e3d32827c10f022621ec1e481e5263251dc40e805d230e0cf4165881b1e9a48f47108f790b7e0b9498890fd21e63f9c7e8546d901a48fc7198811231e4ba475b808328da203407b8767104a1ddc2e785832632044c087904f09ee14041e4880b0e3a455c76390f91df23e3440d879b1bb63f3c6ea87bf1f823f2c7d78d5f1af6351c24e91230c9d48fe3b48e33102220943bb918f0b9e2034041858325d2079498c9477247e1c6438e881b1d923ec4293937d09d2138c855919f255206849848fa90f36043c0888105102638d476094811ade4a0a764d23f0e3a206c38c8fdb0ed21d9c719918f25d2203475b808328da204441285cf2632160ca3b8113021e044408285011d8e1e6c6ea8f111d923eb48b48d511ab2459a7d6d319103a51bc10486db21f148fe3b487671c662044412918f0b9e2034041858325d24c64a3b923f0a563eb440e946d104a1ddc089810f19a2202c8b48ec70f3637548ce86c11d9237a61e78fdc9f5b463c91f852d0a56149c7d887690ece38cc40888250eee173c40680830b064ba40f2931928ee017419e914728e23f140898111020a334440584d91d8e38043cd8dd51f5a378c8ce8f110d823b247ee9185079e37a440d8f7b0d0e101469f90e925ca0e3c1c8909f034a0d9485591c704d2096c87b90c32216454291fce3310224ba44068eb7010648fc089946c9bab20943bb8dd525b53ade0f28eb69c670ecc974880d010607940cf811102263e244058e3321564f9c409921b231e160c98c9477104a3e741e487671dda3dfca19879f1f0a51449cc8fb1229211949ec816322ee455440d91b905463f5c85c8fa69abb42ac7ce916699a3044c08484faa1630ecc41252af8596097c99952a5a65638827c4c1e5021e02440cf4fc185963f049cd4e1f904a1f143518de11b3a4752815c79d2055461e16582fb2656024c8c351fd8ee647f2969d15d1bca4b4c7304e319c624fda959d06927f5508e5c09422a4bf497c405522fa45e4c2a891d12309454b466b690d69c3750ec7404e6f9cde386c9688b9ea8cf20745d49466a5c31e7c7a1938b1b8e1682981d15f2605478e8f1880aa137489c6f0909d92ea11344bb5319876e4c644124ef79dee2052986ca5128314b3e17a8c1a9def15dc77b5075902a15cc77b4fe79c4e11c47de543196e6381c8879430a5eb029c8624dcf9b9a373c7aa52579fb6495a835d1131c0540364098aeb27ca406c8065449820a04448bd8e61021e202c5768a611026465c712907327fe2aec73d93151c3228ec52a916f1a7639dc73f932927ae500455b908520f641a49fd941f20f242449fe8b7317124054847908922260794a24906b25264c0440e8335027e3f129eccecf02b2401c7a6544995da204c8cb8e2520e64ffc55d8e711cf24c5470c916f1a7639dc73f8a3d14aa41c4a008ab7210a41ec83493fb2652507c83c909127fa2dcc5c49015211e42248898111020a45eca245433902a169ca1952d3a5a64c2a6cccfdb0e3a51bc40d50638ece4a4a75bc1091d6d5116154944520c6206a895c79b0f893506712907327fe2aec80a8f2b210642249e2911b1cf24c545108a3d14aa41c4a008ab71e5241e484893fd16e6443c51b8a511d12502455990992036381ca038b6f26162e2ca1290971c2a40747408f1d1cee34ec4ba89770892112c8b65477a8ee0f0c411543f9a7650fa7c7c7370e8637926a4c17b03b620546a48577114643ec7c785cb216935260bd81db102a3dfc87e8f8f0b9e42d69898d15029642d26c8d0fb114643f2921ce451f3205ec0ed924326823d9c40e8d0702964364a0ac5a72829522e7b7839b0f9151ae4068ce528d53e1640a85270b7a3952a3bc3c928ee4c647c2948b03b60ef440688150b06364423b846d08ea3dfc87e8e9b1f1e173c7ce8fb10a5a20449f793e725d20e2c3e387c11ede1f4c7678fed1ed604fc43d8fdb22e20d926c8c80d01ee3642780c81b07520e8ca2d94851eb6394414f8cf91a6602c47804d2183b6017494c917129013fce29385bd2761364640a9477291636447f98d21078620442e785830eee352498c93b3288e3dac6c590510e26) (q (ReplayFast.packedGroup 6 0x42244db916f223639e498a8e191a6631747c4947727e220445618fdf0eee511c90693b31e5628847b5881b16f6414483d8a3d1fa6521c8348a55145e4fec8388a37222650045288ab71d123ca4a0490791566424484c93fd2036381ca0381a90e2620443bb85cf0b0642ac6ae92191c2e438c76f8db71b9e137c27392d30f9645a46068d871aa2452a9f7d3ef0786208a776c80d01063bb41b485a7102616fc921d24328714fbe90185a7102616f4699880d01063e240f2931928ee160c9f78fb10bc651fc9948777291a206c97a8113021e04440828d5b233e2234154838b034a42ac6ae90e309c2138c3cc8ec3238e35448dd91692042433407980ef103a0854713833d04c24984a378e99281a0d347f54d5ba632480c2c18f891a664ca43bb948d16f60f2459285a715da2aac2de8a611026465c712907327fe2aec2df89b722de446c73c93151c323f7c5108a3d14aa41c4a008ab7210a41ec83493fb27de178ca3f92f5021228bc51b8a511d125024559908720f242449fe8b7317120414088917b021e4054847908922263a5c8838fb1240a31fc62e880d010626340f2926d1dda0e2c63993b31ed6402c7618fdb0e26398492f8d5b259e21ec07b86d91e9a4b6c0ac93eca5eb203404192031f12079498c93f125ea467e3bb858327663dac76184e3233d4ca698c8e9728fe441c90193ef0bd6178c29585251f62160c699920507922c942d38aed155640542de8a611026465c712907327fe2aec84790890b7e26dc8b7911b1cf24c5470c8c7f18ba2034041898d1f120794a3b8811158a49b48b1945f1dda4fc47958d3b145e0e2c089810f022241ec73b8a3b18e64fac405917b01ee41a473f932914aa402c40d8b7b237646e49fd93d714a23984a2480a52736444ca008e89259e20745d38ab72812384485e92931e522acc8b480cb24e241e484c8ded1e3a424480d8e8127fa381c80e8b73280e38545c48b6f212e39bc5c28ba128ea400c98f9141079645b2a3fd20327de178c7d885830b4e204c2df85bd1a6620340418f8903ca4c64a3b83af111e0e8c1d483a527d646ac40d9481103a51fc3bb920d27663dac3448fdb0e2613bc27184e9290e45a4a1b93f102f651f48328111290a523c7f68ce101e603bc09b88271ffe4a42a1bc6ad286e438c6b78f8ea8ff0e8c0f292030b4e0ea48d583a5102616fc4068083102251fc77693f102f6044478053efa406160c2d388131a66203404183c91f124c649f7927d1d6e517c725838b1f3a477c87c527da7de480c2c185a7102634cc406808307923e240f2931924fa173c3bb8e3321f2523491b881b218a044c087880b1f7a477c1c59235034a13dc85587131c5648646e787ca9f7b1ddc90185cf0b4e204c2df880d01063e240f293191dda05ec8dc91bb071606d49d98cf70dae3dbc76f50c5a406160c40680831f12079498c93f123be4bd61c5819ea4fb0f2459292030b4e2bb455585bd14c2204c8cb8e2520e64ffc55d85bf136e45bc88d8e79262a38645178a3b14aa41c4a008ab7210a41ec83493fb26323a5c9f791070b0634cc80a908f211231fc62e880d010626347c481e528ee2044562926d22c63bb49f88f291a760e2c089810f022241e473b8c7327d6202c8bd90911cfe4ca4805881b16f603dc9fe8a511cc2444c8dc8b731d124e6c5c49409103a39bc5599293213249c480d8f1d1c0e384474094070a0245a427b901d16de35a470a8b851d82425c5d0947520054fbe90185830b4e204c2df85bd1a66203404183c91f12079498c83af111e0e8c1d493eb27de206c90685cf0eee4ecc71990f91ed61a2491b86d71fb61c4c93e9065286e1ee43f692f51b9a051470b8feca5eb3b3c40d81e52356204c40680832902207439b8f8f2692338470b8ec722d609b4a478f7d1fda3bbc97a80c1019204dc0a590c51f7a33d441350658b4e204c2df880d01060794776817b237233da93ed3191f12480c2c183af1a6620342d393eb0b7e0ea49f787771ed61c4c7ed93b30792173c87c86d70106079471992370d12483440d83a324fa223c40985bd27e250dc3dc87ed20ca37341b091411c2e3b1c880916b03423bbc06492f526623d02832cecf03ca204c832880d0106520440e87371f1e057c0b393491c2e3b1c8b58051026e09747be8eef01824f8c8625437a86e1f2c73a91989a670ecc4124cd5a8ee204ca40817b103a3df420580cb090942d62e385a71ca94fbe409881b0106079440893e71f9205ec8b193ef02260444a428d1b063e0dec72890b519aa34cc6788cf90a023b4477f524790362dec9269246a6833f5c9a0530d956628dc9864de99ade15c287bcdcb225942d6409817b03ca42d27e7cc0d2656303a827c3451bc551b640e82cb103a017412f8f78a58340fc866527f971249fc5bd4e8b9d1650227c4cf890786208a719d37701ea43e27c4d2e91f1238ca97ec05d25f93e267c492c0a5eb203414b92f49c670ecc7194dd78b4e375a91fc5bf1e0538ce71988111fbe4f14974880d1d6e28bc51d94031586020c4c6918f0b06079455593191d2e209488385cf0eee1d9c3b4923f183603dca368fb10a4e14b45308c5d20e60f241de83c327fe2c9463f8c731576402c795904f0342451c8558d5d243220745d390e31c564e2c7e584cf1f9e371c8ae8a4921ee398452a907124ea) (ReplayFast.packedGroup 6 0x4fe2706ce0d27f5382e70593fc9d1f3a3c9ff5073a0e64ffa746ce8d280141c68389400a5c3169c970544583ba5112a27c6af289d516ea2d8810a28345044114d9f9b3e208aa39c8b328e545c60c89170a16b42d440a523fa47e2052965d2cb10495166a2c88149b331c646cc4d299a2e34a29d6d3ad10454ea69d48814a40709bc328545f9d9e1d2a6c8cd911029512ea258810a91f523c409548ba632522a9d7cf91275d460e21c91829f133e241e188229f133e24a2f8811240615e46998719208f4c641e183b3208d4bf64068efb24594dbe35a936ea8bf517c1dd945f25fa480c699852d07923e2498c88230e32160c7b58f8d1eda159c7c893e71156453a9f3c80d03ca204c0bd93e71eb639441cc836d20b9517e97e8d33101a0f249018f89263216fca2f80f720660ec44128e450b96474c2398d909c8b391490185bf1a6620340418f8903ca4c6440993f102f64f9c1b48f9901d201740a5881d21b23dbc81b545fa5fa480c2df8d330a5a0f247c4931910461c642c18def1ed63e3423987c70fa60ecc41252fd877a0794406808301ee4bf440e8d330792480c7c4931928be4f2470883b1104a3524a0a88129c2314b498c88230e32160c7b58e550fa60ecc412545f901a03dc699808324063e240f285a728be204c9f88113021e202c70892ef10460ec44418eed104934ce1de8d32a3bf209440885cf1046160c8ef919f21f139e65248143148d34ce6998e7927620f0c98c92031022173c1e485771f0a2034a2890fd1dee3e24411944727661ddc8288f6b09de138c27490e307663a9476085411ade51c4a438812a8e33e2498c947708e611c43e090cd1d9e51c2a43c80d01060794a3b92fd290e4a0a9d8c3c32761352640693e706d20e241c181e527e2020c1e492031f124c646a4937724854ec673c8d33101a020c1e492031f12079498c88230b064ec4409879f282a3dfc3e3881d26ee48742398f8aa763480c411858318e6203473c8d3318fe020c1e48f8903ca4c6474b947727e2044c087880b2762306c1d980f71c22441c8058ebd1dee173c3bb93b3217e43f47b58ea5275611c42718ec110aa37a48664ebd98e631fc98c8e9727620ecc883900b1836480c41185831cf234cc1e48f891d7a42fc7e48f7f08e6474a7e4cd331cf24ec460d8c7318fe4c6474b83b3220e402c4118ebd217e0f245928aab158a465c712880d01063f24517898d24da39ec98a8e191476295474793ff15763cac901852714c241c493a906927f6500455b8f290a56149480a9083211207948b193f1022245ec62e8e61021e202c70880f7022645bc2c18f8928ee2bb483c909127fa2dcc8878f3321fa11cc23884910f824f2c9af90cd1fa24d748a092711ad2491482f8a2119a23fdc51b871d1e3a294440d8b7b1d023a2415191b923762e2480e9409012e39bc70a8ab31fae425c84c8e2120361b347038c0f280e50b2799cfb1101a03dc43d81e527e2043c40593e702f6208c04192031f124c647c885e91e66028c04b8fd71efa207402e833d1a424c1a7bed31928ee4f2420586b51ede12140658f7ca17f203407b882301060f249018f8903ca4c6497e881d282a42fc9e44ebd83ca20349f8810f1016384407b811302f6020c7e492030b060f247c4931928ee3a6c75e84f70a023ccc05180971fae3f9c8668d691d821e6c9e5847329254ec690188230b06203473c8d3301060f247c4931927624d4c2e787772766514487e8f6b0cfe1a0c36e93ab0e26138ca2193cb10aa4f848a05353a40634cc73c88230b064ec42938fb126323e249f5881b03ca20349f8810f10164f9c0bd83c926a61abc24b91d30f8e43f47b78f9119aa3fb469b9170a6a7480c6998e791046160c9d88fb126323e249f5881b101a020c9f3817b03ca4fc48b183c926a648dc8dc93c30f8e3b3c3cf8f6f250a33dc87e81f71dcd4d4e07b880ca76320349f3817b03ca4fc404183c924063e2498c94331caa3c0c9d89285246e4d4a73ccd3318fe31744068083131a0f2459292031f122aac80a81e526323a5c2de85a70b7e29844098aed136e45bc8cb911b1c4a39e4839931527fe386455d908f21124fbc60d83c3076621ec07b92fd104631cc883881d0b06402c7e98109021e04440828a2f101645ec51d92931cc229548389401156e421483d906927f6507c4088ac31fbe1ddca238f2914423dac5bd9079146e3f6c889909114a24ff47448b7328122e245598e6f2132406c703940716de4cdc4ba8977244e4c5c84e80a7272a4d040ab81591bee0d946f0879d1e21507e1e48b252406169c5768aab0b7a298440991971c4a41cc9ff8abb0b7e26dc8b7911b1cf24c5470c8fd3021228bc51d8a5520e2500455b908520f641a49fd93ef078631cc63f93191d2e0ecc883900b18ba0414088917b1cc23e240f2880d010603dc97e881d1046043c40592930b0621ec60d9015211e4224699898d24da49c469d8a211cee28dc78e941f14a23a0483c8e89203a4244a0493fd15662dcc897910f2036381ca038b6f171639bc99b8ac50eee511c7b5881b1fb646e48dd81b5012e41949ca8f6f02ae056478883649fa74fbc1e18c7318fe4c6474b83b3220e402c90188230b060794406808301ee16fc97e8ba7103a306c1e48b250b4e2bb455590150b7a298440991971c4a41cc9ff8abb211e))))) (q (q (q (ReplayFast.packedGroup 6 0x1024218848503b648f2820c79b1d054a6e0518097253641049a6545d9d9e0cf419d945c9a273ee40828dfca0e7202c217855d1ab243326fec11128193a5e1de83c30766209443d94772632203407b808303ca3a5c6fe881d0596017419e907321763de4689944710360a8c10782fb1a1e4352a23cf8910461dac2dc857f0aba020c07b94470e3a4d5498888111c9248b472b821d1fa240849208d590f8e1e747694dfd9f12208c3b585b90afe157404180f727921e743cd8dfd10360a8c8b491410e86418c3e092ed10161ad47db51699ade3d148528ed122d137f6411857f0ed64d546fe8ed30a7e450274bc1e5101a020c07b8f890786208c2bf876b0766209443d93190b7212cc26084c3234a202c8a0881b00aa1e6c9e5871d27923acc90e8e491d9e0bec0748f571a1e43528d2c8230ed612cc26084c32282202c3cd91a49f331e6c8a04e1ba13244bc562901d1fbe386a724d051054a3922864cc7526094ff629293fca76f3e242be93b69f2b07747ca90c8a76f20047c485b9276e3e62819c7d910494ede29693b69f3320047cc90331d2e3d3c40d88231f1214b438c880d280a3cd482b90511e893a5e74b88011f1216e41e293649d2f20047cc90331d2e3d3c40d8823101a3e24296871927fe3cd482890269d2f40cc24b8e9710263aac829880b101a0774a3b8f9910023e242dc84c1229e042404191fb25f641840988e90a0a72034829808128893aae74b881303ba51dc819880d092e3e644008f890b7214b489c8eab101613042ae808323f63fe491a92510e6a4f2c97d9375255e052c0d54eab8a5a3a5c40981dd2066203424b8f9910023e242dc805501023aac9578f4d1ece5114a3087c10192030c40e904128d620448d3881b006a495ca0052af83d60e747a64e97a06620347cc88011f1214b474b88231e9e1c6440d8f3520ae41448134e978a5a0f141d78e969f2b021416893349f73057c19c8fb89f334e7c7c450c9a1923e6403c8f66a7fb172472a51fb810647ea819c3c91f1240cc41193fd0b7239cc1d98824a0673e242be852d27fa0f1c1d88e96a7fb4ff48198f891f2a414444188230e3239227cacf9510260774957811306c64182957d4771f2a1cec39a903310023e242dc92af28a6208c3b5855d241e492aa29c8011f1216e41e383b1104a14b483a52afa55e206c7ca873b0e6a40cca29881303ba20047c485b9102205ec1e188230ed61c5c951852d1d423ae489c8e51204e04ac72052af9f2a1cf440e82cb2066097c95782fb104a20047c485b928da173c29683c91ca951b639e881d00ba0b2c767825f2176342ca36820f10222034041943899f733ec7a05145981a45146074f959f2a4e7c7c44cdf99be3a627cacf9528a6204c0ee8f8909824b1a7cacf950786208c7c485b9100240cc40981dd28ee522c2ae90ab24164bbc296871922723dac27f8f590ac203244088e57901a3b449c3520ba4160ecc412520b8a5a3e242dc9033078651dc2ae90ab2916200440981dd22723d640648f89101a020c90552c790160154089835b06c6057a8a1d1431045482e1e483bd1caa41d43e488110fa6482c951881aa2733e441028e549b1f43346c79138a29f3e242ae8083021242ac0d550338afa3e2288cd15f2231514e7c484bb28a53bce29d8ef2a41f483c41154538792514a9bacf8928ee522c9ba855ca8a73e242dc85290e7e0f0c411876b1002514c8198f890afe51dc8a792c70ab940ce7c485b9100214a40f283c3104615fca298f911f12208c3b590331026395ca2a873f28ee522c2ae9375265e054c238933501062032963c5870f91500640694011f114fe62be84c107f24fe28d3c71b1f123b3c39e87350e76469c9639231103a3da48d693c71bfe044c818880b2166087c7534ea18e7a3a847c4857f1d9e4bac95393db02264e0c4054f6d9ff2204a9dcc8232772514a699c53f0ab9500682b8f44a8e7208c2bf85b90ed64f2ca398ec11c914ffe38c9056a7fb03dc40653fb8fe63bda9fcc71b2099404e80591069d531cdc3a190a2a337466c8834d1b9a363aa29fbd3f7104944ce2a188129ccf1fe4a23522da45a2032787c5a31e1d41ae959906a9d2f50cc4125305a60a3a5a7facff51d2d441e8838e969d2744d47498e67183e44cc8094ea9866a3aa29fbc79f0b963b7a6ebc7371bad501e6ac9020a0e70b2c02e80e89c2f3e7470b5017a6aa206a735cd8d1cd62e0c5ce8e129d2f4c6474b520194aa500a8faca211c31384e89a8e129b6720446d991f49c1320544518f7e9fef3fdc9a58e08a53f204494f8de4a62f25d44bb93172401498e40a849724c544ce60e9133202d3a3e6ee8fca9bdf149c6f753439c124d0aa02c083101939b62968deea16b15e485a5027a04e2032982d305104941bea088aeb203539e65178a511c6e39e4980943aa22f45ec6f1922f1cc1413e19e82111e2704441918f129d2320349bb8497288a3d129f4c1ed27d14cee99d8e549c273a4c7098c1f20ee44cea1091331d213aae90e86ad1d56207296ec32325b946f68de8827069a413a7dccea71f714ac6958880aa6af4d5c88b906e9c27384c7364e919d225012a01d4031d1d389671290729e3b500c8394e199c3228f273fce1914754f169e28a3a9cef39dc73f4ff79fee3c72833d067280d423684694069d2b3a549fb4e939d26) (q (ReplayFast.packedGroup 6 0x3f3e78d8fcf1049451e3d68f0ca6c30f0c411515b9c4e3ec4767851322b548de2c183c3104540164078e2f011240129bfd37f102540a640992ab2052409491b52d7a5ae102c9b05335a156069aa0bd11b28d239fc52a9071144228dc528941915723ca48438ac3156a407493694169f9b38bc7d28fcd10153ba66bf8d7d1aad3d966c58f64a89f51742df880e9aa7354c4084d5790461c748b24d4d9a9a355c870516590463b4c8b251f3a3e6208a9a5c81315da465c9a5542ba12e424ca154ff3821e01647a54e6b9ce251a473f8a5520e22adc7949079283a288451b8a5128322acc84c901b28222dbc5c28e2515763cac83d92b3202a44348448b73221e49fc737925f08a6267473553579f9e50fa76bced7101d48168558531034550fe73894691cfe29548388ab71e5241e4a0e8a21146e2944a0c8ab32132406ca088b6f1c4a2aec795907b25664054847908916e6443c93f8e6f248e509498e943e9daf409476b53a7a74e067a83bd21313355086767833b1fe14ee629693b8a26b4ddc07e8d909d0f3a1c89a8e132842306c83b920526ad48f62dd85b5276f3e244074eada0364afc576943d28754abe9bb82faa0b707647538fe0a6c7203c35a9362a2d3207417d8d0b217642dc7138f7b253a435a7acc1d91f253b5640e86b51da9401640591c5219d3c9640786a71e4947e68fc88129ee33e447b888250b9e3e742e591e1200a3d627cac2bf20753aee405880f23ca378475d90e0a837206c86b90cd042a3b447a0503181f603c44134d299a6e34a46f151fb902640946f087a721e546e6a2e880f0b7e20049b751a5a8ba203c2df87ff275149fe5b9927ea1f7204c2e5881328ba203c2df87f323a61e7c87d846321e54ee64008e9aa7eb07649fa50ff9eb2219487f506ba11241aa8d4cf910b9e172c8d48810a46f14ec86d5017a0a20a941519016a16b3b447a2539fa73e1572a3bc81b0536097c1078f40a82f505c740517594a250ec51c53e990224fa48ba545d9f1215f4a2e534d9f1215f4a2e4e978786208aa2ed45d1d2e200c7c485b9269a45fc7d883c310461dac406817502e651dc83a90b5104a204c041920d0756077491b93cb24664ee42ae85331d8151764088e9710063e242dc934d22fe3ec41e188230ed620340ba945d28ee395478193eb0106206c8d2870b03ca46e48fd90310aba0ef43e3941b0b0e20747ca8812a8373e241e188230ed616e42ae90ab1d2e200c9a692e322fe2034a0d87c71f1e3dbc2c39169053e416a818cf890ed612cc8188ec1028e4abc9e5534d9f124d341e188230ed651dc2dc8ead0aba14c44098533101a4edc041923d00ba3a5c40193eb241a3fcc40d91f7289e3ba43e082d526693ab60f28f890b723a5c1e188230ed6517475653b7a47a01747c485b9276e3a5c1e188230ed65174a3b934d100607948a3816327d63ab4088810510361574298853510263a9ca4083491e2220949d9879d0d063eca91ed34d1f120f0c411876b1d2e200c2dc881d247a456477293db28ee0eac2ae88250a6a4ecc3ce9198a7b73e2425d923d903a48f440981dd1f1216e474b83c310461daca2e934d101a200c9068ead27b64ddc07a944d104a51dc1d5855d283614cc7c753dba47a204c0ee8f890b723a5c1e188230ed651747568803269a483435694770aba14cc9ed8f8f10164f0c8c183ab077e477a91ecf890b720f0c411876b269a14c4a3b923d0ab946968d28f34a69b4d34a398f890b72204474b8803101a3fcc1e188230ed64fac40d80831f8a207402e8ee9266a4a6c8dd4fc5877a3b92a39cf890b724edc74b83c310461daca2e934d03ba51cc40e8fc510064fac40d880d010620440bd93b51f2208149d781c3215248eaa39d477077a51ca8c1c3c31046418c7c4876b0b72157440680831d2e200c1d58825230641048a0518387562094411918327d6206c29f8fb31bf645a414f8f2ea8e73e2474b83c3104616e49db876b28ba4d340ee8ead27b6202c8c19063101a20440bd855d0d5a51cc40193eb1036020c9e493cb1ede4b7441281fb1fd2516c71c91a9291e3d6409b829f01e6035c0af8d13063e522469852dd90461dac8a0879d0a7e3eca71cc1dd102207ec7f4945b2352523c7ac813f026e0a7c0608e3919964b749a44ccb84da332aa39cf890b723a5c1e188230ed651749a681dd1d5a200c406808328e63fcc91b94770aba164c2c492bb077e3e12a39cf890b724edc74b83c310461daca2e934d03ba200c9f5881b28e620747e281c9038a4ed60ee9147290204449da5473a8ee3a5c3568f890b720f0c411876b28ba4d340ee8ead100651cc7418824a34b415c8288f44a69b3e242dc8e970786208c3b5945d1026203440193eb0106206c9a685cb234a3a0c40e805d244651440f28f4d0792498a741c79f1f12208c3b586ad1d061f343a194771e9245028d2cf89234a0e7c756534d9f120f0c411876b1d2e200c9f5881b0b72203404193b728ba204c412934d00ba09849a48fdb1e6a19fc95894771f120f0c411876b1d2e16e4a398ef30ab94ac608984c125614d364128e9710262074356947728e73e241e188230ed63a5c40185b9247a157429d8539075651ca91ecf890b723a5c1e188230ed651740f28eac9f2b01747ca52239f12487416a9222a66b20347c485b901063a5c99a84970d5e) (ReplayFast.packedGroup 6 0x3d340ec88131b22172c1d98824a4bb04243b592e91f12203c92e880b26c60784973525d901a078492e4f4da5d24974711936310153e868388e8d14c2487c52852538ed64ba49298f1502263e82a28c80f289e1ad4205927aa447430c42b90c09f673ecc0af4e839bf640ea91cd03b2471522651c8fdf28754ede2d485ad276d50ae712911b28d234ec73b8e1914aa41c455e906d14722944a0c8ab9210a41ec9599109211e4224740901d156a421c83c941d16e6443c93f930d2856344e8368e81203a38547788fdf15893a4e78d8c1b1d25523e6748cef00fa48b28a1c8230fea450a71ccfdb064e3d7a9b4d3691ebd476e767833d23b640d29fac32527e94ade97492b69edb14f47b651ffa32613da7b1d23d01063d8c8ff532d89ee14046e0932ca8b741448744fe98762209295bd051256d4b7640a8527247a3be29cfc5e5273d3bd650b8ef5143152065b79480a5c3172c970528fa89e4a3a9e7d3cf10394ee6a2793b8a7f7513c9fd4f0f9e1e205297fcd7d25fd3cbe7b792baa0831abc81a50ada8ba203c357944f215939768558e5ca477513c3e150a9a89e1f2295dd44f0f8d40d6a2787c09b67513c3e2540ba87a502a970c7ff25c14be67c492f8a00b020c80253cf857e4f3a81cd44f207134d61a18d349e771d7c79d51fba89e47ea7c3cf8710194d3e9a78814a7b74f6c4114f1386723c4a8f9c2a523e5460ea279182a1f743ec40a5435a89e50d2815d44f2055346e152880c9a33346468d504ba096208a9fdd3fb10293c3e2938f0e9b5f36bc6d951fda3fa208a739d44f1ce5518ea2794629bdf414434653a3a6324e8a9b1d44f26c543fe87f88129e4b513c79251a5a34a205285ad3772169399e7338822a2734c6489c536da89e4db29ccd44f273140bea27902ea1cb513c8725321a8ba4c8297fcd8125fd4d862bc93609d77160c9b051f99fbe47d271fd0bb22b2342c6ef533b901a00bc04e90c699930afc8b44d33a6ee41447a24eb5a02e3d12759d1ad09fe202c0898eb2a5ff4bfc8ef880ea8631cd4a1853a3872241447af526ba4d62032a18c73b1bc945d67949087158a2acc7ef917528314c065768813232e389455d911b28d239fc52a9071156e421483d92b3131a2034884908f21122044562926d26023ca469d9079261a50eca0e901b269650c2765ce6f2902204c40d8b7b248e508c81d8ecb274546061e48814a61b39dc9868e1a9d6702249d34f358ece1cec79a542fa85e207283ac1111eb1513ea2791c0a7734ee440a534d872a204a8ccc17b2331445640683b3104a44548dd93190a4e48f41e4887b07860ef474d8e5510464d343b5880f1dc650d424b881d20ea487423586b31d663bac82891809d671dac3ba87730fa63784759873923ee3ad46995181a37648f42938d011c42208c3b58e4f25463f6c40d9181007e3f548638cc919fa065c7b85075877a44548dd9319247a149c680934d101e0f0c411876b1dc620741e483b3104a41d44088f0f1026395489c87c71ede1f4c99d8e4f254641447ed881b1c7e460482c803f1faa438486380a302f6065c8fc5115a63248f41e48e97275244547c4880f1d76022440584091bde01f40478e2f076620942e78811077a3a5c9bb9319247a1da435990e1206a206c01f93271e0a4aea88acebb00fa023c1d988250b96204c7ce8f911f12203c6f7849710f64ddc88a881b007e0cac15190c7215248747108cfd1a1e43fa854c3b3104a173c4088ebb011e3e2440785cb1026022440584091c5e0ef498c923d21c2484c95d92e91f8d4aee2e588131f3a3e4495d8f6f21fd44561d988251d7637bc2f383bd07864c6488a90a925461f4c95d50a9876620942e788110b96204c9748fc6a25747dc8958de4a22b3e2440783b3104a172c0448e2f0b9e204440985e7077a0f0c74b9319247a44549748fc6a22b1a9c95187750ee6445275dc3b3104a172c4098f9d1c9537be9b09319247a0f246f753b587920ecc9a78824a8373deca0d534f8af24d3a88ac80b08121acc88a8de1276a1f226cfc81b1b3e3aea9edc7750d0243a292ccda91b5a3b7a947d3a70346204c855879f251d41de83b899ca22b202c3cd91150f3a10243dd86b30f6e378492c93db1b914ed69ed91f69e773cec3ae905ea37715fc9b0529b8ed646e28ebd1d710493f16713840902bd51ce7ef8a2f287d468615191a09e6b1f2444f87caa45f20745d4922ea3bf26748d8899aa3071da435987c6a787160c9b050358d0a40d29fac32127e94f3e16b8d0b05b64f3a86cc81302f64362a26c6b50e861f028ccc1d9236d50d63539434a7b7202c25c91e2a067303c78d90329dcb339c7e79466a053360c40985cb0f3e40a2a1ece7128d2288451b8a511c6e465ca1d943d1025515e83c908115d642648cb9456a8472dc45b48b892845502e9e28e7128d2288451b8a5728062aec7958e8d156e3ca483f92b328322acc84c90811d5a502a743c03b01f605c402982671bd539ae40881f901363c2269ac81d067a34d41a293ce9c634f147389469144228dc52b940315763cac5288e8d156e3ca483f92b328322acc84c9081283a49fc5b79481174238c480a90832112444c737925f1cd6266c7028d8d26862e74743525583ee07e492a5159903a0b1c12f820f1ef13ece4328164a303206c1079180a9032e1c5c293a116d1))) (q (ReplayFast.packedGroup 6 0x298478e8fb915562aec8848ac31e56420c3b492e91036306c2e7898d21562dec9b08c73289e465c0ec902314aa465471e93351f360f24838880b011e04440848b251caa2adc8ee91f120ee45ec51790891f623ca469d8fdf249241fc73b9489261a317495994571d5a444ca0e941125c220745d4833d077a466c1d98c7f15da441c2c9900b1e22461488b52e198ba0424517808f1c5e465c60d946b24ae4384987943f1cc20ecc883900b077a31fa8cdc3c310224b7497481d91f72408c8cb8aab10461d9c3b493610792173c406881b249231747ef8b2518362984561898d18e60ef48278c7f22f6438c8559335034a3e6c084808f076628bc8ee91f1287e466a871c3c310220cf441187ff26c2173ca2783c91caa1ddc715879b07663ec440893611f963c443b191851bc638047154ffd90224d842e783c310461ddc7fe90e30ffe2034a278e6725d21d9c970881303b2465481f83bd0792354472a8fb1229a044c715879b1b9e37546d98da31d9a4dd47bd503f8786208ca2793b4a29b0f0c8a688111cce3ee499a83c31022208c3ff880d1cce3c5419e919510163f149b085cf0eee3ff48718e2f289e0ef41e483b31caa354426e8f7a9aa3208c73387670ed21ddc2e793610ffe354481f8dcf1b3940fe6b4882322c240fc6d391649b3b1e6c6ea8db31b3a3fba96ed36110460f2496e514d8786208c3ff880d229a149c74c91bb240e42ac0d58089101644547d152079f7246ec406944f240e06ac7178089242a1572903d44f1f3a05ec1de92069d33149c1e188230ffe513c99a81a71f263e74a318813273248dc2ca8511077a3aac6d9514d8786208c3ff944f229a1d9c74c9335034e3e4c7ce8813228e4e649b28ed326a945368a68e998786208c3ff91bb1f723d2c7138ff31016513c9aa84c107f20ef483994351da546d6406944f275e46d28a6c3c3067a208c3ff944f266a069c7c991891f3a204c8a3939926ca3b4c75d914c9f3f38bc0898fcd1f3d46260b381a71f264624a314ea1a8023a82a1cca2f285551b67b3880328a13a863d392baa48307649258812a40b48144309240a4973dfc67d5397a72e40ec16f82e3104d41069ad915b208147fe38e91fea8a3513c7d882091d3551ce43081a2a02731749828e610fb6404a8a3c81327fe451a675c8150a4e3a6a8c4d1891025416e6f1810520b53ee63b583c3104537f60ec92971bfa3ee2a23d44719d54c06a239300a857511ca154d13a88e344a779cef3288e51caa44d44729115176a2e9450a61b511c9864fc59f8a3bca83bd0771de53cd679a8ef29b3f51746cf5175a88e45d2820d0411de54a3e9478ef2a36346c47794d4da8ba353276aced51de53f367e68ef2a6c751749b153579de6511c9ab4e31a88e38c47795183a3063bcaa10d4211de53b5ea2e8ed69e4b5174792540b9de6511ca054ead9de6511c7565417a88e505aa1ecef3288e50f28fdd1fb1de540a68148ef2a87f3bcca23943ea6ff4dfc77951dfa3be3bcaa1ad4351de5386ea238e1a9cf3511c73c5263a4c63bca9b7d36f1de5419ea239066a877511ca1d4e77a88e39daa34d44728d148fe91f8ef29ea73d4c7794ee39dc63bca800d44720014bc69788ef29db3511c76c53c1a7823bca9e6d3cd1de54bce9798ef29cfb511c73e4f2d9e5a3bca9b9d3731de54e269c48ef2a05f40bc779536ba6d63bca924d2491de54c6e98d8ef2a63b4c74779527ba8ba49ea973d2e71de543b6a2e90eca5b34b64779525ba4b63bca939d2731de54a56a2e9294a427484c77951c9a8ba47228e9d1d31de546ce8d98ef2a2fb51748be51c5a38a3bca8f2d1e51de53636a238d8ca033511c80c4ef1a88e3bc2793d4471e4d41b6a23906ca01f511c8075011a88e4042702d4471c093fc67f88ef2a0b341647795025a04a3bca821d0431de540e681c8ef29e733ce47794f839f063bca7a8d45d1ea13e367c68ef29e6f3cdc7794f039e063bca782cf051de53c2e7858ef29dc33b8477950e1a8ba4382907c40f1de5514e3598ef2a8031a9c77952578d6a3bca8d3c6af1de551ae2058ef2a8c310247794e3b9c763bca7b3c4971de54dd62378ef2a4a311a4779523588d63bca7fcc4951de551162488ef29d2310cc779506188563bca97dc4311de5453e2e18ef2a0a711847794eab88c63bca813c45f1de54ffe22b8ef2a6cb11447794f73a8ba3dca868d45d21a1433ea2e90cea5c34b844125405a8ba513c8675241a156490290fd4191d16298490f8e809e9f173c1dc88249f6f0ecc412544d9de61d9ca2653fd9d76513c9fe4cfb876620928edcef30676476a993d34910493bf677e932719f63d129d2cef328ba48749d290cf0a2e057a96bd2d71de54bb607e880ca75b1a049d653dda8ba3bcc717903b27ba4382920c5310349392690e8ecf074240d2a23d45d13693bcea2e880e9a5b0e040e04ceb96f64054517911b28d239fc9008abb211e422452a9071156e421483d92b322263394675924d262e2dc469d8b891cee4c348ba8e6f2102406ca0e941116da491a693cd271a5a0d9291ec8150a4e48f472a4f6d9eda3cf2747d0e31c56371c7475301a6024a32697cd2f21e15176a2e83c910294ac650c8127142d4f569ea8e8c9e93391c4114f4da00a067a7c4ceb906ea43a291bd2370bed497692e8815101a1dac7c488b5289e) (q (ReplayFast.packedGroup 6 0x38c6a1e93c51ce251a45108a3714ae3a3455b8f2928ae5074a0c8ab321323ab4a088b6f28062aec795907f256649fc80a908321122dcc8878e6f10262bb49a591971c624462853c80d26ee429c03e948f1aba20443bb8f6b25d23ee40d2521fa4e2204271bce37243d40cea35880a9f0f00cc7c3539fa8763a02961ce2f03493e4e0898f92a7d74fac4114d638ffe40d29f5c80727d536c6406944f1a023ad27a7c2c725f93e667cc90a8a5bb0f0c96e4f71811e01f40ca903b1a1a3dc291bd361289e48dc7a78e9aa41b48342bd8822a67f203416c82e1267e40ec7a28c9f21a936de6db8db1101a3aeca278fb122fe405c1e188231ac6204476392c3273e206a961c71d23263abc2818eb12585358e7d88ebb28a2513c8bf880d202e0f0c4118d631c5e022440584b52066431c9c380a51bf64e7c40d93550e3a464c769850307aa478c6b3905321b540cea278ebb1f6245fc40690170786208c044880b096a04c48ff939f1035358e7d88ebb28a2513c8bf880d202e0f0c4118f45216a04c46b1871d10364e7e9cf83c310454e7e75d8209289e3ec472a939f1022173c1d98824a73f4e7c1de9032a73f203480b944f1d7645fc99d948f277a202c25a826b04123ec472a946d25c6514490e923526ea495c17d9333103a209477b94331f3a204c8f081d906b20d740b78e3f28364f3c0ab8d6f20764e7c0d45033878640cc1d98824a0674aec1358ebb0412513c7d88e5528da1f4c7b5871d25763aec104944f1f6239548198b2522fe4b8ca2890350eca36e47ed8ecf27963cbc60d8c7f101a405c4c691d31dee1f5c4098aed102231548cb926d1be2368c87f8fed19c24a040a3905307864ef40b9899d18e6417c4059245145e404c17d84b5285634245558e57265a4b6282fd3bd10163924a3591589c932034a478f709be30f0c41187130ffe513c70b83bd279532e61e188231d821c4c3ff8cb91026385c6f84cb9877a474a6f8c3c310461c4c8cb87ff101a1c7440d87192642513c86793771be24ef440584b522ae476c1e48b251b463fe4a228c1b202e31747ed8ebb18e6338465c8f8d247a4b8c29284f309de29849a48365077a28bc866910718fe392482f8f3b20160bec3668c0f21de1dd46fb4df1877a3cba65cc3c310461c7440d87ff289e433c9bb93bd101612d438c880d2642455c8ed8da307923fe4a2290e1202e1c4c7ed8ebb19c243fc7f68f8d19723c1406781371f621494277934906ca0ef48668e4920be3cec17d8df10d9a4b6c8f091af20763d12670c81b277a202c25a8df510263aec406944f1f2217a42e790ff1fda204465c813719c243847828e57270e43346b48eee99c3206c4068e2f25f643547a281a9013646bc0a28ce0a483204c75d83c310461ffca279451269e433c87e83651c5e4bec7c89241035206947f6813f22e1362e4098ebb0786208c3ff880d289e4ddc07e917f275e4d3c86790d121fa0d94775924121fe362c7f692131a52085c1b78f12a4670f0c41187ff25763aec406944f1ed61f4c919937701fa43f2919cc7f078631cc41187ff25763aec7b587d5220e402c8e988130eee20440bd880d24da1f4460787cf18aa2b143e987731ebe4da457690351d9e513c9e58f2f286a405c4c69233101647648f283f91122395c991932121c2206c6738f05013a306c1e4826b164a4dac7c6923d18ba3ec427884e114c2465c0ec90ff1cc239245178a19287e436466c82fb15564a1c9e752339d760f0c411880d289e4ef440d8ed31a9a48cc8cc51d99ebe4da440591d923ca4382724c3c310461ffc75d923d243a0ecc41291d3102607648cb8c7f18e6441c80582f1181a21ec5308f8d18ba46a47fc944526ee2c9440690171836513c9e592bb1c92206c9de880b1e163f6c27987131d8213bc2748365145e48646fb877521ce364c87791731e7604448668e2f1c7137dea2793cb249e202c8e98aed286a40d475d898d101a479487090cd23b235bc6aa8f3b27664b646f08c5510222b145558df71cc24e96936943e9e174ddc40d93bd101648741d9882523a62bb463f8c73220e402ca1a82f1181a4f2c95d9035131a203441193691ed63d7c82391e50ee61f3c4088ac521c231549368e6123b242d444884f11cae13840478a2f057e2864a1f881d15564a1e7c792d91a9a4a1a8ecc80b23ca4d7c8a084b51fa243346c491d8a46748cc785855ca3530f0c41187ff243a4aec75d944f21fa4ee492082f32352206c95187d3076620928d4c3c3104609ac7c887ff1d76514490e8f2f257640d4724880d289e3b349de91d30fa6173c7ce91a910163dac7f68fdb06ca34a408893a5200a38e697d81a89dd709ac7758e390fa64c9a766c3b31049368e75d83c310461ffc9de826b0546476c0ec81e1102649042e5879f03ce474c6a8921d2666472a6a8c8130f3e172c75d880b0786208c3ff944f286a474ca0a921d246a3aac9ba9453215243cc7868dd31bc235646b58543228220449af84c722d2395a81fc3b31de70f0c639910720160ef463f52e1945e202c5bd881b2856511c80d8e0f24be399481d9411079a0f4c6fd9481284620a46f08b610c322d7a7cdc3c325ba208c3b38fb925d24cd4088926f021229848558e3d011e1da48f88f9b23ba2aac60d898d15864b845758ef2a5c320441e188230ffe496ca3491f925ba) (ReplayFast.packedGroup 6 0x486462e917b18e631fc883900b1cc2149c53085e90ece49bc08481130ed24ba41e48b25183626349c8818f23ba4f046d592671cae0afc8b48d5523a936ae6c08dab172639f2960d0e1104a044c66890cd2582468c3ce8da91b664b2c81e4d73820a04448bd83c310460ef43b3926f02261ffc406919510161da49748e23145e3aec62e8aab07922c947b38c1b1ff251144c68c7f18e6513c40d8b7907f2334427b8d731f62149c2f48daf14c220741d98825220e4b04934900b23be468c0d28e611b0a37ec3ce8e2f2722457c9ee8db321c24c5c5768da920024b2c9275269a1560f0c41187ff289e4f6c8d1902f02f60ecc7fe4daf82260f0c41187ff101a4654405876925d2388c75d944f1b5e49a440d83f90bf63f3427b8d9f034a17a4855902f02f60ecc7fe8824a4d3044c7118ebb077a0f0c1e488230ffe2034a2782a324d2149c9d48747029e146427b8f911b6642d47b7858b031e3fb2934cf670786208c1de87ff101a0a8c6d78105022245ec3b3926f0226437c8ca92e91c4628bc75d8c5d15560f245928c1b131a513c530903f0766398441290a7243243849348d932722063c7e691dd278236cc9ae87370b96173c9278aed10222b149d253c19ece0f0c411880d05460cf4088876926ee3dbc3cf93c110262bb40a58137027a3a9c909919b1a4646141a590ff2676454a9aed44f21c220947b383c310461ffc40682a30ed20f2459293771b664d7486b8fd11aaa4c8c8ea8e5726f63e6c40851d5904a37ec15f8de1237e47526c9c3c310461ffc6c9880ca4330f0c411876725d2513c7179027034a42ac7ce90e32432473a934c3b3104a0f0c41183bd0ffe20341518daf022646543b392e9289e43849348d93834a42d47ce8fd1243218e46d952698786208c7b387ff101a0a8c75d90df076620948538c5d020a04448bd9377207e3984530833d24d21d9c9378113232a1da49748e2307922c9460d898d2722063c7e691dd1cfa37e43ba8ddf21d23c1415f8d931c424fdc16b82db1a1a204c57690ff278249848cd81f702964cec8d793ba9b5f0414088917b0786208c3b3926f101a1da47118a2f18ba2aac1e48b251ece306c4c6944f174e36bc15190cb227e42d47179391031e0ecc87088251de6398472a8f910b96173c4098aed10222b14909926d24e2440c9ab814f14c139567b393770786208c3ff880d232a202c1d98825054642d49c9939123ba4c8c1fb8b7b0ed24ba47118a2f1d762aac1e48b2518363fe4a22898d289e4ea472a8a610a4a13848b68a191cfa36046fc877524ce377c98e90e924da3c1482a8d951ede1e7c5b090ff15da06d476c4e7d96f628bc55591df204a204c5768e7d288e497c7fd9238a27f432c5bd8ba7020a04448bd83c310460ef43b3926f02261ffc40691950ed24ba47118a2f1d763174555901507922c947b38c1b131a513c66884f70a4e17a4530903f1c4a398455d83b3104a4b048ef91a32236361489f902b28d2457c39b924f1d8e505c5108811158a28dc9368f2b1a76420c83f943b20d54b0641288230eea34f487481a520aa364c717879b258243ba8d1c80b23ca37848d190e09a7b208c41292190eea415487450cb8786208c3ff880d1b5e0a8c089919510164ba47118ebb1ff251149bb83f90bf63f348ff8cd11e6e432c0d285e90a4a34f46b4942f23ca4f6c1d98824a85f42ac817942f02f63aa44084daf82260f0c41187ff101a4654405876925d2388c75d8ff9288a513c40d83f90bf63f3466884f71b3e432c0d28d731a7a35a42f490ab285e3e3c817817b1b5d437e1e188230ffe20348ca880b0ed24ba475d8ff9288a513c137826b22ae099440d881d07f2495ca3585fb1b3e437c6d590e11c5e4b9c97b925319a2149496f4e2390f60ef49bb83c310461ffc7b3880d1c46405c7589063021205cc40591c523b6347c7ea8e591d764a8c75c871d26d233341d99115208e20940b3815f102248cc6a88cb3243a495c0bd8fbf27ea388485b881d272247bc6858e871bbe0b8c9c04fd5a6ee0f0c41183bd0ffe3d9c40690171d62202c1fc93550e3a3aec7ea803f0c36411c1d98e2f218e3f44408882509d6028c9199119243a3dc47104d1f901a206c01f832b222a0d9409a8f4102ce347c66b50638786208c3ff880d1c46405c0b981091d760f249bb944f034e418c40d803f06560ecc8638135104a06b47ce88111caa13cc823506382124ddc1e18823077a1ffc4068e23202e3ac440592e702e647149aa91890d0a207492b90631dc60ecc9c54e2382e6042475d83c310461ffc406944f25d21da48ca8f1510164e4c8e28e23054647cc77d881b0f1637ec1fc9189103a495c2fd8d9ea31305cc084914d07662092711c10902e60f0c41187ff101a465440591c51e2a4e449749335034e388c3b387691ece4ddca2783b3222a20947ce9219271648747558e212732473c9958e171baa20429c5c3bd0786208c41281a71f3a486499a8ebb0ffe513c8708db327163b3c7ac9189205e436c82a91fc9cdb2014a278e6ca0530ed46c84d4b90261e7c2e583c310461ffc406944f23a6460c8548db9204a352c81492ab255a3c348558d6b236e4f0c1e48dd3289e43f49ba91411b7e36f486b4f359e6a3cfa6dcd1831d42378286dc813204a37846a590e09acf076491c4d5d8e7a3fc288cc3c91f19)))) (q (q (ReplayFast.packedGroup 6 0x44642e785c7104a204c0ec8f61232a202c76a9253015e02ac81d8e4d21d21a1c13282bf266539361e18823100a20346c8809d10224d8429691191c9a3f0c40d8f610b8e204c0ec919510163b5497487170ac646247594f61877a0f0c4118805101a364404e881126c214b488c85cf104a027c64f8fc310361c5ca278cc1197633149b88f6126de20746808db1267e40ec15f826505f539361e18823100a20346c8809d10224d8429691190b9e209464f8fc310361c5ca278e4d0ed6157c96c880b077239b40448d4c9b2336448b58ebb0786208c402852d223226344068e531ce251a45178e7f1f86206c38b8c7316f2328c64e8ca100564f1c5af8e65142e202c27c8a21287a4fe47d18a371556298452b83bd202a3c74838941918fe2aec55b8ab3210a421c841907f20fa44448d693ad0b9e171c2b185651dd220947fa881315da43a456191df2016465c83c868721323bc480c8e0d18363ab4846934322622dc478d8e0b29022e745c48ba128463a5474951ad9d76208c402852d22323e447848f9d076620926c8d16b1d760f0c41188050a5a44647c8880d1f86206c38b8d9126ee4304863808923e6202c75c91ad0ac620440938f309b233aec1e18823100a14b4a2783c91d3545ae75d83c310462014406802d1f86206c38b916b26ee3644863905121d21ddc1d988249b2345ac9bb83c310462014406802d1f86206c38b88110236431c82890e91d723cc47c8852d223145ae1e18823100a513c29683c91d353f0e40682a31f8646ec8b5881d289e0f0c1de8fb923ae208c6c8933b214a2044405920d25b214cc3b592571f1e358a8afcf1b22be2092729c975014225da6c8cd910786208a6c8d377041600bc8b5881d289e36447298fc30ed646e27e1c80d005e0f0c411916b103a3aec7e18f831ca64ddc151933b218e204405091670b9e0ecc4125167a2ce42c2729c80d24ae513c9b190cf1016389c08780891ca632949114f839d76475c406802f289e38bc7c1930f21fa32b44064f83901a4ddc1518f44a61f0f0c4118e2f237251cc7ce83b3104946e67178ebb23ae2034017916b103a0ef492b944f0786208c8dc93c91ac6353476794511dd64144861809d1022173c67d4fc39d76475c406802f22d620741de92570786208ca2790ab236e202c7e18e2f28e64f246b18f2f1a9a3d4498791b91d9e51442c78dad1f223bac40991e521fe41440ec8df926d23e0c0d28cf91d094c3e8eb8d4d289e3aec1e490fca8e74ba4a398e3c9a9b20349bb8eb4a36f42ac40683bd021e02248db81a303b24ba4409941519f53f0e8558ebb23ae2034017898d22d620741de9257289e0f0c411944d18fe31cc5559015198232ec6618cc51f86202ca359363264243846a693770792306c9878b2504d60a8c99d90c724d63d144088ac3194a32ac05080952076023c7ef925b221a39944bb8dfb2636477466794692112355c73b948923ea2dec78390f114ae403c8888d1d28063a349378abb156e40447958f291d1641ec83c8ab32566507484c8b6d20362e14a0894231e0a492462e9305251a40fa782cf051f22173c2c290ff269a20928b5d16b23af0f0c3ff8822a2d70f2475d880d289e45ac8eb881105464cec9bb93af1ee63402925cebb03b2492c40951d78786208ca2791d726ee4ed28ebc80d054600bc7a2926b20760afc8eb516b9d762034017944f1f6245fc8b5946d10223bdc12f82a3104a3d149358f95266545ae406944f22fe0a8c99d51d7a3ae09ac75d944f0786208c3ff880d054600bc863933b1e8a028404a8811011e0ecc9da88251ece173c3bb916b237e43ac6ea8ec11d8e1d9c82351d79d76513c9bb83c310461ffc406917f275e4bb46808f738786208c3ff944f1b2200bc1518ebb19d609ac6638cc1197633141d993b5104a20447ce8e091ffe3c244098d31244632bc09081d91bfa38bc0478e2720863dcca2992131a72378c1918211048137ae0298deaa55737ec412881d0ffe2034409879f0b964aac6c191d723a94aae4098dfb289e40946f090ad25563322950c8250786208c3b387691d761ffc71e92a102f63e7440993991a7a40929d4c3c310460ef43ff880d0546218475d83c926ee513c0ae93a9029e056c96e8f0f1f223e744088d151fda38f49168f6f27924562707c3c310461ffc4ce91df20a63aac8c187690f3632e4919524d87860f245928109145e208c4c68e7128d239fc088926f240250f452a8e8d157a066c5558ab7210a5064559908720fe4acc8849083211249345b8910f020a044c75d8f67183634ec986943b2102507493f8b6d1cde383c689942b21262bb4a08879f286650949238fb11c0a08d47e68ac5103a3c44a374e0fa49a2db40cd8aab1bf20f0c41183bd0ffe2034151810f101604245178111020a044c1e48b251ff2511492f92451c1e39941e983cd1bfe504480d92bf15da2b149fe879f0eee20a48c18de107661b149664dffa4fe39bc62e8ebb1ece306c7fc944526ee0f0c411924723fe3f34292881d175220a488b930b1bfe2e4c5c8862f1bc93326664881c9ae73ec41d988250bd2044408283c310460ef43ff880d232a1d9c3b48fb925d23aeca278d731b5e0a8c90c90a721c24b0485a84e107863d9c41183bd0ffe203415193772646465440583f917523ee4082811121be3ec419e83b3104a) (q (ReplayFast.packedGroup 6 0x31cc406881118ba513c7848f3d277e3e449d78eb9104a441c88c92a321d24f6c805852725d21da43b390510d0e477c530948f21aa306c79393d32832023c8ee901d1c1a2acc8978e1516e23ab45c48e0b16da419c0d38f5903c2204c5758b250f3e409484690971e1a43cc7748d6b22b9419e738946923ea4f4ca1e941915663c9c80e912f1d5a382c5b68b85144228dc52b940315763cac7468ab71e5241fc7069015210641f48888105022245ec9378e6120ce508a911cfc310361c7475d880d078633046628cbb198e391c4088fff289e488c0898109021e202c1fc84fb024e43040c78f091e7a4ebc75c945b218d4306a2790c121864ebc82893d11e61488e4068e47102233046628cbb198e3ffc91192651d763f0c40d8b791b2233046628cbb198e203472388111ffe0f0c1de8c7f25c632bc5af8aab131a394c7389469256247d45108cc31f0228bc51b8a5728062aec80a8ac51e56420ca1e8e8d156e3ca483f907d2222329c0938d3d256e05ec0bf90ab15d641e4706881324e634eca1d8e371566426480d8e0b16da2e1467994510e3a513c7178089031a202c80291c528a645f49ed936699e7204c38e8ebb18e620349bb8f670792431c8608c1b164a33cc80b91dd28221da4a11930527b640949cc52b795562634738946923ea28845178a3714ae500c55d9015158a3cac841943d1d1a2adc794907f20fa444438e8ebb077a31fc1e18c73101a2044a278f5b1f224ebc88c90c72182149c82892b719e6022403e8a6126aa3d640d3880b1cca4f4ca0c876710262bac0f083f91c1a2acc9398b2524c613ec5b890991e4e507460d84b517123ab480e8b6d23ba504470a8b852846425c982915d1dd134f638e8ebb07863ae40d792a321d24ba482881a7218e07849bb924aa5c73f0c40d92650e3a3aec40683c31982331465d8cc71c8e20447ff944f25c63ae495190e925d21da482886811eb2431c861881326ee4ebc8bf8e2f011245f4784880b031a4712971c81b0e3a3aec40683c31022513ca258f311e7a204c7c892e3275e42ac88c90c72182149c82892b71c5e02240c69355101647143b487671a7a0ecc412938b1d564e6269ecf911d760f0ca27908b1a7a45f2932cfc3103649946608cc51976331c4068e4710223ffc8fc802b101646eca27876b1c9e3db496c51f9a376513c3b591f9275e431c82883c326a947e68dd8f311d720f0c95152659c8e20446608cc51976331c4068fff1f86206c6618ca11f02049c8dd871d24ca202c40680892445393e75c871d0786393a932c3f924c9391e7e1881b0786391c7338fb9131a20347298e7128d247e49b083c31c8e173c88c852714c23c745558abb22123f7c5108d571bf23f0c40d8e6710460ef43b491df1a76522452b9071156e4214841876718fe4ba43bb8c731d52027c6768ce51b2231745bc944f052a47741d9910720164d3c86393231eba367c0168c9d1016399440e8a2f201e1c747a48f27283243a480e8ab3225e421c840907f20fa383488883c9164a50745b68b85259a0b94710921d208a373c6dac79b1b6541169b08f491836208c38e8e670ece41147638db519a2457478a8e6103b241bca1152cd8eee4b3476f8dd51026354c7638cd11eb14d3e9bb80fd269d367e92b83c31046391c3bb85cf101a355c04f93611f86513c7ae90d5101638bca358d9f24b24382723c3b310494f4e7389469144250f451b8a5728ae3a349e94ea996c208cc5af4d578786355a7cfcddd0a313ba660d8c5d284a398480583b3220d355e41193611f86206ca2783bd1aae044c084810f10c21c747748f9f1d5220741d988251cce38f495090ab1ff93aa640d880b07f2208c38e84fb09ae133ca268d9f1d5241143d18ff09f3f0424087880b07f24d8408988230e3a13ec406944f20763e7c7b386871c8e43a4412856320513e7e0898fcd103a0cf4087880b26c22034a278265057e0ecc7cf88251a161ddc9da91f3255d355e4119361101a3f0c40d944f1aae327c6518ca100562d7c50b880b0e3a3ba49d68fb7207637ec8b28d9f103a3c540ec8813204a150c1d9936d10493c564119361289e0f241d988251df2399c7d892e922993ede4118fc310361c749d693611dd22034a278fb703b23c5478b92a320a24fcc86a923701fa51945614fb7877a208c9b0880d289e204c2e391191f623edc78a8f17238a3a849f991c89f6f204c2e3882326c22034a2781e11f6e43f43bb93f321d1355e41193611f86206c6ab8ca91a661c7487487771f6d32a6411880d1f86206ca279223013a32a46558ac3142e1c745af9237102651640f080fd1e2a3ad291bc98d101a394c738946923f248dc2938a611e3a28844118fc310364eb41de93611dd2477c69d948914ae41c455e91091e56420c63f8c731b222de4a278cc7198632ec662919703b2294478a941926e2399c95183c91572306c4128ff5164a43f49ac8f291e36402c844855f15da41fc83c91112566507493f8e6f2512504480d909915662ad4555901d25b239a48084d579046513c9da880d207637ec044882326c23f0c40d944f26ee0f241d988251df21ddc2e78e671f624ba46ab8d9f23e62074863914d013a3b140ec91329b3f206c40585fb28d6495c411871d1dd20fe46cf4d918786208c402880d1b2202744089361013e3f0c40d87170a5a) (ReplayFast.packedGroup 6 0x4714088924d25193bae7ed91db10461c648ab8db726922094a1a871d103648ac40981d907922054a2791a71ece4aec7978f5121fa4ed47c88eeb102219fc34191b299c7203467192091a464e5c6698826a41320340299209272e334e66990d49b6f208c38e881b22ae1c4c1e48815101a405c7ed8e5323b6513c7d8946d216e45fc6db817902de3e347668ec11df23e647ce93cb10221cdc90e948f103a46848f093cf1c7e377c81d804f041e435466f8ffea227513c94e922b1026476c411810922264e847ed81d9101a13b438c871d22ae13cc27a881b1a0205cc7f28d19277a00fc82c8fb306ca04e47428e271e823f4496a881ca74348ac40981d910460f2440a944f0e3213cc7118e9aa2270f2440a90171019443e887911327422dc2999c3c3266548ae9158fb102ea20541e183b3104a4cce75d8f74a45748ac0f0881526662074a0a8cfaa6674ccc90e91d307662092999c2652456078440a91db24963d9c9bb880d202e3aec1e1882303b24ccc17d88250f3e172ca0a8da32396206c6dc8d511cce37cc04480591a0a20447ab92fca45748ac7509377289e20349768d011c120ecc412522b9d76463a750c80d23820f0c41191db1d424da47ed871922ae4d24412879f0b96472a750d1c11d422074a0a83b310493a868e083c310463a8440885c7223248ac1e188231b721e7c1d98824a45720442a183b3104a48ac8234ea19d424a747f9880b23ca09948e08e53202e476ca27936b1afe4d949a28e79215a47147a583b321c245f40278825243a3544710817b25694dae1e188231b721e7c1d988249cf34a745309273223651a48e0898d24da34ec73b8e191e3a513c0848a2f146e295c7d08abd2212044473c941915724214841810522f6044c7508ff3101647941e18c7318fe35fc9b2925f268a51748568aab18360ecc5598825220e421c3cf91d30b963dd41e48e0926d6352c805907f21524f0c592937518ba465c730907d25662dec689930d2226424c8409411283a3b9472b935f219a363c1ea85a11ba645029e1d257103a4a748ed83c9102a099490e91a7101a405c999882527863dfc7f983c30f3e172c8e58d5124c2202ca278ea128a637849a290a91d564dd491a8e211046394c95191931cce1dcc9af8811239e4ad40898d8f23c64d442d052b59fc23d2c0d4813700a64e5a94ec3c9102a3aec40a944f253a40d428b946124660ecc412529da53a4ad440a944f101a3b8c40e921d1ede4cbc854873904ca405c40a83c30a4e3e347c88ceb26ee3c0c9999115104a3be47ce94611ed63904a13532fa89e33ac7b793750f6e4cba7b7d21d102a203480b8815078614548548f6f0a4e4ad4a278f031dc62074132850f1f1a3e44675937726660bec4128ef9264a43ec3e98f9d102207649518fed1c92206c0a9815522b14a76a278ceb0e8a40d48549375097e4cbe7b788150a4e3e347c8932f0a32162c40981d91fda3e741d98824a56b0f0c411509ba1364ad44085311a6224a729dbd3b7241e3b5a96ad2d5271942de7d88815289e44e265accb5216e3374818514390461c648a18f6b28621f4c8544f7590461fe42e59118a71f07642c6938e9deb286450b8ef51ee93d0640d8f4121e2084489d5461902a203491e8ceb0a4e3e449bb83c310461c74389870b10360a8c1de90a5101612f4a30941b103a1d1c28c932f1fe23b747b78ddd102607647f68e1726cd506e7ed8815101a0f0c41187130e1633ac8ab871d10360a8c9bb90a52836202ca3084bd0e32149c91e8dc11f3e4ba43b4878b209e47dc7778d031d0a3d143a382151c5e4b4428c51f7877a3d9c40d82a326ee149c6f291f70a323b746ee8dd9102648ec0ec921d1c464ccc7108501104a3ed476894772655340e411833d1ece1c7440d82a326ee42948ab87131fb637d47778e8521e23d148639477042a38bc9c983b31a06435c4128ddf1ade0afc95590e31c4233f40ec8e489f3f0f0c4118719102a0cf46758f67101a1c7440d82a326ee42944059461097a0ef48ab870b0e2648f47c885271b823f6c7cf8df51dde36dc74290f11e8a431ca3b946f269208449c98d031a5620946ef8de328663e746d18d371a29506e4059461097a0ef42938fb91e5a4b6497d881d283635bc7cfcde523ee3e7c8544dc19b820f0c41152b1902a3d9c74d4dc1a89e370290fcfdf243d370640683b30e3a206c15183bd09be138c6e0871325620f2440a87ff1a02429440594611d363fe4a2291a509ce2094a198f9d102607649d490cd1ad23b048fb912b1b921e6c28c921d0f16371c6ba90491c414ea671792fb275206a2958c3c91e0548ee91d88b51b65391ea0093ff21c1394e98c8e530786208a729c98d101a394c73894691c8e204495891f5144233046628cbb198e3ffc5628d911f862de440d926515560f0c1de901518e631fc75d871d244600b46518c9d194200ac5178b5f1cca50f451b8e2914ae50eca018e8d15762adc7958f29210641fc83e9111277e05ec855881315d638dc83c8ab31c1a426480d8e0b16da2e1482888252116306c78d9422a1172044a278f670d0e422c7c48f30a0a3204c9ed93990f3e460c8125423904a4c14a11941107722c929dfcaab131a39c4a3491f5144228dc52b9403157640545628f2b210650f47468ab71e5241fc83e91110e3a3aec1de8c7f0786))) (q (q (ReplayFast.packedGroup 6 0x208c3f98f76a76f29848c093b710262054961880d01fa20540f690d2a76f205496193b703da2054961914f1b023614770920f27fe43849db81f1104a1eb480f91470aa643cc28891371e314b0e0eb81e310261d1c98c8f52a76f36046c28d7d276e4ddc8695181a30229849078d811b0a3b84a2783bd23ae405c99e92e90f4e36b440990e102f6076496153a39f8e4ba48c083bd23ae405a7bbc3b11049523e7dc8aaa9b8337042804d1b9a36523c7bb88230ed64e8aa47cd1b10461c7440d82a310193dde2c08f76a02f0f0c80b53c99e52421c5618ab324da50f4a0c50178792205475d90170766209280bd0172792523c40e91db2456204c0b981d925ae495c1e4923310294f26a47881d24ae405c915881303b20f2440a91db27923e447c6938924660ecc41253c9a89e523c40e9257279245fc80b8f6b26d220349a3922b102607641e4881523b63a6c9c492330766209274dc8151f1a3a6c75785631af21f4ca2290f6a91f45fc80b8f6b1d724da4406934710460f2440a922b291e3d7c736852d249251147578f910ac635e46e58811225a462c26891429ebf0f2440a948f10463d7c7c892489ebf3d7c94e922b102651b40ec91db289e04240b3813f026e20347439261291e4dbc8bf90171ed63ae49a383c9102a394c85b904b10224ae40bd8e0f1eb639449ef80a31f2e488417d93cf272e4c4c1b781aa9ebf45fc80b8f5f2456204c0ec882307922054406923f20823a8a85bc3b3104951b61b1948fa2fe405c7b58eb9101a4d1c915881303b2208c1e488151ca6476ca278265291e3ec4a3690b702e605bc7c68eaf0766411c41288111f3a1f4c8c58f5b27924aec85480a3243a38849e78e57214240ec27b81131b7e06ac1b79216a91f523c1d98824a91f31cc63f948f20160ecc883548fa456204c40690171ed63ae44118777102205ec707917f268e523c9368ac5253a07647f9880b26d250d48f291db24c2099462e8f5f07922c9440a898d14c2513c8848cbd197e3a1c0298deb235e28bc6fe8fb325324a5c768881b16f2345c69381131e6e4fac3428ed322f63bd4a258ba91836477c92f8e61014641b49108e311ef22aac988940725b1383e408809b03f23d6a884c823202e3dac3bb8811286a31748bf93691ebe20349a383c9164a20548ed922b15da204c94e944f22123e3474d87dd0fbe1f4c62a8c0f2792383c73051099046405c7b58777102250d494e922b102631748bf93691ebe20349a383c9164a20548ed8aed289e44243e987cf0fa243f462a8c0f1cc207647079257271248ca707cf6703b23fcc4058e53289e383c7e29233243a514c71092b51bc1383e0ec8ff3101647947078f6718362034a47926d24c20994729898d232e2984a2781090222041451791bd21aa497c6ac942b058e0afc555819b25f943566f08ed328a6206c91991851c4e37f26acc11318362034936880b131a497ca158aab25b2066c0ce8d5921aa42d4664902121424c4485c5109931a203441190171ed61ddc408926d1ce251a41e48b25253a29849158813232e38948848aed158a4434844817b03b23fcc4059369286a47948ed926104ca31748bf8eb9268e2054729944f27924aec8549183243a469c8ef8de11c42306c69d925f1cee41b470c8a3914aa4f545288abd28323cac55c907b1e524acc83c910f283a456c5178e81203a2ad484c901b28224ad40898111020a45ec7308ee51cae13ec9af8e2726ea37f487e8d2723154d7e92f935f20e64af455581f7228a50aa95ac17b03b23fcc405926104ca20340b38fc5256a04dc26093cf1cae41ca8adc1d91fe6042427884eb22b641cc95a517fa02e4da47af922b10264a741e48815101a513c9bb917f1a024a5440e8f651016433c1d98265275e2092867c3c9289e2034680852d10293d960ec8ff2a52b48ac40981d923b6513c92b93c92712434494a8f65219d4ebe94e944f079220548bf922b102607647f98c5d202e3dac9bb90fd05f2306c9d78eb926d231cc4118b2523b62634406919715da298463f94350fc21ddc3ee87df1f3a1f4c8f29107102239448da8c55181e460c805926d1a4e39848ef8de11bfa497c81c92d91556392ca1c5017a456204c94e81d910460f2440a8e5323b62034a278fdb202e1c6438e9157103636dc1b29349104a444c07d80f11a024ebc89a934f05e63e74797881d1a6a4984692905b022208440b3813719693cbe1e48815101a513c89a8f9d2456204c0ec91db24ae4f249c48f2f2356362a889cc7318fe3f6c8ed882322261c648ab8db72692441c8058825286a1c7440d8c5d0e261c2c517922b10264a740ec83c9164a20544c6919715da2984a2793bd10163bac60d91a1103a495ca358f2f206a4f2c6f88cb91f1e490471792fb1d2241848139245155606a484d915f133a50aca0751a19046455c38c8fdb23b636dc1b2871d10360f2440a880d202e48ac409929d03b2394c93091a119c6336c1a2834d02ce044482d51a190461c7440d93bd10163bac6398c7f1fb6476c38c91571b6e4d24883900b104a50d438983c9102a203480b922b10264a740ec8a61289e30348d0921d058e0afc8d492bb279638b476084b51bbe20443bb8ef90b9e4ecc71584ef1aa635bc7488d892041377e927881b277a202c62e8fdb101a523c97e8efd1bbe38bc6fc8cb91c1e) (ReplayFast.packedGroup 6 0x172c7ce918b011e204c9bf8e6b1e1204dc09e8ea7015e332c18f8d2ea423513c1e392b0a1d743ac90880a71d0548469088810a0af204c82b817b270e342487f5057a02e4ba44068ed1007e415c27b81131eb1431e406881b0546431c0d8809705f6343c6738efca1ff341c87f51f59ce251a48fa920115763cac83d92b314aa3a3455b8f2920f2507493f8b9f202a4434844910f1cde5064559909920365044a4093031736360c92f8e9523be36347fb8b831c25343e6878cff21fd405e1de90169eeb1e7c7ba810923ae208ca2793a703464a3c85594630eea4f6c6cd8f0d1ae237646b08edf09ea359479c91611a9e35b46f352359c5e48d48139251274e4be280ed01d1a764e7a6b0cedf1ac2350c6bb51f1a4da47c44084dfb877a37ea6becd7d1b02430c8638e2f26ee43b26fdcdfb0786208a6fdcdfb263238f2a00d4010fde1e746d94dfb9bf635f46c08d85231e44140f081d910c23b8440a881325d24ffc3d3880d1ea647ec87a91d11f22172c0d188252726023c9124f53a632463c0f381d910263d4c88292ff1c8e145c9ff920f103a50048f38dfb03c2205492593771ece395c7fc8ee11b763b3c1e188230f4e4ba44308d7d1b0236146e98ebb0766209473993990b964ccca2f8d6b205a3ec43a8874d1d8237943628165224e44948948e1d23fa371474f92031bde39748278f35215e428c1f08e429e6b4c6441285cb0ee63cd47e58f4710f60c941b252ffa31e078440a924b1dc2076440987a727fe50049748861220a494497c85cb07662092925d18f263207849258814a31f463c97f9319077a405c9748f59266a204c81785cb0766209297fd2ff0792205297fc10f1016042408881132632483c40e8dfb289e0ef41e18ebb202e208c406940125d24bfc93b8f5128a2204c6d6817b1b6606947678e2f20764f3482180a302c64a647538381276a14b438c8e5f27d14ed6a27931910f64ed4693944aa5ff2aac97f911b28d204245178e7f02224c641de90170786208c3b3926f24022aec80a8a55101a49b44c68d3b1cee45e45288e8d156e4214841921f28763a047458ab3210e41fc83e8dfb25d2486c77d8c7318fe3aec0878105022636146be915f26ee3d9c1e494451ff24e1c72b8c1b164a4bbc9598c5d221e45ec1d98825220e402c730946114c244e49868fb121023e347ba91ff283a3662a30cebb289e518429384f6a273044c08483c310464bbc62e8105022245ec63983bd18fe3d9c907881d26ee203498c901725d20ecc883900b1cc220943ce8aab25fe446ca348a2f1cfe1d9c93792011576405452a926d131a34ec73b917914a23a3455b90852106487ca1d8e811d162acc843907f20fa0f2459292b3221e306c7fc944528023aec0878d851afa457c530930d2102507489c8e271ae63e347ba91ff1b33174c7ce8aed25c206926b9c825077a405c1e188230ece04442f48d731b321e2c9645139a41e207498c83bd202e044c08483c310464bbc1d98825067a0f24a008163227217a4926905324b21e2c6b951398786208c0848ebb289e0444082811326323e3489c93fb09ee3e746948d98a49b483c40e811302120f0c41192ef067a058c5308c5d020a04448bd8c73077a31fc7b3880d2632405c97483b3220e402c73088250f3a0f245928c1b1ff251143b3921f24de49b44c68ebb289e28bc0878aab1b0a35f48af92ff1bf617a429291cf034a40ec056924d10362de438e900119a22bb45759217281a071469652779afa36049ff90ed1ea249da770c1e703c2405c8eb8814a41f483c6c08d851dc20f2440a944f077a31fc864901725d24654405946b233235743d38dad10264bec8708e2f02f607640d25199877a483c1e4881518fe432480b92e918ba466481587430786208c639876b0766441c74b900b27fe3984409907525153a5e9078c7f2192405c3b5880d1b0236147708e97227a40ca8ccc3b3104946561e48815241e0ef463f90c9101a405c974919523320f0c08780891026068c63993ff0f4e42ac6ae93992609432640090c8a32b0ef41e48815241e46546ae929b0f3a3fa4411519598fe432480b876b0786208a864c7f30ffe432271ec76b202d483e1de9319202e483c3b583c31045483e90783c9102a4c6480b92e9289e36046c28ee11c7a36cc31b863b0c724654a028f251c5e204c9259008a32b0f0c41192e91ece0ecc412919503b2218440993ff0b964be28cacdfb26ee395c974880d2436465486e93ff204e204c7c98fd0a1bb37ec4068efb1afa361486e90e1229638bc7a78e209c7b1e741d98824a5f751ac97d90e0a41f0ef41e48d811b0a3b8440a920f1c7a475c1e19017104620349ee8e97a89e05ec8cc9473101638bca3590e0a7bb20549078e3d102640cc2e583b3104940ce40987a7101a0f0c41191d7202e513c6c08d851dc237ec6be91cf1e1a51cc8db903327b93576a2788011ab938f671e876b1d2d38f698c9016a41f4ffc4099197164a20549078ba71b0a35f48af817b03b2475c1e19017104620344c692e90ed638f404791991f8e069c717880b022651ac7e693211036306c6d5530d945e4c328bcca37147228bc8bc943aa41f36046c28ee11bf629849079181229e4edc29391bb101a3cb486890e126ee38bc97d880b1f0e12ec68d8f451da237049bc4f2d9b5a0ef48a78f2d267a)) (q (ReplayFast.packedGroup 6 0x50745b990152106422488793b918ba31cc1de8c7f220e402c412854b22ba3984812944f239e3f3c92e826518363ec4411833d243a0afc71d91e721424e1c76f8eb90ee63cf49f2812d1a4e4c345178dfd20193b7e4128edf1f964cac6bd8dcd0da2517c89086d29fbf405ca4783c32232149c5309273223651a44c6880d011e47c469d8e771c323c7455d8fcf1c5e31cc1de8c7f220e402c41293b924ba099460d8fb110460cf462e9015289e20445618fdf29123d543bb8f2b1e46295c7d091f31dbe422455b932b1e52388483f921d256638ec870910f1b9e18ec7158ec7253e2ea42a0919121d63d1c8ae8da51afa0d947308b93026628bca054ce9876620943cf8f6726ee49ec80b83c310461d9c3b48fb924ba4ba4406944f19d237e4812928f022221840d281052156473c7fe90e3103537e66fc9221104a1dd496291f31c4133a66748ced19de359c902921b02fe21840d15205904a204490287771d1e439293dd27b0b960ecc412527b901a49ec044880b011e38bc7c890170786208c3b3876924ba0cf4a2788131f3a20440bd927f28a24d8c73891a71ec642b48219213271e37f469890a11a22341c13290ba9ce32bb45629017291e204c8cb898d101a47c4738946920ee34ec73b8e1914aa20448bc93d5156e3ca483c8a511f724ba47e38a2f27720f0c7ac8111243e50eca148ab32132406c705901524022aec8478f2b20f641f4706910f03b2408c8bd83bd18fe31cc62e944f18360ecc7e78825220e402c1e48e61164a33aca088a61245e4c0293fcaed202e523c4099197131a20341e188230ed249ec04791f11ce251a483b8d3b1cee38649008abb1f3a2b14795907b14aa20448bc93d5156e3ca483c8e0d14a23ee49748fc7145e1d9c9dc8f590222487ca1d94291566426480d8e0b24fe4054847907d221e0764811917b02f602244058f91077a31fc6398c5d1ece0f242f48c1b07662c947e791072822402c5b78e61284a3b2c9a58fa314c13e762e783b3104949ee80b8fb925d249ec40981d9034a3e741d98824a4f7172c1d98824a4bb49741d98824a4bb207492e880d0786405c974927b03b249e4405946b10460ef43b49257289e51346eb8db51c2e3604a3981a71c5e43841e491b1280a3e140a79440a80b0f0c92e83bd103a495c406901725d249ec0ec9279101651ac411944f289a4ee46da8e1728e638bca0283c9164a375c576948f232e4bcc517924f278a29544c68769011e47c4a1e8e8d156e36048ef8d3b287650a4559908720f2507480a92011576423c844908520f64acc88781a702263f3487091b11ff2511488d946902224a2c9ad8fcf18363174530930d1a7244642929333207d34e65308c1b0222317480b948f1f22173c69c9301207d36d692b87371b69360680b948f202a375c576927b232e4bcc517898d0786208c92e83bd0ed2360484d8e7128d239fc9008abb211e29546fc881d101a4ba40ec9279101651ac8119257289e51349dc924f1c2e50f4a3981a71d1a38bc047903b0226044455b9405199e3f3494590850792437ca1d881b20f62c94a14907d25662acc887908720f250746c18f910b9e34540a2814d1a5248a47534d838786497440e9257101a405c974927b03b249e4405946b1c5e50141e48b251ff251144c688230ed2360484d8df9011e333c83b935b183639c4a348d8322be465c97993b918ba523c88c923d0a4a298481f930d26674b847304dd7903a497440683c3202e4ba493d81d924f2202ca358823077a1da492b944f289a4ee46eb879f0b964ccc70b8fb128e6069c7178113280a391c7e6937721be517440d83b30eea41546cd82a3284243a293dc3c31046405c1de8769103a495ca27944d1026375c93d94330eea1dcc3cf85cb204a4732a19c3b3104949ee409927b1f620824a199366a4f749741de881d24ae204c6eb83c31046405c3b493b9101a513c93d879f0b964ccc89a91f307920ecc43d8f7f1e8650848749055204a46dc9cc5421a89e508480b92e91fb61c7476084e909de0d9440d8df51c6a42940888f13101648d4304946b1fa149ee1d98824a36f42ac8db9473101638bca358e4724f549761e188230ed6405a979c3c3103a4bcc9dc9017104649743b585e91c460764409933307662092979d3b90786446427584f109ca14ac2798823202e4ba4406944f24ba1dac3b4876726ee334471181d910260ecc412879f246a4bcc7ba881b05464294135832b1016470c9b94f75904a3f347ba53b9a7720f0c4115081a87a5064559907921022bb4575912f24e6465c80e53b9a7724ddc9589017101a1d9c1e48ef9102214b438c92491f224e8c40d82a304d639cc0898109022213fc82692171da242d40c783b306be394441285cb20ae431a739d0170ed64ba47ac88131ce60ecc41253a38792405c3b5924925d24e8c4058fa51f3a0ecc41253a3a02e1dac77c881107924ba49d188131ce60ecc41253a3a7463d6408993829f4b3e9408781a29df30f24296944f1df20ecc4124fe183b2069c0e48fe0a7730f249dc52b18a5a3d9c1b1901725d22034a2792b125e20f048d3921110461dac0f092790e32202c7a68113021204449c18f510e6a48ec3cd83b510493d4640684f71da2206ca27901710461dac97481e124f2202c7a887670ed23e447298e4123d620441dc88252542) (ReplayFast.packedGroup 5 0x11c126323aeca27927b27723d9c1e490fca77349eca2793b9079243f29dcd3b918ba0f0c63983bd18fe0ecc883900b202e4ba47dc9273102607648118f59022245ec73088230ece487c0848a2f1836209493d911924ba3ec419e85271eca202c8cb8aed14c21da4a47898d07922c949e2871d07f24f6c66891df223651a45108a3714a237ec4088ac30eee3b1c700879b1b9e376c82d8f1128022e4c8c2909b16f247d26fdd0170786208c3b491df291e26344068dfb24da4a846f0808f24be3f3ca1553c5a4e62bb440690170786208c3b393b91eb2044490f948f24f644642938a61021228bc4c68813232e4f1452a9071156e4f2483c83c9164a5074a2290151c4a2aec847908520f641f4706910f18ba31cc1de8c7f0766441c80592e91f720764811917b1cc2306c92e8fb11eca1494295876921c649b40bd943d034a50640478ab31f9e41dc9708d3b1c35438e40d83c307922c949dc8c5d18e60ef463f83b3220e402c80b92e91f7249cc40981d920463d64088917b1cc2208c3b3921f021228bc60d8825232e2bb493d91190a4e29843b4925d291e26344068ac321c642ac0d2808f23e23f3ca1f4f59876620941e1901725d23ee4939881303b2408c93d91191f62208c3b3925d1eb24cd48a6881b209e438a939d27b289e49cc1e490fca4e749cc88d9469078649ec88c852714c23ec480b88230ece1da41de8c7f18e63ee49dc925d067a3174a47901525d226344068e53289e4ddc7b383c918362c9413283b3104a441c3cf900b19d238bc03e808f011237e48f88fcf1016409469d8e771c323c7455d8fdf1bf6473c8bc8de128ba295c7d0925f17522adc8429083211241b49cc85a1232e07647f08fc7204605048ba8111145e4c340b1907f243e45ec8408d1300a64acc730941d2126443ca0894672616445c6b390a124aa349c696506da02e523c1e191190a4e2984939911b28d2263440691f11a7639dc70c8f1d157640548bc8a571f422adc8429083211237ec6f0925f20da2ea48128f671f9e31cc1de8c7f220e402c412944526ee208c9dc8c5d0a86152c562915d1e52398483f92b3221e4874a2b87731b8647cc9525457a02e523c88c852714c2515ca0e8b731bf63d9c60d93771f623ee41de925d25d24f946f28a5128322acc84c8dd31c764dd46e88a2f1c0640348f48fe11cae044c6c74dd189e213ac6c74dd3a91e4ba4a278dd31ba243cc5c98fc7145e380a90ed017291e0f0c88c852714c249cc88d9469131a20348f88d3b1cee386478e8abb22f2295c7d08ab7210a37ec6f08543158a3ca483f92b328ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002000100000200020002000000000120200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002000100000200020002000000000120200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002000100000200020002000000000120200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 56, 97, 113, 129, 152, 169, 253] 0x2000000000000000000002000100000200020002000000000120200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
