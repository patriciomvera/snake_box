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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021c430841) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbd5732e4)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7f07e)) (.fork (leaf 0x17a2744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe95cb252)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1aa2644a885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc214424811) (leaf 0xd5da4246)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x19231444885)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0xfcdf23e2)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1e23a4688b1)) (.fork (leaf 0x19226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce12423807) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf45e1258)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1b22644b819) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdedb624c)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb2d5e2ba)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x108e0a264)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 25 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3105209411021441004) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc357f2fc)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822844c891) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12b8a6)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ae2644b887) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12581a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b45e8ad)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x103e00260)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x124641274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x19231c24847)) (.fork (leaf 0x1ca2b452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf85e93d0)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023f4708c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc024e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x10ce12422)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x12621441803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xc057923a)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x5209404805)) (.fork (leaf 0x14227c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x115195) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd85a9248)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1822e450899)) (.fork (leaf 0x1d22a453829) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e220438831) (leaf 0x1005f925e)) (leaf 0x1fa3846e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b446885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16a2a452885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12d82a)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c819) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe0dba24c)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb55632c4)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x10317b) (leaf 0x10ae0e264)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 1 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 25 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13222443885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc6d8630a)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf1ddc256)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1422644b895) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdc5b1360)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc7c8f7)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x106605262)) (leaf 0x1fe37c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x13a25449885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2a453887) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xfadee3da)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x60040)) (.fork (leaf 0x1422744d895) (leaf 0x143856))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xe6dc6250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbad6e238)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x1348b8)) (leaf 0x1131e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x12622c42883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe57523a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1aa2744a885) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124818)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b23244c889)) (.fork (leaf 0x1d22a4538a5) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19a23445885) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434829) (leaf 0xf55e3258)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1422644a819) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdfdb824c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb3d60234)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x109e0c264)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 25 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3c47786f)) (.fork (leaf 0x12e23c44887) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc4581300)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12223c0880f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf0dda256)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdb5af35c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a46c8c9)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x105603262)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x112a23)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd259d338)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1171a5) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf95eb3d4)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x4e01c)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe55c3250)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xb9d6c2d6)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x10de14426)) (leaf 0x1f23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 24 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 2 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(prev h 2 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3c47686d)) (.fork (leaf 0x18a29442883) (leaf 0x13683c))) (.fork (.fork (leaf 0x18220420831) (leaf 0x11e88c)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x6a0940a805)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x13225c49817) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x1fa3045e83d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3745e89d)) (.fork (leaf 0x1d22c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x101dfc260)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a625c4a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x122814)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xf75e73cc)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe1dbc24e)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11b806)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x10be10266)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1922a444885) (leaf 0x138840))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x120810)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13225c0c817)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c8a8)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc216424819) (leaf 0xdd5b3364)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb0d5a2b2)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x10c177) (leaf 0x107607262)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16a2744c895) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1021fc3886f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xfbdf03de)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x6604c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xe7dc838e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbbd702de)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x110e1a268)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 24 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 27 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14621c42883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d80a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2744681d) (leaf 0x14585a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xd65a5246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x15a29446885)) (.fork (leaf 0x1131a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1422741081d)) (.fork (leaf 0x15a29451825) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf4de2258)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1722844c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdf5b724c)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11a804)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10960b264)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc3d802fe)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844c821) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf05d9256)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x16e2644b817) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdadae24a)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc5f8b7)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x108175) (leaf 0x1318b2)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x124e42482))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd1d9c336)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1021c430851)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf8dea3d2)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4708c1)) (.fork (leaf 0x13a26c4981b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x128820)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb8d6a2d2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x10d613424)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11221404805)) (.fork (leaf 0x1be2844f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea19431845) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x110a1f)) (.fork (leaf 0x13225c49887) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd8daa248)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23645c899)) (.fork (leaf 0x1622a452829) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1308b0)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xced96242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1021c420831)) (.fork (leaf 0x1ca2a452885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf6de625a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12781e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb65652c8)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x133836)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 1 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x19226444885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xf25dd3b8)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1b22644b895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb2362)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x119882)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x106e06262)) (leaf 0x1c237c50861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x16a25449885) (leaf 0x128649490))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x1d638c35863)) (.fork (leaf 0x16e2a453827) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef3dc)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc3)) (.fork (leaf 0x1ba2844e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe75c738c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbb56f2dc)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x10fe18268)) (leaf 0x1181e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 18 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11621441803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbf57723a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12a8a4)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2d44a885) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1722d44c895)) (.fork (leaf 0x1d22c4548a7) (leaf 0x158900))) (.fork (.fork (leaf 0x1e220438869) (leaf 0xff5f725e)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x19a27446885) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xccd92242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe21a418829)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d21a424829) (leaf 0xf5de4258)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1b22644a819) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb45612c0)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x10a60d264)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 8 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 1 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14e23c43883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc5d84306)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c629451883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf15db256)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e4708d9)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13225449885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1021e430859)) (.fork (leaf 0x15229c51827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfa5ed25c)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x5b036)) (.fork (leaf 0x17626c4981b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xe5dc4386)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11c808)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x10e615428)) (leaf 0x3d03c0748e61c832054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 6 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 15 3 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(prev h 26 7 (by decide))⟩,(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3105209411822042804) (leaf 0x11662526c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc257d23c)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xeedd63aa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1d22c454829) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x102dfe260)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c4b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd0599244)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1ca2b452885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf7de83ce)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3605009912c25044018) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb7567236)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x10c611420)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 2 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1922a44c889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae12423807) (leaf 0xc958b240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14226410819)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf3de0258)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1422644b819) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12689c)) (leaf 0x1822f45c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb1d5c2b6)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1328b4)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a2644a815) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd55a3246)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13225444885)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xfc5f13e0)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf3)) (.fork (leaf 0x1422744681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c220430821) (leaf 0x1298a2)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xbc5712e0)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x111e1c268)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 7 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(inc h 27 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12621c42883) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbdd742e6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xe9dcc252)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13225442815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214424811) (leaf 0xd5da4346)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13a25446885)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12f82e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1e23a458871)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc21741081d)) (.fork (leaf 0x15a29451885) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf45e13c0)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdedb636a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb355f2bc)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x108e0a412)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 19 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3105208c11021441004) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc3d8023c)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c230450899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xefdd8256)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12589a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d45e8b5)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x102175) (leaf 0x131832)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1a626c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ca2d452885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf8dea25a)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762744d893) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe45c124e)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb85692d0)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x10d613266)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 5 5 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14621441803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x9211404805)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda19431845) (leaf 0xecdd23a2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd85a9350)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c236450899)) (.fork (leaf 0x1d22c4548a5) (leaf 0x2b5))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xce595242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xe21b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12d8aa)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1b226444819) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe0dba372)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb5d642c6)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x10ae0e41a)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 17 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 1 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 25 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x15226444885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107145) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf1ddc3b6)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdcdb224a)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x119802)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x106605408)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd3da0246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef25c)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x43)) (.fork (leaf 0x1422744d88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c7250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbb56f238)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x10f617268)) (leaf 0x1161e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 18 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 24 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 3 2 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 27 2 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x14622c42883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbed7623a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12a824)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd75a7248)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15229c52829) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1e22043886d) (leaf 0xfedf625e)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15a27446885) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x121892)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x15229c14827)) (.fork (leaf 0x15a2a452885) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf55e33c4)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdfdb836e)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb4561234)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x109e0c416)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 11 2 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12e23c43883) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc4d82302)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf0dda3b2)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16e25c43817) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b46e8cd)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x105603404)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd2d9e244)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12e8ac)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x54028)) (.fork (leaf 0x1b62744d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe5dc4250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba56d2d8)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x10e615266)) (leaf 0x1f23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 18 4 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 2 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14a25442805) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc1d7c23c)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x11e21c07807)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d53a8)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd95ab354)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1822e4588a9)) (.fork (leaf 0x1622a444829) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1025fd260)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x122894)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfa1d41e835)) (.fork (leaf 0x16a2b452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf7de825a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xe25bd24e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11b886)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x10c611266)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1e23bc74871)) (.fork (leaf 0x15222442809) (leaf 0x11d633270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x16e25c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf35df258)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1b22844c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12681c)) (leaf 0x1822f45c8b1))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb155b2b4)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x10760740c)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1021fc3c877)) (.fork (leaf 0x16e29c51827) (leaf 0x154878))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f125c)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x73)) (.fork (leaf 0x1ba2744d895) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x129822)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xbc571238)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x11161b268)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 24 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 3 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1d638c658ab)) (.fork (leaf 0x10e21441803) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d88a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1458da))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xeadce252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16a2744a885) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19a31446885)) (.fork (leaf 0x1622a4538a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xfddf425e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15a23445885) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd90240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x10218420821)) (.fork (leaf 0x16a29451885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf4de23c2)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1b22844c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdf5b736c)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11a884)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10960b414)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 25 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a15424845) (leaf 0xc458123c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xda1341680d)) (.fork (leaf 0x1c629c528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf05d93b0)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1ae2644b817) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec5e8bb)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x104e02262)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x125643274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd259d244)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x10f1a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xf95eb25a)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x42004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1288a0)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb956b2d4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x10de14266)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(inc h 5 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 18 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 2 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 9 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 2 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x14a25442883) (leaf 0x115623444))) (.fork (.fork (leaf 0x18210418821) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x9a11406805)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea19431825) (leaf 0xeddd4254)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x16e2644b893) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd8daa352)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1822f45089d)) (.fork (leaf 0x1d22a452829) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1015fb260)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a22844888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b452885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf75e725a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023fc708c1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12789e)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb6d662ca)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1338b6)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 11 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 1 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x114a27)) (.fork (leaf 0x13222442809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12c828)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13225c4a819) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdd5b324a)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb0559232)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x101177) (leaf 0x106e0640a)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a2644a885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd45a1340)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1021f43886d)) (.fork (leaf 0x1ce2a453827) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xfbdf025c)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x64048)) (.fork (leaf 0x1422744d81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe7dc8250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbbd70238)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x110619268)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 0 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 3 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14624c42883) (leaf 0x114621440))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbfd7823a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x10a20c02803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xec5d1254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd7da834e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1722dc4c897)) (.fork (leaf 0x1d22a453889) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1e220438851) (leaf 0xffdf825e)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2344280d) (leaf 0x139842))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xcd593242)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2a452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xf5de43c6)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe05b9370)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb4d622c2)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x102a03) (leaf 0x10a60d418)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 2 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 11 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 19 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 1 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 25 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3185309611021c41006) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc6585308)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf15db3b4)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x115197) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e4788e9)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x105e04406)) (leaf 0x1fe37c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x123816)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1021fc3085f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe65c5250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11c888)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x134838)) (leaf 0x1111e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3105209411821441004) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd212414809)) (.fork (leaf 0x1c23045089d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12b826)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x16e2644b887) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd9dac356)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1822f4588ad)) (.fork (leaf 0x1d22a444829) (leaf 0x63e))) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x1035ff260)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a625c49883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xa213424845)) (.fork (leaf 0x15a29442825) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf85e925a)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023f4788c1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe35bf24e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xb7d68236)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x10ce12266)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x1e23bc58871)) (.fork (leaf 0x15226444809) (leaf 0x11de34466))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15229451885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf3de03be)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xde5b524c)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb255d2b8)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x108609264)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16a2644a885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe218428849) (leaf 0xd55a3344)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15229444885)) (.fork (leaf 0x16e2bc53827) (leaf 0x15587a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xfcdf225c)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7c078)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe8dca252)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbcd722e2)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x13583a)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 19 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 13 2 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 25 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c446d88af71e3e2be45708f1d159a2acc7898a1f14623c6c5208a5114c93c7e5738ae5127a2a2278ecae715ca2aec4a28abc9e373c247868edf1b622b9c5728ab3156a2a845518a9514fe3c4c50f8a31148229445308a5914b6029c27888e89e272a8c5508ae715ca285c50c80a909e623a278bcee11e2e2b8a770cad51dc22b5a78bcf171e223c545688ad315762af47898a631506369c5598f19954225045514da79b4e2a62789cabd1576296449b8a5a9e2b3c4478a8a689e233c446d88a529e233c4476f8a429e233c347888a329e2f3c2478b4f0d9e123c345104f099e123c1c5064f099e123c3c78289f713f227b44f789df1396271448a89c69e2f3c5c7868f111e2a36c476f8ab91b4e2a6455b8aa3154228845198a4314a629a45418a6314ca296452d8a51148228c450f8a17143202ac27c88e89b4f3c547848f071e1a3c4476f8db11c6a369c7858a6713ee2a045068a9b144229f45198a631486294a78acf151b62295278acf151dbe291278acf111e2a28d2788cf0d1e222892786cf0d1e0e283a786cf091e1a27f2784cf0f1e122782787c9d91db6276a785cf0b15113c5e78b8db11dbe3c547888f071e1a2a7454f8a891c6a2a046d38a6714aa291451a8a25141e27ec785c9ed123a27ba6d3ca8914b224cc52d4e35951229bc49c8a709e2f3c5c7888f151b623b7c7838f09150a2a1c5378a711c6a283c5128a35148a29545338a6914b6294c5218a33144228346d389e113ee12cc4f74da793b2369c4ed4e359e1a3c244fd89fd13de278471a89da9e2f3c5c6d88edf1e2a3c447838f0d1e123c145358a6d14b229545228a351446289450b8a0f13f627f44f689e3002627144e54f119e0e3c445084f07940a3b745034f179b623c5c52b4db194923b9c5254f179dbe3c5c5234edf94723b7c51d4f179e2a3c5c51b4f159e2a3c445138a29142e28445028db1140d3c5e78b8f1514553c5e78b8f0714293c5e78b8f0b14053c5e78b8f0f13d53c5e78b8f1313ad3c5e6ce8d9b13853c567838f1114253c1e7858f0714013c2e7878f0b13d13c3e7898f0f13a93c4e6cd8d9913813c467838f0d13fd3c1e7858f0713cd3c2e7878f0b13a53c3e6cc8d97137d3c367838f0913c93c1e7858f0713a13c2e6cb8d9513793c267838f05139d3c1e6ca8d9313753c166c98d9113713c0e6b688fb1ad53bde77b8c5a9e033bdc62c4eff9dee315a77ecef718a93bee77b8c529df3314477bc8f3189d3bd6004897500153bce004897300153bc6004897100153bbe002896b000d3bb60028969000d3bae0028967000d3ba6004894900153b9e0028931000d3b96000892f00053b8e000892d00053b86000892b00053b7e000892900053b76000892100053b6e000891b00053b6647e88f512193b5e47d88f312153b5647a88fd12113b4e47988fb120d3b46403800a9d9f20140054ecd9006002a765c80100153b263ff800a9d8f1ff40054ec58ff6002a761c7f900153b063fb800a9d7f1f540054ebd8fa6002a75dc7d100153ae63e7800a9d6f1f340054eb58f96002a759c7c700153ac63e2800a9d5f1f0c0054ead8f82002a755c7bf00153aa600587bd00113a9e00587bb00113a963bd80069d471de40034ea18eee001a74fc775000d3a763b980069d371dc40034e998ede001a74bc76d000d3a563a880069d271d3c0034e918e9a001a747c74b000d3a363a480069d171d1c0034e898e8a001a743c741000d3a1639f80069d071cf40034e818e76001a73fc739000d39f639b80069cf7001c39a80049cf3001c39980049cef001c39880049ceb001c39780049ce7001c39680049ce31c6c0014e6f8bc6000a736c5e1000539ae2ef80029cd317740014e678a6e002a732c5350015398e299800a9cc314c40054e5f8a5e002a72ec52d0015396e295800a9cb314a40054e578a4e002a72ac5150005394e28980029ca314440014e4f88ce001a726c465000d392e23180069c9311840034e4788be001a722c45d000d390e22d80069c8311640034e3f88ae000a71ec455000538ee22180029c7310b40014e378856000a71ac429000538ce1ad80089c630d640044e2f86ae0022716c355001138ae1a980089c530d440044e27869e0022712c32d0011388e19580089c430ca40044e1f864e002270ec3250011386e19180089c330c840044e17863e002270ac31d0011384e18c80089c230c5c0044e0f862a0022706c3130011382e18880089c130c3c0044e07861a0022702c30b0011380e0048309001538060048307001537fe0048305001537f60048303001537ee0048301001537e616480049bef0b1c0024df5858a00126f9c2c3000937c616080049bdf0a940024ded854600126f5c2a1000937a614f80049bcf0a740024de5853600126f1c2970009378614a80049bbf0a4c0024ddd800a0a440034ddb800a0a3c0034dd9800a0a340034dd7800a0a2c0034dd5800a0a240034dd3800a0a1c0034dd184da00026e7c26b0001373613480009b97099c0004dc982d200026e3c167000137160b280009b87058c0004dc181c600226dfc0e1001136f606f80089b7703740044db9819600026dbc065000936d603180049b6701340004db1809600026d7c049000136b602380009b5701140004da9804e00026d3c0250001369601180009b4700840004da1803e) (q (ReplayFast.packedGroup 6 0x42e685c90b2a1ab146447450d391f2098c48b8264a1a31a7c35188ef02f623b2867c2df05ce3b4a866c8ed0c8a263c31e50cb80ce06a2864c8eb087a1f9c2d050c78136028476950c591fe1d8c7e2887ca18704340828ed6a18323c429286590d9142fe7738e770156028414c8ed2a17b05ec0d550bb8de21bec48250b984121a844774fa989aa3ea422088f6a16f23c432c868f0a321b2285ac201041a23c4859c6a511d942c602f80bca15f078c07781ac9b5f23e412f8daf04c942b6084810b120542ae33e90a98d3e1b22853c8ef03ce0762852c8e7084e260420f5093a126219c47650a391da062c0e150a184be23e27d7c78f1f5d427e08c8ed6a13b1434474509b91160f2c480509991fe1f947e2887ea12f098447c4db59b6a244c7a8509590fe23fa849cfc5075e23fa6dac8e71b6a36dc00d5091818e23a2847cea51da9423643b88fea1171c9447c5089838223b2843c6a30d3e23b4477818b0381421647f88571e8d420e301860921030764477507f8bde17d42fd88eb20fb03c40ab507b91d603f408088e720f310cc2d050779202235442d86a3118941d647c827720e7088412f507182ae05846dd8e291dad41be47f87e310ed41b605e88e8a0d70da40ab50698c1618ba7a3c8ff0cbe3d1a833c90111121a7c46788c4a0cb092447b506391d2142c4c5850ca0c3209c4128ed8a0bf06fc476505d905e20c476c4fcf8ad63f3a82dc8f111ca17bc36150598bca17b448250578d9e1072829c5eb0be2414c4755055825623aa829c34902553826475812b1c120cc476b5051857e23da827c1bd11d9413647f88d11e71412e3cc8ffca087410c67a5041a08234fa824d04319ed411e8218cf8a08b41046a0504399e23bb467950419a763bcc69e503fa07e23aa7f8c5b11fe140fe7a2894d025940468088d08a07b4044685503ba022343281ccd1905de346a81bc84b109a068a81acef1063540ce1bc83711dad40c634f86caa05f19dc477502d88e6122c76a502b838a23b2814c8f10a321b0a813c5eb0be23d12812c24f11ed408e3f387eb2043093447b501f9f3a21dc75b87dd1db1407647888d520371a8c3654f3b91fe237479d50198aea044c47650178a321a5c3615015827e0d840ac50138efe1e2476a50119a0a3bbc683500f91d610cc29f85a8a01b148c33186c2a0171a0c09f88ee9f5716e47d54e279c4e38c40af500982f6078c0d750078d321a4434181a902f623ba802c87d11fd400e473806d01fa0062800c3c10fd621da7ffc78b1ffb207c4554ffb8f061e5476a4ff991d603a40828f449fef05cc2fb88ea9feb21243c987429fe7230c4804ff18b5a3b627f7c87b136221da7f6c8e9002a005c05e4feb91a61d8c43e4fe19de2204c7f04ea1920222fc75088c49fd300ec7d44fe79c3e3b5a7f2c03304913f8e018843b11cd3f8636c87c89fbf23ac1a58fdd807604a27edc82106d623e27ecc0d90a3a23a27ebce931c823b527eace931da93f4e3cf8ed49fa323b43ae87571daa181c24b86429f9f15cc76c4fcd910e230a7e5c7db0fc23b627e4c1f904123d4a7e3c42511cd3f16431885d11da0ecc4804fc38e4223e27e0c06b03453efe2ac85411db13ef642588b09f77040c0ab4fb982be3ede09c8fb5827e3b5a7d9c901110a233c4628ec111613ec605581c902c13ebe47487910f1603047d6c05f11f13eae2dd813b1db23bcc76b4fa9806600f44738fa788fe13527d2c23b1f353e8e47885250d853e8606b80db1f3f1b0c4784f9d91fe21f44d7887a9f37094447b4f999b1e367a794cf2919a13e5e7948cce9f2b3ca46664f939e52332a791cf2317213e467918b8e9f1f3c8c5c64f8d9e462e2a7c5cf2317113e267918b869e2f3c5c58e4f139e262c1a7c3cf1316093e167898b029f073c4c5804f819e262bfa770cee115c13dfe7708ade9efb3b8456e4f7b9dc22b6a7bccee115b13c5678a8ace9eef3c545664f119e222ac27bacf11155d3c367868a7a9ee73c3453c4f279e4e297a7b8cf2714b936c66d88a4e9edf36c45264edf9dbe28fa7b6cedf14793c267848a2e9e433c8450e4f6b9e42286a783cf0714153da67838a089e1f3c3c4ef4f679e1e2772782cf0513993d9678289ca9ec736444db4f6191ea1b727afc8fd0c393d7647e861a9eb723ec1e64f5991f60ed27abc8f304613d56479800c9ea71b2c4784f51803a239a7a7c6030c1e3d360e188ec9e9707e40e14f4991fe196c7a3c84b10fd3d1609988ea9e8723ec47f884d07413d06792807309aa3cfe21a88e69e7b23fc3308f3b909621da79cc8ff0caa216c43c4f378ada15dc76c4f3591ee088413b82489e67212c42681a89e6322244564f2f80fa00a404b4da191da23dc70e8e1f06f60df412581bf1b42240a796c37706fe3b5a795c06b03513ca66638ee519913c8e5c18ee31709369e5d1818717493c567888ab51e2a369a788cf0d1e223c8a78acf111e2a2a0a786cf271e1a2982788cf0d1e222992793ca5914b63c96792847d11d13c9603a848311cd3c8e53f8a95152e38d453c4f0d9e1a36c45284f0d9e1a3b7c5204f0d9e123c345184f099e423c2450f4f21942e286478dc06111d2113c02e88e69e2f3c4c78b8b089e272bec7748afc9e2f3c5c78a8f1115ee2b9c78f8f1315322a045418a7114c612c452d4f139dc23c5c7848f0d1dbe) (ReplayFast.packedGroup 6 0xb4c45980b7015a43bc87688ef01de063483d81dd03aa21ac4ae8da8a1df0fec47f50f791e21a5486e899711d2036c35e86bf11de07a487b90ef21ce37d402f90f9220e23dc87680ef020243241fd88fea1cf23a402b90e69beb23c447790f7132e1afc35e86b30d2a43747628ecb1da23b3c6fa88f7217e0fec47f50bf8d2223a40f490bf11da0fac48088c51d220fec8878f1b222243b2887c8f911ce1b3c3898e97114e1e4c76a910f1e4a01ac3b384352205443e85788eb0fce1d9c43b511181de040486450bf87d641da6fac8f11d963b3c6fa88ed217e0fac83b50bf87f623fa6faced11d8a43bc47886bf0d7a265c47480db0d2a23bc0f490f70d660fd44738691220e43e46fa827f217e23fc15b82ff05c643ec03b8399200d42fe1fd90bf11de05ec64488e901b63b2c76290ef220e43e4029804f04fe334c4e28f651e1e23e4473910b1966369c5de8d851a1e43745728c2b157a30e44788c011b1a3e646938d551aba3b4464f8ecf1b023bd46bd9111057633ec17f896f05c60bc44808d8920ee43ec4628d8b1bae3bac03b8fc5221e21c46c38ce9018642bc6ba81db1b06028c7ad8d7d15460f446bc800f1ae6022c78184d118322fc45eb8b9516d62d4459b8f771dc22bcc7898f171eea2b247bf8af11f0e2c6c59a8b4d16ce2dfc7918ba117722f445f58bfd182a309c61b8c4b1dee31b44758d451dea352c7538d35151210cc25d907b13de168c5388b0b13e63dcc58b8f0715222ccc7908aab16923c245628b631dbe3df45bd8db115de3e447938f85173e29d458a8bb5151a2cbc5e68aa7168a2f9c5608b5f17f63dec5bb8c1115d63e3c6128f83173a30d45888bb1188e2cac5e48f0116822f8c6358b5b17f232145b98c0d19323e346118caf173630cc6618bad18863ca45e28eff19ba2f7c6348bf71902302464a8c21195630c465f8c411f2e3bf466d8c6719ca31f46778c91208e329c6818cbb20763e5468b8cd919c633b48248d01207a34546928d2d222631dc6468ca3196e3e4c66b8ce119d6410c67f90111a2634846958d311a7241146a48d511ab235848128d66a22731bc6389109048a045404481baa22323bc0bd88e901b63b2c877910721f243746158ecf22222134886911310f241ec88781a501560772889c86b07d636a64628900a22323bc0bd88e901b63b2c76290ef220e43e4029804f1e3609fc47c90dd1da23b3c459900510ee3a5c3c98e911f8a443c76a81dd013202ac86390e5215e0bfc475896f05da40043f2907722221c5c11390651f363694481816d035a070c0a98dc707254446473870908da10cc20e8101035937d678d88f90d9e441438986ed0dd2229c1fd908ca21f3b3c6c08d851b1a3e6447782071b12362c6c38d831202424c6ba8e9111d2036c7658ec521de441c87c804f00a60814101910902f63c6c13f88f911ce369c68790dd15ca2af47bb8ee115e63c4c78b8c011a4e322488782ed05fe25b415790e521fa0ae415d88ff1af6339c55080c303aa3bbc6fa90771afa3dd47928bd71af22b247bf8af11f0e2c6c59a8ff51daa42fc6b98f032222443447584331b521362888cf2511fe334c47c88e7221632cc5de90dd16a22dac5f88b9518323b146aa8ecb1aba3b4464f819d109a2c2c43b8b1716662d3c5b38b7f1e462e845dc8bd117d62ff460a8c27186e312c77b8c6d190632646578cc31e52337468c8ee519a62d445b58c191dea0d1c6a1911102e2057c1c2836504de430c1238134a22333f44738bf11dea352c7538d3511d62cdc21987e5169213646b28b631c8e359c5bd84271ac23e442c48d59173e2c846a88bb5165a35245e68b45208a2f9c5af8d3917f62ddc6088f8f184a2e7461a8bb1188e2f247808be318d62fe463f8c0d192a308c6558c33197e310c7cb8eff19b631a46728c7b19de32448238ca71a0632ec81d8f951a2e33646918ce31a5a33b469890491a56340468f903d1a2942fe6b7884d1ae13fd636b8ff49b53239c7238427020206aa887c2071d22240484988e9220e43e40278053040a080c0bd8f1b04fe239c481910f1dd601dc15780c305fe1eac76a90af11d636a485f81a5044e04042368433083936a6480909311f20e7c1cc88ff20ee36a2812cd6507160e440af4da991d6239c0d68f2f08da41ec4388da8a15f05ec857510f91d243e4027805304060814481820702f63c6c47c88e7218e43ec0618eef05c63c9403582ff12da0aec47f9077221e21340ce88b310ee1e4c76a8da911d60d34856802b025936a64738433200213640428e4720be3f1c6d18da90db64092887cf251dea4434475843309b202140d580eb01fe3b5c08b905ea21b03bc0d5510b98ba1b6c62f510998de31c411c82451205441e13f9100a20b23e478d80570e2e1b3c473510389b2391c212510185d60aa417f50ff82f606b287dc8e9218e43ea87ec8e9055e439487dced300d2030a86dc2d305aa268c45950dfa1be436a87cc8e920da030403b90c6a1ef3b2c767840111e21acc1f590d8a1eb125c879c4a31da943c642d88c8a1df148c20088f0a1db05644a98160a1d73c6c02f90daa1d30164873c07320d9439615482af218d438e4638900a1c321648024ff782ee3fdc47850df91f2261c38c50dd8b76050447750db8e2a23e286cc8c11201435e836807311cd42ce36589970d89))) (q (q (ReplayFast.packedGroup 6 0x2fca71dce3b183d46f671d8c20a37738ec60e4e519ca230ba8dcce51186146de7288c2ca297452c6754e6d9cda344a729ce531a6d3b467688d469c7f38fc6a751b59caa2e728d9ce55173d46c65f78bf8a35f2fbc5fd51ad97de2ff28d5ce3b184546a671d8c24a34f38ec61351a59ca230ca8d1ce51186946868a58ceca33f452c677519d9cda34528cdce6d1a2d46667298d38a32f3b446a451959c7e35428c9ce55174146467288c36a1bb43746c14f139e262c62897d12f1ae544ae8958d789e2f3c5c59a518f8b6a16bc76c518d9b520bbc4644fad90363eb28c5c0e701ee3b5a7e2c3a91f8a23fa8c4c13d009e43b28c3c8ff0ec6195443e51859e36017c02b88f911ce1b3c3c58710a307206440a8fad02ad46062058405120945fe86381d8a04b23a40fb86950d06409447780fd00ae06940e780c6a2fb00b44734fbb8aa2152447380571f7545ee03b81a89d1724047448e8b118545e62b185471db145de47585a31cae16828bac8eb0fca17d42d050d791d23c6c22890d6a2e703d447351719e4a11dc8a781a2a2c73c6c8b4909d0f0a458a8b7c78521e945b621988e6a2d7425442d8900a2d33c6c02f8506a2cf3af47318ed8a2cb01c47694f4b9e9623b28b1ce4d1da94586726909ca2bf3794769515d8b4216a43ed8e5f9cbe3b628adc87510e616828acc81511f1455e7658ed8a2ab24041e388eea2a701a4769515189c6139c76a4f7783063dda8a7c0fd11cd3dde07581aa9e2b10844734f6583fe1ab44764f058f1623344564ee1886610dc47580ef1dc13c7e26a84d708f643d2770c16f02513c1e4b282fe9e4302947694f1d82f6061c476865310b63f3c3224f0b9e162a4278bcf171e273c4c78e8f0d1e4e36c476f8f091e423c1c78789f313de3b844758f1f11ce00d44f64f1f9e3a3c347938db11dbe3c247908f071e1e27cc4f7843713d93b8678e8f0d1e4e36c476f8f091e423c1c78789f313de10fc4f64f1d9e3a3c447708af31e3e2a4278ecee115ea3dfc5798f1d15913c2e7858e351ee62a4a785cf0b1e1e27cc7838f211e123b7c6d88f271c6a29d2787cf0f1e0a3d8c4da89b31eca271448789c69dc33b8478a8f7515462a847bb8abb12822af272acb931fee2e5271dce3b11de30643458c1a9c7730640f48c1a9ca339444778e3b11e230ac0fd8c289ca339444808c2b0d5630a271dcc2b217230a2728cc2b216a30a28a5cce71dd633a2736ce6d11d2344416a8d0e9cdb34443ce8d0e9ca734cc7788d349da335148888d429c7f352c77a8d4ca1bb35fc6c090dd2293224c47750dd9b02426c6bf512f9ade44bc47f839b1ae144be6b7884d1ae144ae6ba8d772256424e8498900a25744ac89788fe9d9f05ec0d44ec585a60b5445650f791d2239c87b8ec51d963b3c86e91491c7e0fd445888ad03e63b4447c86cf0e3a1c347298e6d1cd2452c4738f2500d610d43b384d9084a394471b8e3b1209452e7348e5311ce3b4447c86cf206e040407788eb08020fac3f3843911e2169421186b52296395486c4e538cce10044784e6d9d9e43dc76288e722920fd445688e921ba3ef40f98ed111f21c343c0871d0d9e22c44268e831c7e39b447580ef034607cc4738f2500d610d43b384d9084a394487a8e371c76394a736cecf21ee3b14473914907ea22b447490dd1f7a07cc76888f90e1a1e0438e86cf116221347418e3f087239b407781a31e4a01ac2128e3b0ece136472890f51c6e394e47689050b6e42f44774e6d91ce10e43f390f711d2452471f8ecf1d8a0fd47de88b1109a22b40f990dd1da223e4367871d0e1a3b2c2d185a1020239b47298e5507d643628a6c46d1da939b673688e7087223a40f9914b1f8e3c940d1514b9c7638e44824ed191d2017c1b490ed02b6445c0808ff711d619a48645149a2920da47628ed111d2441486e81f3222e43b40ad88eb020225547fb88f10cc643228a4cec51da223a488290dd01b6239c87b8ecf11f2437c36782d507ea22c4424878103e602f48768f2500d6040407783fb080223ac47884350ece1f9c33184d9084221e474a91479c8e3b528a2cdf31da5450e47585eb2191450662e86d118bd44fe6378c710dca1b8c482513d8672430a89dc02d0251375e03d807d1205376e86890889bbb23a46ee8ddb1bae079487d5139a186415289bc8ed1bd2379c0dd51358c8623b2899ceef1da944c6304818b11d944be6ba83a91aed44b647481e5018144ae6ba8fc51aed44a63cc88aca24f23fc1d583c2a24b076c477512391da3c9425881a50c86185c0c388eea1e7239c21384d91c8e43ca890c2411205447e47782070316076a88ed0c30261446e08381111dad422e13e908aa1ef43dc200868311e144660a7819d20d9445e0b880ef02bd4456476886d0976190a86dd0db1201409607e805702c1444e53784a514e13a9e0b0892702bd3d6e58f85751641440e2b88904a20b017c882511186860d1c47f87e911ed43de20090f6a21f0b2c1678ed29d23107447350ef9e4a01ac03988e7093e10c426c50db90b636a287bc8ef03d23b1476788f1132e1afc35e86b311d21a5487b90db21dd42fe12589131f3537d67838f20a1df23bc4748ec505a63b3c16a88b321ba3b2c8778df507d6240485f83fb11fd42fe426885b10d623b40bd90af20f606926facecb1d9e0fac6d450ef85aa) (ReplayFast.packedGroup 6 0x40f68e4903ca33747248cd5041a3924102822d1c920893b468e48ed09f0747247c15197a392465a8cad1c9232937d68e48df4a25f47248974f0ba3923c2a939c6af0fe949c63d986e0a4df1ecc248526d8f6612ba935c8370fe149a641b872aa4cf20dc36f5265906e1612931c8690fdd498644a861ea4bf22542b3525d841e0ee292dc383023949661c18040a4af0e0c0085255870608ca788c3cf076d3c367868f10a4a73c345554f739ee6494a6facdf5154d44be8978aa69e133c2455352539e122ab2785cf091e15437686e8d86a25735848954f719ac63dc28d0cd611ee146668cc8d58a33f467c8d05251a33e348a794ccb11e513c9e6588f26a49f32bc793524d990a32628a4cc831931469e6428c9a9def3bdc63651b3a36631b28d6d1ad234d39468d68e50a32346447284f6397762f427b4cbb917a13dae5dd8bd29c7f2ee45e94f2396d23c8a81dcb6920753c5e78b8b4e9eff3c5c5a64f759eea3dfa788cf111c7d3b7e7ba8e3e9beb37d45464f099e122a32897cf09225d3dbe6c48d8a9ecf27147b34f03938a3c0a729ce531aad46868d08d249b63468468f514ba2963472784cf0914e93c367848f0c9beb3c246fa50dd9afa4372895cd6922553dc66b3912aa33334b48cc519f99be467a794ccc51e513c9e6618f289f2f33047cb4f89997e3e5a7caccbd1f29471e65d8f949f2732e47c951c5996e3e4a8dad1b518e93db67b68c64a36b3db46304ef7989a3bda8d9cc4b1ded3c066248f00a327311c7804eff988a3bfa77dcc431dfd3bf66208efca37746ec77d4ef9987a3bea7b6cf6d1df146ee7b68c3ea34f305c8d34e51982a469a8d4cc13235146e660891a8a357303c8d551a5981a46aa8decc0b237938ee60491bca347468c71d51b7980a38ea7b6cf6d236d468e7b68c06a35b2fb48d6519197d646b28d7cbe9235d410e5f391aea3632f948d8504997c646c28e0cbe12381470e5ef91c0a08f411c8e151bf97b6470a7b6cf6d237d411e5ee8f6d9eda2efa808cbc31edb3db45d3503d9eda2eaa791cb7f1e4540ee5c08f229f232df47c84e6d96f63e427c7cb791f1d46765bb8f8e9f1b2dd47c64f8b96e63e328cdd19b1f1539565b78f8a9edb3db472a519b96e23db67b68b54a0832d647b6cf6d1675411659f8f6d9eda2c8a768cb271edb3db45874f839eda2c4a7c3caf11f0d3e165778f84a32f465c7c14f8195d63e0a7b6cf6d1f01465e7b68aec9eff2b2c7bf4e3f95923dfa7becac71ef93dee5628f7ca32b46547bd4f7995823dea7b6cf6d1ef146565618f6d9eda2a92785cf6d15513c367868f0a9ee73dcc7854f6d9eda2a2a897ca8f1edb3db45394df59eda29da787cf0f1be947268e48df49f3336347cc4f6793663d9a781c9b51ecd44ae8958f03225d46668cc91949ca7394c71f5199a332465a729ce531da146668cc90449ca7394c82051999a624662729cd2f1ca5467e8cf919aa34346848ce514ba29639b28cfd19f207546868d0903ca297452c808519fa33e340a8d0d1a11a01452e8a58cfea33f467c82351a1a34241228a5d14b2085467e672919ea343338c8d0514b99c2452a77ccc3b1df1469e8d39190a35346a48d151aba35646928ded1bd237138ee71d8e50a36f46dc60191baa37f2f648df4f239e46464a7c8cf9123653e3e7c791b49f1b3e348e24f8b9f16471a72ace5516da3e227c0cae91f013de655f8f789e133c247934f6d9eda3dc2784cf091b613db67b68f6e9e133c2476f4f6d9eda28b47b589f11ed13d9e7b38f631391426e84d9148a4970aec924c76911ed491e0f4868b11dd368670d8da0a3af172c8eb516380be458a891c4c5224543f615490fca2bb457447550258d22409288ac995222944660cb91189c1338247a2501fa03e23fa7e8c9951fa13ec649f8fb09e8301ac7a050d788a6435a8b8c47922e1460e40b9182a2b7456c475507b81de41ea855d0ab11e13fd67758ff4a183035c8605087a172421a806d00d11e13fae7f588fea48b3c942475243a2221fb2859d0b311e149060ee88eea47f075c477523d837623b291dc6c911e148e636388f0a46f1b1447852358ce623ba919c67511dd48c612588f6a45f22fc480522d8a1623a2915c13111d548a609788eaa44f04a447552258c7e23b2911c87911fd488644088fea43f19e4477521d8c8e23b290dc64511d9486632088eca42f3bbc3be52158e2623e2909cef5101148467748538a41f3b9c2344edb9db610ba906ceed054d482e0ea88ee9eb33f147ac52098e2e23e2903cef10f91481620f88e6a407086c47852018b4e23aa8ffc3c311fd3fbe7f788fea3fb168c47551fb8b5223aa8fcc5a111d547de2d288eaa3eb142447451f38a0e23a28f8c42711cd47be21188e6a3db030447451eb818623a28f4c0c511d1479e13188f8a3cb3bac14c51e384ca23e28f0c0bf11d1477e00c88e69cbf3b2c72f4fab82863eaa8eec1810c2e23b28edc1ed01fa055a8ecc8f10d1e147c36451d79e36112c2e788e9115601ac16d906ca3ab23fc42791d38fba42528e8c71111f1473e42b8878a39b01e403f8ed2a3973bac3a1509383f207f447788891201397e75e8e5e9f8b3f148494ee39dc605aa76ecedd0dee1112787cf0f13e9472678789f29cab39545cb51c79caa2e628e2ce551735470e5f78bf4a3832fbc5fb51bf97de)) (q (ReplayFast.packedGroup 6 0x4e165d88bc8a6ab23e43909354a7071e743cd88e905a223e2865c17f21954e0644488851e3a23ba9bfcf371dea40629bed1c31c763bf2945cef9192632b47c491bf191e32a49455221a44223fa9bdceed1da94de63eb937790be425298cc345263144ee07a913aa59b014402a89029b9723e41388dcb07260dcc1bd918b259a383c0d153758d0e4dce44488b0a6e323a4792806d23e6112c473536f8fb6488a9b6cff10c26487a9b5d15124654886802899d24414da610f90a0a30b203c40e8ed89ecb3d9448051e3a2663b4a9abc58126ad372e47c82710726372c8f14fc39f8646129b3d27d11ed4d9647586531f9e4d029b1cc9f04a632729b0cfc521114d7e23884891da9429620790a4a6bb379c844535b910a3b627eacea31fa94d6668c8d1b05c60bac76953578af63b629aac6cf23a14d4e3cc88f8a6a31e143cb93509d17240447f88591d1640129a8c8e91daa4544238909ca69f3c6c226906b11f14d3620088f0a6970ae488082ff05c63b4a9a4c37b06e63b5a9a3c06d01fa06b29a2d15111de3b540bd84e521014d0e27584e51da94d06475920112fe47f2801c8e7005e088402d9002a67f04e4892533d901620447e7533b86d223e299cc27705fd4cde9128e4924353ed647781ab224a03ac07f8fb4a66b23bc0c38f5ea4a323e465a9251266731741118c5ea6632d4c0a08b50a65f1f9c957532d9c864cb2881c56f22054cb67209134a1473c1447c525198ce3e2463e8cdb192249446539199238e34ac66c8db09e9f3d3c85188eea65723a486391eaa6531a7c86888ef04123d32993d0331e5a41da992cf2501261352991c21f20694c862dd85b91db13ac6758908ca63f08748f250bfa17e23da98ec8f904f241ca98dc32f263309e41c951cb90a21e1c36b91caa2db01ac8b6531791d2112c98ac47723e54c4e47b844b08a6239c47c8f3580663cd27f4c7e51fd14c4685a8900a31f2d4c8c78b50a27b23dc13c9064a273244407c9138a04f17c42f59027227a489a987d28308664152986d28301ce03d407b88e7218610cc704530b842e3e7a984c8e90d02454484e530791d21a048a89062a60b11dc47353038122068a980c9ed250627ba97fcc9f193a4bec37c8493093a3b5297ecd5d1e5a356a97dcc9f193a4b9437989049fd344443f192271fd223da97ccb21021e2c7a97bc8e71e36017c74886db11f144868908e1d1dc5448611b91209fa71e847e952f589b6427e04380831da5406680c909ea5e723ac33391950a7e155483052f191d6046470c8e2523fa10fc91852ef9dd24172975c0eb25d64bb670d8ed6a5d703ac7f38f4ca0e723e402d9072a5d323fc42787e1211945b6792807322da1352973caa301462a82972cc9f0dfe3272971cc71048631ba711d0891c4640aa839d07311f1391e72392d4a5c3240447f88e310b641dc41c9094a5bf152c2a788e700e6069296ece5b1cb2487a72bce5b1cae486a72ece5d1f8d3f567228fd4a5b71f8c82652d99cc2489296bd0c3209d4b564738f15130e47c28afc2ff246237c48af52d383664b4642d9134a59f43d44309134a59b06b49158dbd1fcd4a1678d9284a5931f6496452cb82fa06b2964c7df1db14b1e79280731d214b160be81aaa58743ec0bd917aa583216c476514d89024532952d2a511fd4afe79690d8a57b346494f8d1aa577357482e8d5aa56b3c6c02f80572569415e82b88e6a5733b6430585ad243d4ade07781569d6f423475b9004a56b3a4436788f8a55b3b6483092aca5671e04958c81f116941be47f876720dd4abe13f88f6a55b215c6d45057886a415a946c22324094a7e3d6929e9bdf37bc815519591d610cc8ba503d81de06ba7b1c33f066a3b5a955d2050db64aaa76fcd5d1052356a8cbc8eb1dae430c19a92289e1f3b447878f7b1f0a2c548cb8f8116823e0c7c58edf1f0e2c5c5968b471e263dfc5998b491e462d8c7368f63207a2d7c8ce8bb7176646545e68bc9178a39448d791b1238246cc8dc91a51c7645249464fe1909e1f747f0528da3263bec77e8c6b18d2319c63f8c7b18ee32546488c8d1e4e32b4654928ca55742948f8928320c94aa61f183f912021a7c46a8f52a54f40c447752a590ae1f6491152a3a50648a2950c2251da54a7e3d58ed4a53b23bc7d5921ea53737c47695299892a3b5294bc2ed05e2240a947cc9f0df23272927cc8118fa493c94752958fae4a4e42b9094a523215c441528f992a32446558ca7251b3e24945d1c719b633649288db11a564662944ce831da9455634e86a322a94a1e480869f11dd4a162eb8156a50700d421b88e6a503393c76a527f8eae3b5293ec8eb007649ee1a29226a4f30af43b288fea4ef322c6524f09991632828dfcc6318e53db67b68c789df3318c63c51a3a3463be28dbd1b71df147065e091c0a02340448df5253978246fa8cdd19b1751395672a8ba8a32b466c5d75045a08a2d5a785cb3d16ad3e0e59e8b5c9b432c445924f8196222caa7bccf791f0146d68da8f6d9eda46ee8dd91a3a346411e8239011a02240f681e919ba082466a70ace151b4141068209045a08a3b4676891971f05409634b9024a32f465c78591949e1f3c3c92951c9a3923c227b9d1c91ee53c368e48f0ca4eb472492951b5a39246d27b6d1c91ed946ee8e491baa34747248d15047a392411a808d1c92021) (ReplayFast.packedGroup 6 0x434447688ef28fe50bca4094850fb623aaa42c8e911de0794a1581ad00ee520e9ae90fb218e37c4840535d9bd24d72a40d1851db22214458547f83ca51faa3ec8dd0d2a10041fd8f53203a1a7c86888ed11de0794a3e942f28ff4b7c475942b217951f684a885711764614458547b91ee15242ab88eb11ce0d1479a547991ce23dc78d898523da3c546f982231da637947cd54778a3211dc26a4f359e6a23da98bc8e90a324c5a78bd42f1e2d51d65a08b43166e4be46d054738cd21352956c90111a24ab2a36c8e90a3e1a5ca365375919e4dd2a38cef51dad51be3c788e8a8db1e3c8f9546b9a52394e7298d5ea8d33e14a1e536da6da23baa33d1cd2111519649c84e0a333088411188e713063c529c2cb530b662d429ddd1b92352300482493bb2709467e66d919f1b624662a31c8e90a364c5aa30c47b1da94db69b68ed8a8bf1d4c3ac8ed49ec323dc47c82231ec14cce4c784dca77b4ef499988e6a33334ac8cc545d96424d5c58f517d8ab6155c8be9226a433217c4414e4189aa390426b521d91da48744d29218a8b71b5496353a3a13e4e8a8abcebb22ae4362a2cc06900ee4a6a7b8cd2b1ee234a472954578f021bd490b54559d2e1eb476a5453a0322c7aa28c1d323d544ce24c9132a89f23fc4259446a89b0b44836544ba85e0e544555449910e43d2899c4a72266427aa23c8ff0fce1d9c84654459e4a11e40d4544388ee23a2a20d1f3286a4272858c8e90f020b548584fe7a82a239a810d23104b240826ddcdbb1fcd50fe3f3932f20c93e1e88883bf21193c8e47886651f3d41e6475866920f13c3e2f5834111d54c06478868124754a2e48088590f5a50464448ff29b7f05846df8156a7e303f49f8540fa81e5044945524fa81e50449275251a81e5044928540da81a5044980940f1e1d46d6a069301236946eea0693012375411ea069301208d4106980940d20813b46a0693011da13dfe7bf8f22a0773dfc81d51c9a60247227b9d3011ee537d69808df4a25f4c048974f81a81a3e02786cf0d1f0d49d698092749edb50349808f6ca33f50448cf4da1a81a36828ccd40f2331394ea078e529b6350446d8514ba822452a822d301281a4112808d40d260240428d1d301281a468a8cdd301281a466aa1ed40d162950eea068b169e273c4c599515985a24564a1b4dbf9c5236fc76b54398cca45d2a1bc2d505a622aaa1ace4528673a7476a54318cce47740bd90d111da216c87a9134a85f21341cd88fea85b3f141dd9222a857157c07d88e69fc73f8c94188eaa85342d448086a30d3e23b47e488eea5db38ac9764f379f9e3cdc7a54dad82ae057c6d68dc31205509e47491512459509647886572155508e475803324f54d46474868926a150864259386a83f1bdc3778904a83b19a4a0a541b865e3b5aa0cc90110b648ba7f3ce2f1fcd505e24385510c5d505623b843309a9504e64f86fd19393e9e2198fa69e1303940798ed69f2747147c993b11e11373e6d28dcf12053dd63c28f19912222b298ec1df21794cee99d931c9e2f3c9431693a4a3bb061c8ee88ee9eff3c4c7bf8b39166e3c5c58f894b16413c369808f0d157a2aec78c8f74a76332cc9d88cb4a82333ec9258cfca81f35547ed8d529e273c4ca06cb0b02022c32980c9ef13da4c0421f88ea9e2f2cc478b4f75a4ea3dd2999d333275223daa05c5450a8206b2a04ce9b1da9501e7428e811d21501621e84d4a80723ac219854b23f139767928e5d258d5006915891f1e894ed699893b511dd3afe47588ff0cd245dc8fe8ebf21294ffe42c9222a30f216c8c353fd94de427c53853fb98ba08a462f53f79f9e4fda8bfd17f11dd4fe631c93f7a6fe3d329fac9a1115d36ae8368dab23d54c8e07b833f26454fce1118e90a7e301cc0d1514f80be10cc8a7843d11ee10cc4738073087e10cc473822123bd4b2e07592caa12f425c4af91e6a7df23ac29f91949ccb399496a52ada55a24029f6caa309da2a829f5cff127d348cc726921ea7cf392c727902ea7cb46846ae83811ab54f8e473914d1fea4b549f0c40f1da94f7e47793dd9fe2487a9edc0ef23054f669ab921aa7af42544d49004a7ab039c96553d39c363d329e8c1810c4e06a27b2d0b51ec93ac67558eb0a79f0d8409f815aa79b04e407581609dc73b8c48153cb8aaa1b6490352c581d64b1299fc8ef03124cfa9e1c7e127854f266ae92ef1ab54f1e66a828519a54bbe9778f2ca78b09cc48153c38ca6216c4238882a7834b5447c53b386da4eca9dfcc7112c231ba9decc5d045e317a9ddcba323ba2e929dccaa309d22a829dbcb2126fe2c7a9dacb531f562d4280ac159202a04e476b4ebf9d7e3b629d9c33b072e03fc99153b1993e258c64e53af9e0610447b353ad81ea068a9d5c8f908a24d529d4cc5d0daa317a9d3c6d3240d3d5e47c88e70db63d5a9d2c0ef03453aee75d90d8a5734ae44774ebb9d763fca9d1c3ad21114e865908f37163d4e7e638823f18dd4e76204840312094e5e78d9383272d3cc63438f30a7373c0c2098f66a733431c9c953978a0a41b29cad06d128203229c9d091124a47aa9c8d3830f161e3c858d0b111f1384e16682d71da54d2647b827507264d246e78e131f354e3e64f825719394e361978392a6fb2f149be538b91da473484483b11da54e2645589a711654e1e4448685115d)))) (q (q (q (ReplayFast.packedGroup 6 0x794480817b217a06b4a1780772902215c75b90950eba3ad4959d22f20430bac81054218d2a2644a4285eb11d6148c47b85ef068a3cd447385250a3223a41fd86b51fee0b4413b82ff12de240446e942108da131c26184b109024a7c95992d128aa211c896817b11de222475d93dca8ab17ac475869508fe3c942f78ff712022374802945510b207940bd914d27aa06b444380f711624364796882307254ace48088e7090223dc475834523ba44b48468eb7200a21648a68887256622c440e85cf230a490c73387f323de49c47b0512d92021204236929f08fe3c94a1788471e66069c0f280f711de222494590d91d7645349778ff1072648cc4118e9d1e61508634a8991290a17ac475852311ee17bc1a28f3511ce149428c88e907f61ad47fb82d104ee0bfc4b7890111ba5084a178849108e212c8968e3728123734933913d043e08741118e91240a133c25c9021261e23b4968885b28323ce47338ff31d6a4d6a987c8eb1202489c98780e7261a042c1ae8ecf0726222495f52d1a5a223b2810c2e3253e3b9c76952679b9a212c42388490d2a2644473942f11ee17ac47585ef068a1ad47fb890104ee149428b851911ba10dc015803b1d2247c493390210f5e4a7c82cc40908064162810c84b108e2124a17890111d20b44a248ecf11124a2c810840f0b5a3b5490f8eef03ca4b0a767c8e905a223bc0f2817b21f23b3c8bd80ab21f637c417090812416370c966526791ee00e41a2890104ee23a416891dd1c9e399c94f902111de4cd40f290f90c4206a4028926700ee02ac7b0825d21f60e4c6f8908105c237246e750219202222486c905d06d20e4a71bc9011e36173c2df90f911de22249458f31286748cc9f49432a1f323a40f290f8a25b211c4248695132217ac475852311ee0d1479a88e70d6a149428c88e905a209dc17f896f1202145c46e8eed220237946f48de705ca0ba47cd92312812088c21b802b007200ec78d85bf088e3c548968e4f1cce3b5444390d91d763fcc76c886d1056136471b9058a25b2404a24912d23af23bc444921ea25b23a4896809f23ae240aa24c849120223b488a885b09b251247f95421932252142f588eb0a4623dc1a285250a3223a41fd86b505a209dc17f896f12022374a10945503ca408478d91ed21f236e404f8de51bd2379c1729231005600e448191d711da216c80284bb2269475e856820302f6071a810c51911d2079429188f7068a3cd429282d104ee0bfca048de500be43e2a04c8e7281223daa2ac69511de4dd444485c1243d50864c894850bd623ac29188f7068a3cd4292851911d20fec35a82d104ee0bfc4b789012842079447794550b9e4dd2a10c695132252142f588eb0a4623dc1a28f3511ce4774a1085250a3223a41fd82d104ee0bfc4b789010a2e23748108f1b0b9e475c83691ed115622c49ba806900ee37cc74d8ed31dda37946f48f9b2462088c21b8f151c9e399c76a8f5f1cfa188c26c900524da38dc42d84aca0431a544c894850bd623ac29188f7068a3cd447385250a3223a41fd86b51fee0b4413b82ff12de2374a2a902121f23794a04cf9b2462088c21b8e90a8ab240446e869511de4dd4444928b0b8222bc91993e91d3a3b547408e7d240a3adc7339184a04323dc1a28f35120223a41689021200a425426787570eba5154756502191ee0d1479a885910ae216c476902123e23ab47278e67211a46143ae88ab281222c2810c8f7068a3cd447388e905a210dc9879021227a04240858dcd1bca087496692b985c243eaa10c695132252142f588eb0a4623dc2f783451e6a239c292851911d20fec35a8ff705a209dc17f896f1202237431794212572521ca3c885910b623b489b8f1b291210dc8109227227a37940cf821d2655522631791f11d5a393c733908d230a1d747de947b910e3b5289bc8eb11d241b48f690f9033e36e404f82e52456489c01c90aca8f3148c28c88e905a2149447b827705fe25bca4286b50bde0fec2f588eb068a3cd434a89910c5e50847fb92b9290e377448088dd1e92401426787570eba3ab478d85cf20da3ef403b8887250251e2756ce9123e23ab47339480a90f24044c885250a32237442b8eb71e92133c3ab875d28ab3ad49178ea105d63b5487c8e4f1e3647c295cc9010d2a23bc9ba88890c162074411880f25720e4c42b905d20cd508647385eb1fee240446e86950332079491388ef086e4dd444494210c1a207440785cf2572501ca2a8ebaa90b5214292851911d2148c47b82d104ee0bfc4b789011322237434a92a7290e23ac87488e7280610cc88884011ea650a434f90d111de1f848fd901d00be23b487c8de5226e3e6c10f937ea1d343a44745487a90e2644a4286951096146447488f728fa11fc31791dd0a4a148c168827705fe25bc48088dd254e51eca1486a30d3e4d74477805f21f1521e28c88e911ee1a54292852305a209dc17f896f120223744c8947b0d721a8c34f948311da23bc03b90aea8f710047a9548391d24a9c7a9901d28521a7c868948311dd4a9e0f781e5254d51f647380f528f9521628c88e911ee5214a3d85450a8614ec47388eb28fb0164a3e54858aba017c2b0854d11ce23aca3ec033044201cc8ef547b8a46149428c88e911ee0b4413b82ff12de2404a3d899128fa100447488dd0d2a3d4c80e94290d3e) (ReplayFast.packedGroup 6 0x239c21a869f0b82171c2e78e8b280e4a7a745c8e90c1618bc33d8f25014647aaa28c80f230a4a469649290a53f1a5446e8889116217042f58ff7102e207c47c88af2706208c34f876711d2079494f90e911ce10d4a288f8707d60fec74592a5200a42347e2885b1b963c940358eac9b9723ac47688e903ca23e48368dab23d6372c02a81cd013242b47a64ead911222c42e785c70b8222bc75684d8a8a3237434a8889115e4e0c458881f11f223a40f290e911ce10d42e785c70b821a7c3b394511e4a01ac1f583fb09b23a2c952908d1d5b50d4756867a9cbf44b428c8991109a2124423884b1cbe4dd475d88dd1e621d9c9538ff107f64a92953c5eb11d623a40f286951112443494fc69f23ba50c474e867aa8a323a40f2945103513aee34a88dd11d217ac475869f0ece0fec9528ff123ae477407794209fcb44447879222a6eb26442e98e5f8d2a237434f84011ea544b64c885250a3223dc896876b056e0ae415482af07d6240472f937511d617ac7f28ebb11d223bc86385eb11ba1a54426884910964a7c953910f1da64cac8f68eef1e4a01cc78d943111ce4b7c21990f3280623b47e492409d7723ac2f588dd0d2a1a7c2008f52a6eb146447481f30a3214944c8912d0ed623dc15b82a9055e0fac4808e5f26ea212c423884d0d2a3aec477869f25663fc48eb91dd1cc14ace48088dd10ae488c75a90669d77212c424884d12021464474852511ba1a5475d90fb1dde50c4730c0ef03554dd647488dd0d2a50dc458900526ea426c42d88ef11da431c87c817b03ca05349054f21813a3c827f2c8dd0d2a22c48029375213622ec42d88ed11d223bc8638f531f9207840bd90809fdb22c445b9004a54351fc4764df39176401272fd12d11ee207c47c85190a4a264415483eb120223a416885d30d2a2374474881f11f210047a9869f11de017c87c53eb9f2e467c66c92aba38e3e549d88ca29d7750dc887884d109601a40f28ebaa1cf23a40f990e6a53f23a40f28069253d44b61f5912ca53f23a40c2809b253e424275dc18503513c663c08f18a2bb12c425c91f09bbb47a449f906ca90b25bc17f512d91ee09fc89688dd1202521447c881f11ee1494291851911d2264434a82ff27063b14a1b8f31110a221ca178849108e212c47781e528623774473845122ba06a47928069221e3bb476a8ebb0d6a0d1495580ef21794aae473845111da43d49688e4f0b924aaa8aec8eb0bd64b7c219915d0bb5377628c88e911de07940398f32a25b2404a4288f9103e23dc28c88e91322149446e8695225a50dc9ba88ef03ca37749f585eb11d609fc1a28e5f11ce01cc01990bf23d641946f28df32541397e47b85190a4a2644a4288f9225a4fac2f588eb068a09fc474881f12024dd447781e511ba1a54a1b8e5f1fda3f9272fc69511ba521447c881f11ee44b445888ab1d362644480851911d250dc29293eb04fe0fec883914d0f263b542f588eb068a1ad47fb937511de079486b8ddd2862221428b8e5f23d639846f992b32902215c75b948327aa133c3d7905923e2155c2af9454a567157436c92ab1d22393c21b862f246241940d48de51bc63b4a72fc8f711d60d1413f89011e4a01dc81094831cc23b6436c855d1d2210dc07792269cc3150c20792aaa20f21643ab9004a907240442b922f1d6a42529f5c8dd0d2a207c474943712024dd447788b111563a6c3c9943127d601dc46e86950802520aa01c9510bb54fae474937511de079434a88dd1162426ca1b906d27d6053489253eb91ba50a42008f52a53f05540d2512d9202207c291851911d2264429288dd0d2a50bc4248847109644b4953929f28521ae4351869f21a223b4477947f27d63b1445690d70f02176c873910d11ce23aca01843310d6457476590e3220e1eb481090f9229a01dc97b91e4a7d71464474869511ba264495385252136420446e88e9254e212ca178f3322f602b4a41529f8d2a23744748901254e212440f929f110a221c44488ef28623ccc75d807308a2239a75dc84b108e50bc79981ab00e6239c2af85db01de457421988eaa53f1a5446e88e912024a9c4258847109250bc40f8ec5115a1e0494f8ff31d7621ac42c885b1daa23b483d90bd27d623ba94fc8e9253e408403b91eb03524774a18902f09da23ba896c84b108e2124a178901103e1464474899111ba1a5435a912d11da216c73088ad1fe641dc3c0929f204243d499b807725a2397c8ee93e903ca06a2730c90111da216c4258847109250bc46e8885110e222487a88ef25a248940f294311cc206a476c80771d7a4aca896c5eb11d63fdc425942f120223a446e8695225a03bc475834510962124a178901103e489ca1194212506239c0bd845111de22249458f310f02453476a93e723e144b62de942b284247740bd91d6a84306ac49a81a6a90b23dc291851911d2264429288dd0d2a0b4413b82ff12de2404a4285eb0d6a23ac1fd83451e6a239ca1085bd0b8e50ac2ab855d0a8644b48ee93dd28aa23bc9ba888925163cc44249432a7bb240416888ed10b64f54a17884927ba079449a88ef263e22248108ff2a7ab520480290951d7212ec91253dd920223b442d942f1092069403b9021245e3fcc44288871db243d475e9224a25b24048eb945511da4b4442d84bd097612c425c8497200a212494f9448a8ab)) (q (ReplayFast.packedGroup 6 0x47ca96bc36d06c2430c76b92d71c2e48aa939d2730ad13aee15891e4a6eb255c0d34ead88a647ca6e5c05f20d54a7e34b85190d9945ee8bd9152a12f23e47148e33212d379e6f3929a9c5b43d426d50d39d4a43d29abcef526ad4db678d936c9d0b23847cf4e81a26642229ecd3d911d94fa67fb816f1f3d4db63ce80bb23e53a2e7db8160a6c3490471890809bf344946fc9240a77f32249df8c86a58f426c456502fa05e23baa44c3ad055647fa95bcff70bde17d4475805f256d4e660b880ef20d5384e47490f91c260b5c0349398a05f222434f902ea81f23ac21a843711ee44fe1a592269f1b073c0b05287878a0f2494353c585024f12763cec71fe5466e435858d24353efe1b788f89fdb23a43ce9426a13f1d5c25184da9e273c4c5a5543b9e262d22786cf0d28753f662928fd911e14bc608692f0a7f33f149fc51219c4a4482975ce1125d54ca63519328a27344e4475518fa31e23a2a1fd111287d513e32e944ea20f441c47f53d1a85e4f4272ec0731cb94fbe33393eea6e301ac9b852f780ae4bda8e5c75923954d3e225934ea32b199c8ca5457911a515a7c3c84d1f0d5006a0088eaa7eb4fd44595393a72623a2942c10125093f862b18fe0a7374e6c4735131a26244929d4c8db2119516e40a88aaa2873234647914319113dae47885f50cae3e7a9e3c44d23e545069de914111f1463e28c847923e53f7647580ef1fb95146a2888e8a87b3c94035946c9c1741c470581569f0b50bc1ea909b1161369e4788523281723c434e923aa2bb23fc3f386652119512647885230cce3e7a948c52309a942c632686cc9d5323c43268f3f8d4648ea999d33309a94eae47c878b2755461e8c388fea5bf1a5480988aaa27744ec47552a1974647745d2539991d207949cc546791da05eca3352d7a5ae23b2a15c97907253a6e7de8e9b115537766ee88e8a1d33f141de9004a25b44b41f589009e1f4444787908ca8ff21344259420a287321c9df91bea8a307949954e5f99b2467a896d12d0a3223a44c885251cbe23bca28884d1092211c425914328fe43a4443942b0d464344950542b83ca50ac4758f1d25bd50ae0f2876711ba50ac85e88ed10b6395c9648ed91e7250848ee90cd1d7a0f9c86d50e991d2212c0f2884d11ba1a5440788851d8a22b43c08e9711f243a4473855f217a23b4351885b07d63fcaa3fc51911d207943b3899128624b7ca3f88eb11da50ac0d486a310b643d48918fc100e63cfc26c51439cbe23bc28c88e928a2212c0f28849109a44b44c888dd0d2a450c754880f110a22b48589431221942c634a88dd0a3223a4442880f1d8a26448a1884b03ca2134292878111f243a44738435216243440779420a1633a5c28c88e903ca1494858884b0a32237447481e5109a2644792806b01de4a4485e91dd07d65122948c0ef28413aa646e86951d52221c94888f9103e1e0445652919d5244b44c88e5f11de1464a2885250a2e148494888dd11d21d9c42688471096450c44382d103ca43a447384471e3641b488690d123ba05ec476885b21de43348ae8ed90af224143d383eb1fe545762be8ebd120a1e9c87852918a32149447482d103ca43a442387671322237494890d123ba05ec96888ed22ba216c8668e6325923b6479c8ebd07ce3a82948c84b1322450c426910c9d5344b44c891431cbe23bc28c88e928a2212c0f28849109a50c488654519cbe3004477912d0ece148c28c88e91322149428b852111ba1a54a2888b1286e22ac74d88851d521b042f285ef0bd630e447592912816369c476885b07f6401296cc8ed10b64b649684da791d250dc4588885259207946d38ae51e1a50ec7898abd25ce49d47bd8f85287a2cbc5a58b39168a2d943ec87df231e2d7c7c8903b278e23ac6b288ab1d361d9c6938f991b0a4be45948b4116b63e3c5db8f6b17622f3c728945b11ce4e6c9d484352366427c1fd93e3229a35ec8028fed196a3efc42d88bd1172357487c906d17ae3dbc68d8dd31bb201ac82190dd27fa2a248dc91a1208a466c8c98f8d18d62eb489f8bcb178e31fc82491c3234e469471d8efb1dfa31a46338c7b192e3c9ca0791b724a62ef42e89488a27f31c489f86e7088e4b1a84fc3fb220d516e474943721cd3efe95a88e6a8171d9c46e83fb21194a463b388e911ba1a54948942b11ce502c441885710b63efc476817b03ca01cc0d6540b91d24b240f2807321d223e43c9943128153aa6a28912d1322237434a88b10ece237434a8ea911760fec8024ea988023d4a948c5430aba4a44a4054519cbe23bc89687670a3223a44c8852511ba207ca2888f905a2174c754854311ce07948744ea9903e23e413d88e905a223743b3882311de1a5475488e7086a07942008f53203a50a486888ed28b63c6c83691ed1e4a01ac03b80a107f61364802909f26c1516e47788f91d52239c47481e5086a017c474906d28b64282754c8e900e601646ee4e5fa25a1d9c28c88e91322149446e869511121a7c72f88b1115e207440b8823101e207c9c188f904f6514475485ad1d164b749b691d727d248cc8a188ed1cce3a742008f531fee17ac2e783fb211a441c8888ed507263a04742920501ea434c02c922b1c5a428411690c29d171a5446e869f1d1610047a94e8b91ba1a5444488af270622c43b39451103e23e447481e521d2) (ReplayFast.packedGroup 6 0x47868f09090a9673edca5880ed21d947864a191e0a9633edc76b835f02b552be1fd83eb11fe240446e884b28f7441ca3d9266a95b529c8cf54aba4da2a827b4cf831f1652a45e291c323563beca4e919f294e3bf471d91bd17fe494c9988f0b1ca946d602b8156a49f23fc1fe88f0a8d33f3c2d551439fee17d40b080f111d5465e47f87e52515370647588e700663d446e09196a28345048a1548ba91651a2961d2c3249d49469619250a81b522c8a092c328194a86950948b228246d28ddd2a1291646ea823d2a12916411a820d48b20813b46a458ed09ef3522c7bc4ef7a2823bda8dfd141237d3db6950948b1ed93be68a08ef8a08b522c8225011a9164a8480851a3a542522c8d151b3a28246ca72ad2a11ca940ee81d92a11ed138fe950903b1c7d52a69508baca94f450463354a5a586335a789cf1316c53c367868b2ea9473c4c5b254a1a5422ec2a4fd2a1176952768a08c689e63450463553f7a586336279bd2c319b536d67868b2ca4db2a8c973926c9b6f239c6db8db4a03303c4913505b8d1a416a71bcc81234e467a8b2c06722c94efe2ae85431db1412e34d904aa33f4b0c6408c7d192e32ac7c48f29233e493c66c93bf1c6d4fbe0778fb8a67b01ac0d65033a2220e4a8aed15d0ebe23fa8bdd17b035152660bd8f2a9bdf37bc7a6500ba48e228c34a86970d06442c477805f2016055c08080ef01fe03f47db88e729324adc819933d11d940ce47792b7206624044058ef310223b64475817b0cc64fbca4d88ff20320eac79b93f72652072491b8fd905a247b2819c80b1de6204476c88eb20660e9c99e88ed02f6081c9fb949aa67b202c77988111db223ac99e949b91d6198c8075033a32a23faa4cc68311de1a54923910b0d22017c0ab80ff1f6e03bc475900b027230045de88a91b0a1a5c44f88a511460fec47f8665293223b4993931b11ee4f5c42d83eb12015266a458f0d1e2640ec95091411af623fc885813900be055c07f92fd1aca3da45b5933116c639b45da8bcd1ca203bc59b8abd25ce49d47bd9469165e2d145af919d17622f248d791b91dee03f44738fb711d63e64a298b2916822d6c7c58bad178a46c48d28f0118d6526447b8c8926364b8c9269033264e31fc7b78bd7192a43748e18e3b1dfe31a463d8c91195a3ca48d0843322820b442008c391dfa319c63b8c8d29364fac69382fd1e6241b2a4dcd191a360bcc1758e12a933017c0ab80ef11d623fc3329446a92f29bc49d8a70a8a7514c5905495991a4fae96193eaa217017c0ad543b83e603bc6e54f9391e205bc9015277a4ee3e4a9c2cf0d29164a848a092c3165a2d145af919d17622f248248f731ef651a45948b4116b63e2c5d68bc5238646ac77d8c6911de30049738e3b23923bf47bc8c671b4231f47858c911caa32b49298f29236e3be464693eb99524faa7bfc7b51c823f4a7cac8ef013642027bac6891ee94526786903b1e264a848a092c316c639b45da8bcd1c7e39448d98b39165e2d145af919d17622f248d791b9232631ac9268f8116822d6c7c58bad178a46c48d28efb18d2320464a88eb277a38ec77e8c6718fa32446568f29229231dc9d88c8d1f294ef695093bca2933c34789903b258645049508f6916c639b45da8bcd1ca246cc8a48b39165e2d145af919d17622f248d791b9232631ac63f8c951e4e23ac7c08b4116b63e2c5d68bc52362469477d8c6918f632446568f89233e33648e38ca9191a31dc6338efd1c764ef68e191c117aa395497c8da11e1540ee789903b277a23bc7bf938516d54ef6789933120753c4e7868f13165a4ef4476943b25f22cda9decf0d1e262cb4a1d8f5b167145068a088f7277a442c47c503b96c640eaa49c6190c9152467318e672199474e47f88d9108e474a854c8f10d0642a2a47c59b2506489aa46c8df0bea3e82786cf0d29172b9c7ec8ae4a7f73dcc7bd8f7d15764b9c8e4510ba2164fec4735137a7061e2c99d5479a4ce22bc9c1933aa75323fc3af93a89d933b347648da8a90f0b446ee526d89de23ba7c7cf8f26622d6a7afc82b120951ae6d8914b1a5651aa6dcc36d1f6d4c36792930c9b93148c3b08f40a2a701dc8a94dc391d21a0c477805f1c25397e21a94769c67479c719815ca43f05ec90f4f95994e328c7cb8f951cbd3ab647487991d594b0e66a828519a5487e0f1910ca57f3f6c45550939eca424c7f94ecfa2220d2c7f7530d88f2068aa08c9010d5250427dfc44d1f7d4d6e47f864f25e94c3e4558ec3115d499e45789ab116141c68f98e832881381670c81571c0a41c29d6c06d275938de63b91c71926329a845d3830f6e422ca4250518ed241427b0c8e1115549c6474878d1d5945868b0862ea86723fc3ab84db1d2a3e729eec75f11ed4a2e47f88db0ec6423293dd27b11ed515613a8902a7af4f5c47f537791fe1f6c9bb5059a7a63eda985cfd91fee4c2a855c65b21e642ac98853d591d6430ca0051cda00a3f148e652f591fe216c46a9004a16b082485a88ed0d5a24028e6c8ed2112473497a5483a7f218d4476513f91d600cc89f4e61a7060b441698ffd11f14ace0688fa2a157084c7ec865b11aa42ac87988ef0d5a08244765357a6ae446aa14c2111fee50a47a950f39fb2084c91d52a7901a1e2c45a53d39b764f4a798c6651e4a01ac948c7632521510e78d805f2886))) (q (q (ReplayFast.packedGroup 6 0x12a425592faa6fb3c4c736949f179a40ec82191ad23663d6c6da8b4716be4674a508bc92092469477d949d1902469c59b91fb168215c42b78b5b25f63e2c9be919eaa33221440588b2aa2f203440d8ed8aa2b1a0ca5c5513a1360f4c45854cd91e217ac34a8f52a3cb479499551bd83ca017c9e792eb2a154ace2f5869525654a4e76c8fcb25255426892950922fd468e44b83eb1fe5375e0f3809f027a4902a67cc81192a05c41c38b371ab646848cf94cf27094d269a48dd69f133c2c72a8b5b1f1652a45e391c123563beca4e8c81192a32ac7c48f371ed24684808cd5d2342356c95d882f27364e8480891a3237a3bf4a538c7d1df2324464694cca9bf4edca6f504591fe411472a91c11c763bf4a538c7d24da46dc929904717ae2cdc42d859d2129438647f8ed528be4382a88c1f3272147a68f5892323d1543e47886650bea40c2a86c8e70e161c3c38f918123dd493e46788cb249d521e02f9486a7971f8440d93caa36b03f48da550b86d207946e5805f263603fc07594b0aa1337840a48ddca9e323e465994f0a123079407e81a500ae42440e790eca9330794a4c4fad9fb6079c778881b1f5a23e40ad931b1f6d541e13c90a09f2f3e247cb93b1194d44de89b95051fb63d82809c75328be404c44888aeaa0b07cc7fb80fd2369540e13c836907253c860f981a2a7db4fb479054fda9fa10044784f8d9e5a0e4a91ccf53132248e2a7ec3fb03e653f2875cf7b2915532e9b1919ea9fb53f4a5788eb1e4a532c85788eea99723fc1fa94cb225a199c46e83eb1202100485454cb9e4a23aca5783f529fa49ac8578f1711de05c4a1d88f929720fac48053a78fbe4e9a9edc8eb07120d941ae911ca0fb23fc327907c9efb3dcc7be4eaba3ba43448eb54bd902a52f2935c683215e23baa7ec1f311da23fc46e94af11d60fac200890129fa3aa40779122a9fb23b41f589010d4623fc327885b265a10041fa88dd295e23ac79286830d2a03bc0b8943b11f2448c91b94fd096a39fc3b3875725b24b449128ed523ba4cd444387811d4206a4310883f1d7a50bc935909511663aac92154fd91da53f41f589010d4623fc327840107ea2374a5788eb0d2a03bc8919237177a2dac34188ef26622ce42808abd25ce49d47bd948b1e1a2d145af919d29422f2461c8c0117aa3c4c736949f179a410c8dc91931e6205c4a1d8cb311f240ec8c891b310b64cb46c28d7b1f323dbc86e8d2722263c949ed92f51e723594a178e87108e2294453889b222206a47e092bd1fe650c45448e9f251e47247bc8f81168238dc8d08d5b27920e149bd903502ae239c36d94caa24723b435188ff10b6193c2639123285e4bd28a1c5ef228543c602f94d6a7b73fdc9ed86b10d2a03bc34188ef0a0223fc32788dd1e4a4bd479c942f1d0e229c44d8841107206a487894311d3e43ac7c691e0a287015c8a181cf23c154063cf8ff2a9ff434448054fda9fa23ac0f98f16a9fb23fc46e88ed230e0fac4804edba3023b6a9d5c8f9103e4eaaa7dd4bd11f14ee678593b924d953e6659919ea7bf23bc444884727bd53de33f92a8a71742e410a92369f2b23bc10390811f2a02849c554f59fee1aec7c39226a0ff015c83f54f391e2196c7cf53b9a77246daa78d28f233d53be478865b1ea553b602b94eb91d603c401690191c0a3d1280cc8eb005a4062a74cfd901a248ea8a1c0572285539e1b68361218541564759055244e03cc86154e583e64f6a745c333067a3c24745549598ee52548d054e3a7061e2c6ee805f11f153767e994dca9c323c4351864b2475413e827895920bd537e9c291a0a6334c641b1835d218541f642d93d6a9bb240486c922f110e219476a502791d600b481352b18f164ac29eed111068a4f7479d54d9855a0ad48634eb191ee00ec89e5247a026535476a53b99caa494a7becf7b1efa2af49dc91c8a9b73de46d054af9e4a11fc23c88e7295e23e402c94db248e3ac4a6c88f09d631a44a6dd4db08fe239ca5788f900b211e479281f129b1536ea578f2508fe11bc2428479131a0fec1f5890107ea23fc47888d511ce23e402c884b220e3b544438e9b115e3f6c74e94db11ee1d9ca2392a51d6223aca6e94d720fa174c7cf54dd91e23f6c47394dd03ce03c40b888ef02ba1a7c9909232a9bb174ca5f54db91f201641689074a26344c447754d79fb2535aa6cc0d72899535e168906ca987530c47854d5910e22baa69c8f10a46235c754513994de44cc5384e859d0a23c2818d03111e138ce47c83611c6540c646790309c1308b48ef514ba4ee34a4a52914aa04f23ac7fc90271c12047c89c537da9524df4a5354d1a5ce2ffaa67d413274153366548ca3238e47147b8d3f7294a36c48a58f70a9973c6c90a54af87ea52ba9bdc05720f949b677c8c93228232b493652cf91da4b3c76a526d9e524faa790caa11e4249b49bd507d82e241f2a64c0a921013e0e82491b117ae2f147ad94a91b423e0c7c554c79df65272a62c7610e421ee2742c5231d09530e2f594be9e432a8c7908aa0a98323c4470900ca97f23c446e912d1f3d38de59c88eb16b63e2ca548bc523624ef48d28e3b1df63bf4a4e94a71c6d52b677e94aca97b1e2c7b054bb9f1652a2a5cc8cf1112499aa57c401295d51ee47f88cb28f552be314898d090a11bca5788f0a96f38eca5acefd294d) (ReplayFast.packedGroup 6 0x3c9434f8683111242a47ec8517096213248788a71151223e46598f7d2972522c4238f0d276a4edc5a28f1316522d7c7368b41233a527c5ad94a1179a3e2c5e494a9235e2f148d691b1236646a48c98f3125f63a3c8198bd7238646ac77d949d1902469c8cf8f69294e368477e8f791c7653448e4503391fe3ce499390329d1f3f6c0a98ec520d94bee4be88ff193e3274a09928f25f61bcc8a6885924463fcc2c68fcb1d1e3b6a782d4fd11fe0fd407e80ef02024784240846d12fa23c47f783eb03e6548492786631e4a148c17e82f91fa642a49c891eb20da23bc3dc8f1b00be05240bd80a311f23c1491d9217220e4384443937ca42f25f4423889b1fe64364435885923ee453490b94570e02459c8f74f058be6179c47f866321721a9c358912528f6426c4238f05101a54347e591cf1db147861fa952129fa23c47f794af11fe530c0f98f2511ce541407e8369034623e4a17951511de05ec8f04fefa95e53f447f83f5298607cc5b58d85157a35eca90924f1f3223c43318c39177a40ec792903111de300497393311e2639b4a4f8bcd1ca246cc7f79275271648dc7bd86a321a2522c4768bd71bae3c348579043166e46e45a2919316be3cc48ce94a1179241248d28efb293a32048d391231aca0fac7b790dd1f1a133425a8e7f0ec61d9c5448a711a4e23dc64491c9192a3de47c0947516b63e2ca548bc5238638ec77e94a718fa32446568f29295a478423692bd2772521c02f906b01aa0334808816d2212356ca4a53b9a9fa23fca578bbd187223c43319521157a0fd4a618b6b2062300447792e72662493c7f792370d462f5c79288ed215e448c6b28d7b1b0a3e641f58f6f21ba3e3426584cd151212d453887631a4e3c4c736949f179a410c8dc91931e6249d47bd948b1e1a2cdc5a28b5f233a52845e49049234a3beca4e8c810ece322464a91c91ef23e04a3a8b5b1f1652a45e291c31c763bf4a5390d11cfe478423692bd27721f8447c8cb3299d4ee693a8f7b29163c3459b8b4516be4674a508bc92092469477d949d18fa40ec7898e6d293e2f3472891b3208646e48c98f311902469c8fc9177082e106c2aa92bb1e06468476893b8a3c352bc79291e0a0230e1c1c28156a95b3c9447794af215e2cdc5de80fd20f6239c3f0846d257a537a972d42f10e641ec0d14f8daa42493ca7e88f10cc640c4a5788ff11de3fbc91b86a31e4a23b4857938b21a207cc7c6908d24421f848f0897d035a23b44788663020203fc9fc91faa3c307cc47380fd03594df60f98f2505fa0be49c8948721ce47ac45987b911f2239c0518705242e45327c6d521249e53f4478866311fe3fbc91b8f2521a207cc7994f7f92ca0fac92782fd05f23dfc6ee90e3029e054c7c651239e4a53f447886632a4240c447794af11fe0fd4a61924f1fde48dc35188ed215e07cc3f2907b034650bc883908d212a132c45d838b265e22cc1c88dcb236a23e4473878122994cbe408880b1d7d3fbea578bbd29fa23fc1fa94c316d623c43319521206223bc9988f131cda527c5e692e7180207cc6c28abd1af6493c7cc8c391e4a131c29185210a2e12c426484c321e2349c5388a8911f232cc7b98f7b29163c347f787e51aca0fac7b790dd23923de47c08b4716be4674a508bc9235e46e48c98f31265e23b45ea912310b61a8c9ad810101de03fc075932d1d0e4bf495e937d23414cbe61c94fd11e2198ca909031180252bc5de903b11fe0fd4a618b6b11de4cc47898e6d293e2f3472891b303e63fbc3f38c89157a12c453884c915123dcc7bd948b1e1a4b9c8e48f791f022d1c5af919d29422f248d791b923263cc49268d7b1b0a493c7cc87e507d63dbc86e8d65265e1f848888f2521e232cc47c85231a4e130c28b8521098e3f648f090af28ea11b42408b3716b64af47c18f8b234a52a477d8bc5293a533c5eb8f5b10b61a8c9ad901d1b4250bc44d8f0b034641dc7f98e55020203fc0758e71238247ec97e91031c76468497294aca99f30e460094af177a53f447f83f529862dac47793311e2639b4a4f8bcd157a3dcc7bd948b1e1a4b9c8e48f791f022d1c5af919d29422f248d791b923263cc4a3a8f25215e2cdc7c191a51df652746408c9516b63e2ca548bc52a42120423692bd207639448d9924d1af636149278f9907d63dbc86e81f311e2198c8e18e3b1dfa529c63e94cf192232b47cb8f3729be068ca179107229a221c94787811166467c7ed91a1236a4042a6fcc0111de4cc47898e6d293e2f347b98f7b29163c3497391c91ef23e045a38b5f233a52845e491af2372464c79894751f06469477d949d1902325481d8e512366493407f80eb25fa537a818c8f10d0640c28f0c8f7295e53f447f83f5298607cca90924f11e2198c79288e701fa015c87381a323c243b417a82cf059650bc6d98db7217e545497a92211da637b411e823511de3f1411d817b0132072409b923d120605e47054fef898e3c9483d951d1fdd5496a09919eaa4744443f3950311ed54861f58900aa3f211c9e550fda1fa0bfaa61c8f10cc61a54a61551da85e068aa8dcf131cda527c5e6903b208646b48d98db524ea3deca458b29168e2d7c8ce94a1179241248d28efb293a32048d38b4116b63e2ca548bc5238638ec77e94a718fa467c64b926d236e494c72a8f0b1b423de48e48a6f14e2)) (q (ReplayFast.packedGroup 6 0x44b434a8ea8a75f4ebc4734ef791d603bca1781f311da42f4477910d1dee170c2e6920311e252947b288ff07ca3aac4804f6591e2493c333923b0d3e0fac4805203a4060fb448052039dee17342e18ff7285e07cc47588ed221a477407790bd01ae3aac9018f6523ad3bdea1781f311d623b407790bd11de3bdc48093fd29ee0f9447f54f791e219fc33394f7297d4ff61f689009def23ac077942f03e623b485e88ef249e1004478867f0d3e48e29c7d38f233d48769ab921c9c7f13644c984dea8d31944a344effa1ea4b6476c50ff80e603d487f4f0198023c4c736949f1b6a2d145af919d29422f3c47792e724ea3deca458b2916822d6c7c594a9179646bc8dc8bc5236246947808f31238638ec77f949d1902325471f8e511dee49349c293fd1fea44e2897d09b22fd38d624c8ed4a8d310cca3453db8cd245b2701c8eb1c064f6aa6dd4db1e1537d66fa8e35225d4f6e07393d49ba3240435490da9cc317ac4759521249e23fc8968f2911ee17bc1a288ed1fee489c015922b133e39844b288ef03ca199c6e880cd27b6450405380b321024904a898e311fb6207c9ea936911f14f6e2f588eb0bde23dc1a28ff7245604249138039291e508c92788ff0cce441c4cf862f1c9251ec76a88f91d364f6c98c85cf1d2250241118daf1b9d37469278e6111de07944768f0726ba374403b8069253645fa6e8c10903ca493c8839521228218bc724947b1daa23e4443931927ea37443c293931bba02649664f2991da17ac47588ff0cce3fdc3b393d71e1e3f148448f2909aa523c21a91729e5344ec04088e7086a1382793cf271e524ec465554cb91f232d4a654f418ece3d02a52c3fb07ea44b447f51c586ba0e4a955cf1b2141429685288e6a283079487f524f87de493c48052db91fe1d9c96d54bb96b652ea77ccef92282324c6548ca3255647149fb94a528d54d2e9a588f6a4a33c6c9c185051bb9416e47885230cb2416a9b1d02105fd4ff6600903b1e2639b4a4f8bcd1ca246cc47792e724ea3deca458f0d16522d1c5af919d29422f248d791b923263cc49268cb516822d6c7c594a9178a46c48d28efb293a320464a8f2711f2470c9c28e3b27fa3bf49b18cab24a13dc68e38f70a03723c4325901aa9fb112c7484fef9e3613f487c4ec39d823b0c83b528791de07ac85c8ed3250e45fa94cc4a125314ffe47f875727fd5486200952107f63fbaa90d521249e53f44788663295e3c94281850108ee40a447385eb2a0a03f47ed897703e654744554fef91fe548492794fd11e2198ca5783f529863fbc7fb85f50be60fac4b291e111da216c351932d2786131c25a8e7f0ec61d9c3ab90a91d524b4491292d911ee3b54477858d266a221c75090950c42188c7f98847114e2294934926f1ce23a7c82e8727248a542c86f53c3a3c253f447886632a4223b435188ff10b64cb47ad8db517aa35ec1fa8d85249e3e647f785f507d63dbc86e8d650be6179c7fb94af298607cc5b58abd18722ef47928f3926b64f0c88885990b1a16748cd942f1d0e489459b91dd034a4af425884b721ea2d1407f80eb21522a2444394a3276a4bf499388ef18023dfc73691a12a464b9c693949f11f232cca8d8bcd1e62410c8dc9192a3c335ec1fa8d852a42493c7cc94fd11e23fbc1f58f6f21ba52bc47f94c303e62af43318c391e4a478426390a911de05ec0d688ff0ece322460094af177a2dac47793311e2639b4a4f8bcd1e4a42bc59b84cd151212d453893fb29163c345a28b5f25ce47247bc8f8128ea3e3ca508bc9235e46e48c98f311f06469477d949d1902325481d8e51236649345ad8f8b29522f1447b87631a4e1d5c73f84cb0bea35942f985e71fee198c07e80ff01d6239c97e846d229a468495e8887296e514c5eb8f5b10b61a8c83b90451fe63c0c7b38e710f5210342038904a8a703ac07f92fd234203f44738c0116d623bc9988f131cda527c5e693fb29163c345a28b5f25ce47247bc8f8128ea3e3ca508bc9235e46e48c98f311f06469477d949d1902325481d8e51236649340f994df270a4f2ca2988f906be04fc88554b79aca03ac07f92fd23420404600903b16d623bc9988f131cda527c5e68e5123662cdc9fd948b1e1a2d145af92e723923de47c094751f1e52845e491af2372464c798924d1f06469477d949d16b63e2ca548bc5108e21b443994df276e47dc5eb8da11f9e1a8c9938f0b1d92542c72a8c9f19664704a5b92c2a3c30fd4a9094fd11e23fbc7fb94af11fe530c0f98f2523c2068c6e5942f11f25454477817b03594786a9091e11af60fd46c2924f1f3253f44788fef0bea0fac7b790dd12ca35947fb88ff298607cc55e866318723c9407780ff01d62cdc97e91a11e0a349c7be88ef02f64bec5eb8f3326b54bee60094af177a2dac47793311e2639b4a4f8bcd25ce49d47bd948b1e1a2d145af919d29422f248d791b923263cc481d8e512366120423692bd03e623fc82491a51df6527464091a725f6511c883908d11ee32248a687e1192a4edc5948b4116b63e2ca548bc5238638ec77e94a718fa32446568f2927d6323463b92e32962017ca7852fb91de05ec0f988ff1e4a3cca7bec8f10bea35946bd8d851f323dbc86e94af11fe530c07f80eb25fa46840778b37090211b495e85f30bce3fdc0f98b6b157a198c61c8bbd2076) (ReplayFast.packedGroup 6 0x30e45de92db1f9a3bdc332952125220fd4a618b6b108e03fc9da80ef166e4edc6da8b4516be46745eb8f131cda527c5e690432776464c798903b235a46cca508bc9209236149278f991ede0fec6bd90dd1aca50bc0f992c525fa4684544884927a201dc89c8f7300d24d649f888e712ca349c480947728e6136455e85211ef6522c5948b4116b63e2ca548bc5238646ac77d949d1902469c8648ff70d7e179c82f911110d61f9c47b8c891e024fb483391c925de3de4a9183931b4223e46598fdb1f123c6497f505f81de493ca16905ea19303bc59b810118722ef481890c91912537a9e8d42f03e64fc442488471202100496d8ef70cca493ca9081a303524f44803810121a205ec9c08eab205e48ec27b90f111f24b7496a915727ce3f54751927f09b13f36423890108024b6c77b8665285e07cc92787e50bea40c483d88ef1f9a1a8c80e889b21b620948308f1d034a01cc473853f28d13f3620092db1dee199448085f5206223bc3f2907b285e07cc85e88eca12301cc848500f91de4cc459b900f23f64aec2ea91a116d64e127e9c901092e43d47e98fcca63f0b4417f902100ee4c7a77bc40111e1417e476810101fe417c9bf91f6a6df215c9b75525a5763b64a9291a0a0bf23b403b818d2266417a9efc8ef0d0e4f7a96dd2db07f623fa96dc8eb25b605c407781f31dee372c65988f91aca50bc7e08a891b7e444c7b9840111e2193461c8b6b16722ef481d924f1f325484423884907ea0fec1f58d851af624047b790dd0d4654046938e6b0a322af47bd948b1e1a2d14a518e6d293e2f346e888ef18024b9c998921f1ca247245af8bd523663de48ce90431f0252849dd8b411792464c5ad90491e623e2c8d294a91df62f14a4e91c3190238ec8d38efd294e31f464b92a30ece12ec88a8c8925b2477495d81a9234201a403b935925864e14a09945ca5472ef45b58b3903e623ac0778fc11512444c7b98519157a3deca458f0d168a528c736949f179a2f548218b5f233a4eec8c98f3129422f247c08b41207639448d983eb1202216c351924f1f323dbc1fa8d8507f635ec86e896502e2372c65988f91aca1934a908f3922224a8c24b84b921ea4af49478e372342356c95d93c9070a404472b92f720694a8e888890110b61a8c47581710c9a4b6491292a31d720d9477f8ed9072620bc83b5333920207cc9279521097243d43c08ea1110e22b475a8fdb2666545a6e8c1f3285e23ac0778fc1080223c47358dbf1dee21241f5890110b61a8c1fd83f502e2372c47c864d249e40c434188891ba2504482e8767097623dc87b92d9244a39a475e95171e31417644488eb02e203bc0f98dcb11f2493c79c91111d6a417487a8fd51e323f6ca8b815f0b72184c33d505d91d605c40779521291e1362735d521249e07cca1788eb01de3f042008dbf25b63bdc4788c39108e21241f595011a4e240442d86a31f323dbc1fa8d8507f635ec86e896502e2372c65988f91aca19348898b6b15122ce45de903b1d5242a491b8697113622944778c01157a41dc7f992e72662487c9fd91c91e262f54a458f791cda46447868f81293e46cc5a28b41179a2d7c5ad9043233a3e2c8dc94a12952464c5e48bc51e6241248e191a51c763bec77e949d294e32048d38e6b24961d9c644905d092e4af4716505d91d623dc1a2885b09be4b64912928320ba48a483283931c1a4d5a716c1f32a4212fc87a928f258646846ad92bb070a4ccea488e57236a4b52735ce6b11d605c407781f31b9632cc47c8d6516d62ef492795212666136c7168f391c7a125c9478e9f1d6a17f495e86011c6e498c8d092431ab61bac8829010aa03240442d88f10d46212432685230ec6534c716889b2a0143f613b90fc9cd31d5c88a86151da94b6e96d83eb12014b6e1f588eb02e24b6a72cd1931e614b6e96d83fb11fd4b6e47594e5080223c46df86a303e650bc0778fc10c9a3bdc9279521108e212496d8e5911f239a48a18fd925a6492c25d911525b2477483081a9283201dc810838b1e0e02dc0ab52d3a85e36fc20088f103e61934351884710924b4c96d904d0fae3bfc41d9076a5a707cc47580ef25b6216c92783c1284248ac8ee92d327b243d44128ea09dff221c4428efea287216c424884711e21a8c326942f1d5248dc8548697113617e42f488ef20ee3fcc41e906125b2507c473807322860692734c64d0a461d8c3c587231c5a1e7c3dc4e5991d63bdca1d52db91d603bc88681b321ee48ac47b83c125b5507e47c849b093e43d4a0f8e9721bd4a8e475922509b24d5c95150f791d603bc88681b328014c86480885b0d463b0c76492149b7f0fec4758171080223ac077942f03e623b485e8ef71f82068c47f884711e2199c9f888e7221a36fc47b8767086a3d04a3b932107d62402990c8ff11de1a0c47381f3249e548475592a5264243dc76c81611cb24ad26dfcdbf07d6240297fd29925fd36fea9081f311d603bca178fc11dee100447690bd11de23fc8869401021a36fc47c8849108e23c4333868323ba4fc492790d111123aac81790a9206239a429083eb068a523c7b285fd0bfe497c96e856522ae4b547518fd51c963b5474484d8a5bb4b747324f65a49e0e2c41f815f1b52215c9904dbf80be055c1b68dbe9def0fec77b84011eca0fac4804f6591fe493c1fa920391e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ef481d81f31d5242a426f92370d2e226c4778c011fee2af4973933127f646448e48f13291646cc7bc8e6d16523684a4f8b4716862f345af8b5b208646747c593bb294252a48c98bc9178a3cc482491c3249a469471d8efb1dfa5274a538e2d00be372ca8593cd01fe4c9a716c8ed092e4af447c8cb31c593dce7e69521249e10049e888ed2a020fd46c28f991ede0fec6bd90dd12ca4b6c77b866512021a8ca668b6b1eb636d454491131ee6216c5ea8d651092211c61c942f177a40eca3984d926de3ce47ec85210a32125c87a8eff0fce2af495e94ab1d423fcc47b8c891ef647247388e971d3e522c7bc8c9f165236845a38b4329462d84736919d293e52845e68bc9208641248d693bb2366464c798924d276a4ccc81888ef212240cc59b90eea667240447686a303e63fdc35f8dcb266623e2877cabd249e53345b58d2718722ef4818923911de417c9988cb31f1140ce47392db0fce25949278ef70cca100447686a3299a216ca90859d0b2205c4a1d90312472433447c88a525aa437ca48d49124c31c9c99a92610e514ed677b8519157a3f6492792db0cca0fec480936f07ea36147cc8f6f1af643744b28d271aca211c2008c39177a548407780fd01fe2cdc9da8f89196a32cc8d1905f11594f467e68d651092211c9278f991ede2404544840118724b6c77b8665285e2ef481d81f32a425084473843325224f4469391131eb6216c35183f512ca0fec7b98db5299a36146bd8b6b21ba40cc034807726b243bc92587670eae21cc47b8c8925de4e0429f92bb2342459c7ec85170a42146455e8f7b29162ca45a394a31cda527c5e693411fee16546e58da9166e23e465988ef18022d0497393311ca22d845ad91c9236646747c58f79294252a46d08bc9178a3c2c8d78f831caa46e48d291c123263bec71d8f31293a3bf49268c81294e325463e919f24da4a3c823d1b71daa4ebc8235341a6b2493c96d8ef70cca100448086a3299a2dac42d8f5b2226349ca17942111ce21244238c39177a40c491c88ef1802229c44d88a525ce4cc490f90db1fe62cdc9a093651ce2408498f8ec922060bfc90ac8f9196611248879215273e1064781940ca2cf3f3496d8ef70cca5484a17942111ce10cc94883f51b0a493c7cc8f6f07f635ec86e8d65108e240420093d1206643bc92592ef270214fc95d91a10ece322447b806900ee4d6435194cd16d6216c7ad91131a4e21245448c3903e62ef475490a909be48dc34b88a7113622944778c010936127c87a8ff70bce17cc2ca8abd21b63fcc97393311dde372c59b8e711d3e3b4c47c8cb3120a4e7c224940d242a1064781538190e601dc92792db1dee199448086a3299a5484948896510b650bca108849108e07cca5b8fd927023fdc35f8dcb1b5223e447792d5243e47dc7e79167110a3b147f990211e0d4e06a179031270152de85484df11de18dc90f91f6a5df43bc3b38c8911ee21cc925903300d24b6c77b86652a4250bca1088e708664a4403b93591f9a0fd46c2924f1f323dbc1fd8d7b21ba100448093d10d4653344b2885b2226349c4248847151230e45de810101de41ec8fb8ff70c6e3f3c26f8ec3110a3f6428c92ef157a52da877d03300ee01a496d8ef70cca5484a17942111ce10cc94883fb12ca0fd448093d10d46216c424924f28e61364877936f1e723f6428b85210c6e43d43f38eef110e3a8447b8ed31fe639c415491011faa3a5c98f88f925ca40bc29f8fcb105a3b2c48284491dba1064990502fa49e4b6c77b866507f624049b7942f2842239c219840103e6548481786bf0b3a468c762502fa0624e0685e88eea5cb239c2198665249e040407791fb23461afc45650339f9a4b6c77b86652a4250bca1088e7086625949e88849108e24040f9924f0346040407780ff01d640cc3b3887325ca23dc8fb8ff70c6e3f3c26f8ef5110a3f6428c86bf1dae3a3c993938ca0670404332952108660fec4b2924f28ee51cc26c8fd90c6e43d48fd88871fee1afc7479032a84307cc07e8073034536a6480888925de3fcc7ed902102ae02dc17f5167912e20348b38da8a0bf0b448808dc2a347239c8d192d4a28f1e048a351a38a42145c332924f112e545c731949b23ee179c35a886b2302468c7388da8a7a34b6c2008ef70cca548494883f5298625944248847120250bc0f9924f27e24f4403b905f284242f48ee90d1270223bc85490310d063f647fb8eab205e372c47c92dd22ae3f5481084d9249621b478392ef016e456e7ed8156a0bf4f4403492db1dee1994a90929100ee4d644249139285e07cc9628fcd07ea36149278f991ede0fec6bd90dd0802530c5b589651a4e2f5c6b2884712022a2461c8bbd020203bc07f818d166e417c925876710da456c6448ff727da419c97788ef29be2af434b93c0a5df2404341869f11123b149b18ff2a0cf4b6c77b866508022a2448088471f9a35945eb95212522349c1fa94c316d636149278f991ede0fec6bd90dd27a2212403b913900d24d6482f876719124fb408080ef22b63fdc43991f711ee21b49258b37031a03fca1781f3258a4fc44b28c39177a229444b906711de537c55e93c18a3202e426f923b296244cc760d0b91c45419e480924f2a421a7c8338ff31d824c7c8b393c0a7db03bc59b8c39177a493c7ec80b521522af4a6f505f8802) (ReplayFast.packedGroup 6 0x382a8e6c8eb02e207cc200941911fe199c81888ef21fe239c857807700d203bc0bd933d217a4b6c92795211e8248dc9c58f9f11ee1a8c34b8695068a5004913810d239a4a0c70584d509be02dc05580b324961d748998df9214d3b7e47583f50802506447f8667206223bc857807700d205ec96d924f220e03bc6c28d7b03e63e648378edf11ee46ac7ec85230a3244b46938abd16d64d641c58391071a445c8c483eb2802460ca1d91e302ae489c09b8f6f11f232cc7788f1b00a602dc055928321ba45248958bd726b6216c0dc924b212a429c783883b21364632895cc89080230e46008bbd167223ac97c8db5168a528c477933116be3e44a4f8bcd233a52845e491af2372464c79892e724ea3deca458b2916822d6c7c594a9178a46c48d28efb293a320464a903b1ca246cc92688f701de07cc0bd933d151243fc47390af00ee54848e18dd91c7644ac77e94a718fa32446568f971e6e4e2410281b5221229bc63b91c9191a3de46548da1238e3c2c9fb8e551b62494c69591b71ca646fc8a55389880230e46008bbd167223ac97c8db5168a23bc9988b5f233a52845e492e724ea3deca458b2916822d6c7c594a9178a46c48d28efb293a470c71d8efd294e31f407781f302f64cf454490af00ee43fc853938921361e4c3c091391daa4ebc8dd8ef9193e504c3838e5d25594526a0c92db249e42e43599513214d46aea0c88ff0cce493c96d81f311d60fd4200903111de43fc47390af00ee01a4077817b267a42f4a90923727163e7c35186970d2a47341c58391071a460ca1d8157244e23e405b80ab01664a0c853938909aa137c3c9924b226637e67838de71bb5376664488f711d64be459c8f01270a1d7489c51cd91de23ac07788ff0cce493c3b1929105f20bf48e68f87086e37646fc9227028a43e28d4cb391b6a2d14a518e6d293e2f345948b4116c24674a508bc9235e2d6c7c594a9178a46c48d491931e6223ac8e48f79277a46ac77d949d1902325481d91ad2366493471d91491dfa4e7ca538ed318fa49b47779046a3c74f546ff8fb8a0833c9c71d8efd294e31f49368c91236e32b49f59253191a395463b9041273e4ebc8f14ddba49e48dc9c58ddaa6e71464980526ba15e49ac9b988eea7e31d8ca395389a5b6493c9c488b311de426c0bd90a6a32f23fc33491969def23ac07793830f12439c87a88e7281e38faa0cc40111e14b6e96d83fb11fd4e8e6ec90b90d4643449d188ecaa0744cc815544d80be513298fc9651202493c98f95031e5a5062763c90110b63b1ca0c52dba5b650bc0f98ef708664fc44734ef787d63bdaa60c10101de47da77bcef725b653049e88665249e24041fd949911da1a8c42d921b09a212f479c858d2449486e480949911da216c77b86a325b653042fa942f0cca10049e8884924360fec4b280d30be6179c7fb884700d6493ca9090a91d5223bc34b88a711362294812948720ee3fcc47388f91ce2498479c84e10fce466c2c98497283e524496a526191f2239c48088ed10b61d9c26092d125b248942c38fcf25aa3b2493054999dee4b6ca60942f0cca10049e8884924360fec4b280d3120217ac7fb884700d607cc92795212932432c7959421034623bc8ee90d111ce4e94803810101fe22248548eab253a134428c90f126de3a3c47c815b23464b7497b92b51d8a455c75d934aa437240492795210a461d8c27090a911de526447686a310b63f4aa60c84727a201ac20092db1dee1994a1781f3249e5484a6080d3243623b479083eb07ea25941fd8901298640c4351885b203a23bc91b90b3114e226c45284d1097a145c29090f1212241dc7f98f39244a4b4496c88f911ce39c43f385710ade3f3c2c492d521764986727926121bd3c8696d942f1dee19949e8806b0fca41ec790521ba93223bc81883eb120153069e8840125b63bdc332942f249e148ca6092370d0623bca4c88ed0d460fac48053d187d64f427e6c2d104ee52129e8d2db1dee1994a1781f3249e24049e888ed10b61a8c1fd8fcd0866239c07e8073034a477490d92d10b1e12fc9114fcd9f9a5484927840127a223b4a8083f51b0a3e647b783fb1af643744b292db1dee199448086a3299a2dac693885b1eb6444c6b28849108e2a2461c942f03e62ef47b981011cae4aec8d090cd24961d9c9dd88f719123f6428b85210a3212ec88a8abd244a47742b985710ade161c7e7858b034a3bfc81892391d863b2459b806900e601dc86d8ff311de300445388e726b24084738905f25ce4cc417f9215120943369e88ef7120223b4351885b25b619947b98e571f9a548492784012a020fec4b294cd1092211ca17947309b24dbc79c8fd90a42146424b90f51dfe3b643f385890b263a847f98ec31d9223dc8669031247239c482f8e9711de4cd4848862111ce49a439390de9ee75484927840127a223b4a80896507ea4b6c77b866512021a8c42d8849108e50bc7b9924b0ece1d5c47b93bb1fb2145c29085190976445491291dd0ae615c42b78fcf1dfe3b0c86d8ff31ce24c7c48288f928fe1afc4568ec50f02439c76a88e708124b52a3fc87325b63bdc332907b28fd4eee3b38c8911ee3f34a90924f08024f44476950107ea36147cc8f6f07f635ec86e92db1dee199448086a3299a2dac6938f5b1b6a216c8898bd51aca21244238a891872)) (q (ReplayFast.packedGroup 6 0x49747ac4feba83223fc333840125b607cc92785230ec64a2c7f59237271645b43f081ad020203f407f88e7290610cc8fd4df987ea1004a0c88ff0cce240481888ef02f636146bd924f1f323dbc86e92db1bb2511c47b94c303e6548407790af217a43fc0b88345267a01a403b88e708664a444b28df9021a049470580b7015602cc97c935b0372492c8af90a6a5f3100461c8c01177a40ec1fa88ff1bb2530c5b588ef26623c4c736949f179a39448d9924f2832199c96d944719124be46da817b03e603bc99e8a89215e01dca9090ff11ce3b7c0b8943b11f246a489c93fb29162ca45a38b5f233a52845e491af2372464c798924d25ce472485e810d1c1602e455e8f7928ea2d6c7c594a9178a46c48d28efb293a320464a8f27016602ac05b8053024a0424034843325224d644b28d27231223dc1a28d6517ae470c71d8efd294e31f46488cad21d20814856910927c943a69279521214e457c92584d921d23a026fcc40118720fd4a0c88ff0cce24048188c01177a40ec6ec94c316d623bc9988f131cda527c5e68e512366493c96d944719124be46da817b03e603bc99e8a89215e01dca9090ff11ce3b7c0b8943b11f246a489c93fb29162ca45a38b5f233a52845e491af2372464c798924d25ce4724219929100d2462447b83451b0a35ec7cc8f6f21ba441c6b28135005600e4a818fd90a3237e455e8f7928ea2d6c7c594a9178a46c48d28efb293a320464a8f271be24d6c42d9377097642542cb859125aa19248bace671c9e3f2ca8b8ed5110a42663c088b29be34d6469388ef02f630045eb91c31c763bf4a538c7d192232b487d82050406442448193e598ee32349f593e4a1f723bc7a68def1f8a443c87d917f200a37c49258f06aa07493c91b938b09be1a8ca814edfa49e506447f866725b637641fa81f30fca17d483d8edf11de05ec0d6807311ce10cc84c9175265e155475f92f307d62402979d4190cce17d43f2907b0802530c96d81f3249e4bcca8c8885108a0e2c1c88dcb02be23e40a08703242542661f5941911fe199c6ec85f50fca41ec0f983f5249e4b6ca23908d24963b7c47790bd0802530c84c8123021a049c092838b071e3ee47079064a13323fca0c866707ea376492792db0fca3b7c47785f520f607cc0bd81ad212a240442d909926523d34827820502e21004a0c85f511fe199c92792371fb24a7c03b92db288e23dc8cb87e5211a492c76f88ef20f6530c0f9838b071a055c09a8053016e00ac7838dad1bd20b7487d4edfa83217d4200903107d624026ecc3f51b0a506447f86671af64b6c0f9924f1f32548447580ef1bb223bc0bd90af21fe4cf4034807711ce3b7c47b906f0ece4f5c7a08dc9086a359426c9477225a349c31d8abd26b20fac5eb89011ede3e4486e4edf91d6376447790af00ee01a407781f302f64cf487f90bd1dbe3fdc1fa8d85283223fc3338d7b25b6493c7cc9521280204340858109297a35941a2948f244e4a4401c8d2726b20fac4b289011ede43747308e0b231202e405b80ab01662af47c88bd70d464d6c42d81b92496429c17f909b252e3fca730c8ff2832199ca90929107d6240420092db249e480ca5286950ba617442e4923b09aa137c45594072172492c73054bd91d63b7c7fb80ef280204340f98dd911de05ec99e90af00ee42f41fa941911fe199c96d924f2a4241bc2f78e5b1c1623e40278053017202dc05994bd1fee5004475924f07160e341c7884323c64234707924b05fe3e6c6e68de5257242b2a5ec8eb0cce1d8ca5e9291250653d26ecc8ff07ea23ac0778edf1fee456c1f589009cb707cca7392b6a2b75064341866708024b6c0f9924f2a2a42a444488f9225a22c402f915aa3531d747fa51cd91f20b4447c805f04ee428276fcedf07d6240276fc8eb25f203bc1fa8d85283223fc3338d7b080230e496d81f3177a493c7cc9521220e40c44778c0125ce4cc40bd90af217a43fc93a933d00d201dc4738a891dbe35940b891cd0a2e14842918519225a349c55e8b6b28764d641f58f7b11f23dbca4590dd1bf23e445eb949726b641f442d875d099e12ec47b8c89235250048d0810d021e04146ae8d5b25fa382c3248835105e20cc4188ef11e363b648c08e5b23e13e462008c3918022ef481d8b3911d64be46da8b45294623bc9988b5f1f22527c5e68e5123662dac8ce94a1179246bc8dc91931e624b9c93a8f7b29162ca45a08b5b1f1652a45e291b1234a3beca4e8c81234e05c4a1d8cb311f207cc87f88e701de42f4857941911fe199c96d924f238638ec77e94a71bb223dc3b38435211a3e1c3ef922b2a4a043478d8e0a9bb323ac0b8943b196623e45b580ef03e623bc85e83452802489c08692831c163c6c6ec8ef127aa0d7c8f14dd9880230e46008bbd167223ac97c8db5168a528c477933116be3e44a4f8bcd233a52845e491af2372464c79892e724ea3deca458b2916822d6c7c594a9178a46c48d28efb293a32048e18e3b1dfa529c63e8c97207639448d991a701de07cc0bd933d151243fc47390af00ee506447f8667249e5484a928c891bb232448d08cad1f2e4aec79b939b1cba1b5c89c92a11eda323465492771ee1549647f8767254a1b3c72e95249bf323bc857807701de07cc85e817b28324b6c92790b90d661a8c933909b214e45fc0558def021a) (ReplayFast.packedGroup 6 0x155495d929326fe44e48d0888506ca0cdc70791c9239a3e6c7bc95172826499c7c0947511664e0c3c082ff1daa37949d78dc31da232cc7b4538baa06368c6ec83f50802506447f8667120240c4477817b03e641ec0d6807311ce10cc03b8df91fd601a49ac933d151242f476f89651a4e2cdc61c8c01177a40eca618b6b26623c4c736949f179a39448d992e724ea36146bd924f1f323dbc86e8d6525b6511c64495211e4648dc9c584df27b61a5c351924b0eba2af45eb913922663dec82191c91bb6522c8dc8f791f8a3c348c98f8128ea42545a28f3116c23e3c88887e1249a52845e49049234a3beca4e8c81192a403c7078f9b1bd6443c8bf8de705fd403e219937f276e403aa81cda31bb20fd4200941911fe199c480903111de05ec0f9907b035a01cc473843300ee37e47f5806926b24cf454494c31dbe462485e89651a4e2cdc61c8c01177a40ec5b593311e2639b4a4f8bcd1ca246cc97392751b0a35ec9278f991ede43746b292db288e322447b8b1f2a0636d428c8b45157a2d7c7bd919d291652845948bc9168246bc5ad91b91f16464ca548f31178a49348d891a51df652746408c951e4e43ec1028203203a525c42d91c9212a3de43f08da11e1639548e08e3b1dfa529c63e8c91195a4e7c63b8c8d27d6468495d856b29354e7e9cf9109221e014c87c501da83223fc333924f07ea1004480903111de2ef40f992db1bb23b7c6b293311bf205ec7f5896520f642f499e8a89035a01a403b807311ce368c21995030a3243ec7e49447191230e460094c316d63c4c736949f179a2cdc58f8db5168a2d7c8ce94a1179246bc8dc91931e624b9c93a8abd1ef6522c5948b4116b63e2ca548bc52362469477d949d1902325481d8e5123664934290851726b2349c6c28d7b1f323dbc86e910711ee54845eb91c3203a1f84780875d2272410480791a10b1235746ad92bb279239bc1c288332302383c96a91cc9e032f5c58f8dd908662a2447793311dbe359420083f511fe530c5b5924f2832199c96d9447191223dc61c8bbd2a42488426c8f011f8a46848278d5b279244cc1c28e0f1fea473280ec8e708662cdc8839447191223dc47f908d23f245dc3ae8555257644e482091a0a1f730e447f8667120240c460094c316d62cdc58f8db5168a2d7c8ce94a1179223bc9739275157a3deca458b2916822d6c7c594a9178a46c48d28efb293a40ec7898e6d293e2f3472891b3288e32248d791b923263cc4926817b21f6525c9ad885b203a1a8c8e4924b0eba42547bc91111b423c2c72a91c11c763bf4a538da51c1e3e6c8978f07221e37ac6f681c6a25f24048108de5225e3fca6d2c8ff0cce240442d90950fc21a8c9ac8d271b0a35ec7cc8f6f21ba511c47b93c91b4a4684a4d8fcb1d923b1c64f905f29f1368e6ec83f50802506447f8667120240c4477817b03e641ec0d6807311ce10cc03b933d217a37e44b2924f25b6511c47b94c32a423f6406a82fb016648dc9c584df27b6540c87686a30eba44cc6ed8e231f8a3edc84a83371c1e50fc7cd8da31bd6497401f507b9bb224041fa8401283223fc333903111de05ec6fc8feb1a4e2cdc9988d851af6493c7cc8f6f21ba3b7c6b294c316d64b6ca238c8911ee30e40f98bbd2a42040407e80ff01d641ec47392fd0fc210cc8d093b723f64dfc8b6806b00d201dc54493592a063f6428c8abd1b4a42d46e6924b0eba44e48648bd71f9e4966761888524b23b1a6e6c8ff26b62f5c7804da5a6fe23bc0bd890111fe199c9fc90fb200a1a8c7e78ec724961d74761888524b3408445993831e0d540e03b806b0802506447f8667206223bc0bd8dd92a42540c3ae93daa2db506447f866720f644446ec8901080240c4477817b1bf23fac4b2924f25b6511c47b81f3035245b492c8dd3059e0abc6f1943f1f360bfc6d28dcd2a1242d41028203253e43e46d58053120554260f98401283223fc3338901206223bc0bd81a924b2378c92792db1bb2511c83d91111dbe37e47f5896511ee0abc7cd916d059e0bfc6e6943f1b4a374c07f87e1020203f4473843323f64dfc0758dd72a12146487c91e92232014c0a481530132240c890839306ea3b5aa84c401206223bc0bd8dd703e606a407580ff2832493c79192370d2e4ca487c91e922325424029814901324bb4771525983e60fd4200941911fe199c480903111de05ec0d4916d1bf204046ec80fd11ce10cc8fd907b0fb6444407580ff12ca493c96d944711ee54847a183a524aa496485a938b253e43c447c8f5725aa398c7e595171dea22144598ed7270647a499590e51f4949660f98401283223fc3338901206223bc0bd81a922da03fc6ec907b0fc237e408080fd11ce10cc8fd937f1fd64b6c92793f9200a49642688f23246e1a5c35190fb00f240aa92cc8ff0eba376448083f508025064333903111de05ec6fc924b03e606a407f8f43074a496492a916d20f61f8408080fd11ce10cc8fd937f0fb644444b2924f25b6511ca9095030a3243c447c8f5725aa50fc7cd8e631b4a3f2ca8b803f110a22cc029938320d945b607f88ff1bb25064333907b0fc237e408080fd11ce10cc8fd937f22222404200903111de05ec4b2924f25b6511ca908fd901aa0bec06992372716137ca3986a3265237bc815875d010a44cc6f1943f1f3600fc710925d8086))) (q (q (ReplayFast.packedGroup 6 0x320464a92e724ea3deca458b2916822d6c7c594a9178a470c71d8efd294e31f46488cad207639448d9924d1e4e05ec0f980d5019a0bcc68c938527d629bc646808518ee31c463792e3047252c476b804f0152240c1019360a4ab100461c941911fe199c1fa890121fe30045de903b1bb2530c5b588ef26623c4c736949f179a39448d98d851af6493c7cc8f6f21ba3b7c6b281f3259605ec0d680ff25fa468407e88e7086604040d492e724ea42bc59b8df90be6179c96d9447191254847a183a524aa259478894a322ea525c8c3935b10b63d6c35185751d52349c925875d212a36d434b902122222d1455e8b5f1ef64674a4594a116522f245a091af16b646e47c5919329523cc45e2924d2362469477d949d1902325482280d30982513432488f91eae4b547cd8e671c4a51c47e5517587ea37646fc890103e6506447f866721fe23bc0bd81ad020203f4200924f01fe06a478894a3187230045de903b29862dac9988f131cda527c5e68e51236636146bd8f991ede437476f8d6525964bf48d088e708664b9c93a90af166e4b6c8838ff7288e322447b952117ae410c8dc91931e6249348ba80d324b61d8c3ae8d272042467c34b923b217246f447c92d5089a1e64a3d8e4b0a1d467e47388ff25b607cca26919f11f24f2c9db525ba49e506447f866725b63764a2388f70572034c797896503e605ec0d680ff07ea06a47a183a524b6495407e88e708664b2c6fc84012a424234910900109c216347e28081211242d46e2923b02361a5c712944d1eae3e6a8bacbd707ea37646fc890103e6506447f866721fe23bc0bd81ad020203f4200924f01fe3c444738433259642bc59b8d851af63e647b790dd1fee3b7c6b292db288e3224a618c39177a5484544929128e6137c693875d226644e48109453157a1a5c91d90b91c4652c47db80b124813c464738433283223fc33392db03e6493ca908fd90a321afca2688f923524b549e5926728f622142079292a947100461c8bbd07ea23fc6ec94c316d642bc59b8b1f1b6a2d14a518e6d293e2f3481d94190cce240487f8c011ca246cc92792db288e3224477933116be4674a508bc9235e46e48c98f31249a07cc0bd81ad01fe36146bd8f991ede437476f8d6525964bf48d080fd11ce10cc08092e724ea441c6fc85f30bce548497c8d271e22525c9ad885b26ee1a8c754875d212a1a5c810858d157a3deca458b2916822d6c7c594a9178a46c48d28efb293a320464a904501a61304a26864911f245d496a504591fe240442d909511ce10cc54484df208a126c87a849f1ece3c0c9cd8ea1081a3d7c7e54f11aa42493c96d9419120223fc33383f521fe23bc6ec81f302f606b407e88e708664be4693840118722ef4a618b6b215e2cdc58f8db5168a528c736949f179a40ec6008e512366511c644933116be4674a508bc9235e46e48c98f31249a03fc0d48f4307463c441d292551b0a35ec7cc8f6f21ba3b7c6b292cb25fa468408092e724ea441c6fc8ff711ee2f5c827924b0eba408499e80d3233e1a5c91d90b9265237bc81591bd1f8a3d640478f57212a3884811519f880230e45de8db5168a2d7c8ce94a1179241248d28efb293a528c736949f179a46bc8dc91931e62239c47f92db03e6493ca908abd289a3dec47c8cb329164b549e58b2916822d6c7c594a9178a470c71d8efd294e467ca09928f27c24a4a99ec90108020fd492781f3283223fc33390ff11de05ec0d6952125b6376407e88e70866413c3ae902122722f5c97c8d27215e2cdc6c28d7b1f323dbc86e8df91fee3b7c6b294471912530c61c8bbd1512137ca299133157a40ac34b90b52475408668c90211a35413e91084d509c23f14040904ea5f323fc33390c50ec6461c948904f0102138287fc40128324b6c0f9924f2152545428c90f111f142be1fa8d851af6493c7cc8f6f21ba24046ec94191bf217cc2f38ff711fe199c96d944711ee1004a6181f32a4203bc2ce83452876166c2ca915b211a425447c88ef0eba3f1442d817b215e43fc8c492f9267a01dc47392d5026a413c7a693cb005600e489982050406240c26f8ee50a2e1afc8c09267110a4a4a6fcc3eb1dbe35946ec83f5283223fc333840125b607cc9278901206223bc0bd8df91fd641ec85e933d035a01a4039807726b2239c6d195032716526c8fc8bd726b6216c351924b0eba425492c8fcaa3f35064473949b080230e447f8667120240c46008bbd2076530c5b588ef26623c4c736949f179a39448d9924f25b6511c6448b3725ce49d428c8abd1ef6522c7868b4516be4674a508bc9235e46e48c98f31249a2a244b28d271b0a35ec7cc8f6f21ba23dc82491a51df652746408c9523f21f6c3f092bb1f964684442914724961d744389139270a4edc1b28e0f239a499ca8b86b311663fcc9c19362a28f23fc7e588850fc21f6c4738433151223bc99892db249e506433391070802530c5b59447191223dc61c8bbd2a4213646e68b21276e16241b28e0f239a46a4a8b92d5228e22caa4dc56d293547e65de840111fe530c5b594190cce40c44779331166e4b9c93a8abd1ef6522c7868b4516be4674a508bc9209230e4600903b1e2639b4a4f8bcd1ca246cc92792db288e32248d791b923263cc492688e708662594693910711ee423484a91f922ee47f4925875d10ae) (ReplayFast.packedGroup 6 0x23b46ec83f5235a23ac0b880ef07f623fc8ad8c0117aa2ef4927920316d64cc459c9113283241f447b83451fba2a249fd948b1e1a2d145af919d29422f2482491a51df6527481d9191236632247898e6d293e2f3482191b923263cc492692e7239250ec47c864d10b642549ad875d230e349c7cc83eb1ede36146bd90dd12ca1a8c0f995211d5248dc34b8843157a35947bc8f8116822d6c7c594a9178a4ef471d8efd294e38f426f90f51c5a221c3c0881b116538f642188eb11ee0d14925817111da4a0c71e84bf245248c49128e251d7215fc2fe860124c6490c7788fb906be446a8d6d1ad07f623fa8d6d4191bf223b46ec86a30c9a4b6c927952110b646b47ec85230a320fec1f583f512ca41f4883935b26ee425447b875d099e12ec3f08eff25a24b649128ff31f9616247618fb31166417c9c18e9711f2439c76a8e4f25a946b61fd840118722ef49988f13249e50646fc88ed1bb21a8c32694cd16d639b4a4f8bcd20762f5482191ad236642a460091b923263cc47ad8db525ce49d47548697157a3deca458b29168e2d7c8ce94a1179241248d28efb293a32048d392370bea35947fb885b22264b6c7cc8d7b20fa441c8c3935b26ee42546448d270eba1f842ce858d07d60fd477f8b37266e48947b78d851fe62d0495e8ed50982437474b8e9f151222cc64f91c91fb6402c7bc9505196636847c44dd987d624026fcc3fb07d637e47fb840107ea23fc6ec94c32832199c96d81f3249e54844808f1100e6239c21993db0d7e4d646e588f923524f2ca3d9267110a4a4c29f840f25a94d66a0c93db0a322af46fc86b51fb23c4403b806911fe199ca90806b1bb201cc473843325224d646938a89215e2cdc1fa8d851af6493c7cc8f6f21ba24047fb8edf1aca1004a618b6b25b6511c64488f718722ef407f80eb031a067497e91a12a2a23bc99891390eba42346e6858d164144e607580ff2832146455e86bf0d6a3f646938d851af6493c7cc8f6f21ba24047fb8d6511fe199c96d9447191223dc20094c318722ef489c945317ae4d6c42d924b097642547d991110fc21634949931f2926391aa8ac9651202506496d81f3249e545444488f900be0da4168910b23ce47b484b8df71dae45ec98d91011e5a43629edcf1100ee01a447f94190cce54840358dd900e6239c219929126b2349c54490af166e0fd46c28d7b249e3e647b790dd25b624048838df90be6179c7fb8edf1aca1004a618b6b288e322461c8bbd207607cc85493db09be23bc600875d25ce4cc489c8f1327f639b4a45949f1e1a2f345a28e5116be46cc8ce94a1179246bc8dc91931e6249347608dcb11f232cc9e5928f257e2af4a3a8bd710b64ddc351849b21ea425475088870f02164c7f988b325aa39c48c09516a57f02e434b8799257e055aa3acf0d168a2d7c8ce94a1179241248e48f791f0251d47c48da11da24e849d78885101a426476a528fa51e4bfa760cf1100ee23fc6ec93db0eba44e403595212832199c03988e70866137c899924f120210041fa90a900d24a449ac8edf12ca349c8578b371b0a35ec7cc8f6f21ba37e47fb8d6525b6511c64494c3020203fc075819d1d82216c35194b721ea444444393271fe60e4c74b8fdb11653b0607580ff11de05ec0358a89080230e4a0c92db03e62ef49278bd728a62af405c869729623b0491d4f11920237e46ec83f5283223fc33381f321fe23bc0bd81ad020203f478884011872506447f866707ea240487f8c01177a40ec6ec94c316d623bc9988f131cda527c5e68e512366493c96d9447191242bc59b81f302f606b407f80fd11ce23dc76f81a924aa37846f1950727964edc6da8b4516be4674a508bc9235e46e48c98f31249a10cca90810125aa377c7758d851af63e647b790dd1aca4b2c97e91a125ce49d46fc85f30bce3fdc4b28dc725f23c9c693949726b6216c3518ea9212a1a5c888858d157a3deca458b2916822d6c7c594a9178a46c48d28efb293a320464a904501a61304836864902a6399c1c98fcb110a4c9a822c8e70866240426f9045092e4af26e3c0ff11de05ec0f9937f29824444a1f8f9b1c4a52c47db8ed7009e014c0a983931b8e38ac6e782052249541e47c805f06d2541a793c4011872506447f866707ea240487f8c01177a40ec6ec94c316d623bc9988f131cda527c5e68e512366493c96d944719122f5c82191b923263cc492681f302f606a492a8de31bbe37847758d851af63e647b790dd1dbe359496581ad01fe4bf48d080fd11ce10cc08092e724ea42bc59b91071bf217cc2f3952125f2349c4b28f2701a60bfc8cf8697247642e4994902b1f8a023ca1f9094a33f239c0f99521289a467c47c8d1b257a4b543d787b127393c9ea90924f25b6506448088ff0cce0fd487f88ef1bb207cc0bd81ad01fa239c21992f91a4e2c7c5eb92551dd636146bd8f991ede437476f8d65259603fc97e91a1020206a48578b37220e37e47fb9447191223dc20094c31512137c7938697247642e481591bd0932391ea3d88f89e4f100461c8c01177a40ec5b588ef26623c4c736949f179a39448d990432372464c798924d25ce49d40f99521157a3c9ca26919f11f2391c95e4f27880230e46008bbd16d623bc9988f131cda527c5e690432372464c7988db5168a2d7c8ce94a1179241248d28efb293a)) (q (ReplayFast.packedGroup 6 0x23bc0f390b9042a500c85b85f521ce239c830890107c6081c45588b11d3623b49bc91791dea3b34a1491eb290e4e5c05190e511f2422c3c99209259e43d420c920ea85323bc10388ed0416506434892a911be50a48ac94ef03ce01ac0c98fb11f46482c02f8053029604e447c8f630f26489c87a9283005613646d6924b29094186a0c88e70a8e158c10a88df0d2242e491d8517280617e42f4942920de23dc315810129de079c94a910720c20e2c8bc92b702be4a1477a888511f204e40a08f63116a484c3c9948f0f021c1c85d8fc71da9407e1fd88ff255253bc47781e711be5064348901f1fb23e8498590f301a64304a4694af20de4654317943311ee45fc8ee903d11da18149bc86070d4618cc4808f491f3a4754a7988390eba3b648988ed5111a050445a8e99242540f647588ef03ce40f4a008f85021a5324705501f87f623fca0c869111be4564954901f11d650e42fa843311ce439c80b914f07f2516a80fd01f07d6240280fc0ef28321a4495483fb2a4218bc46f915911de079c80f8ff70bea41bc47b91531dd2181473388ed2802396c47c8ecf20b604fc7b19055291e00cc96a4ecf81de42e410a90b72476439c96a84cf1d9e523a8a9d2a911be0fec47781e7203e41bc47b85f51fee4a5407794190d2223fc8a9905b027e435c4428ed91de2474c9ea92c0a1af0fd44585153a9de03bca0c86912a4218bc8ee951311be456447790b9042a42dc91d90e711ce454ca4390d711f222147f08ed8a2a753bc46f9419217242dc87388e701de23bc0f386911f623e8c9058f1b00be04fc09c814111f23d8c7f0922720c23b6494188851d2222d43839212a03f506434892a907f6548431791dd2a2623fc46f915911de079ca01905b2102375c09b80a1013241bc88388f721ca407c302861122a60fd44558e9b1daa1e5c3c9948711f1454e476915328b237bc17f810b2789407e8ee88ef03ce506434883fb2a26237c9549403210241bc47b90e507ea41bc47b929511fe22c474d8885203e3b643ae8ef123a61f74a528fb71f8a09fc47692f11e9d43f6473805702020e2c87e4dc1820223fca0c8ef123a6154c2b1885b11ce23b402b8dc0a03723bca7781e728321a44a8988df2552500c840810101560e2c87ec39102ad4a5694a88fea1af079c45888b507b613fc0af81c923d552161399484a80742e410a8f52a2ff50640c988ef03ce45faa79d09b078e22c27d1c1e7283242e47d890b723d936e602f81611b72055a8bfc0a7016642040ab909b07ae22c2a2cc0771c064d74a2c5281a3e2501c940545191de5064a28917f217242da970d4190c5e01ac07791dd035d4aa632c9418a6f34de447f54ef8802506434883fb11fe212c46f91590bde196c7d094ef03e64aa49708f9920d94b86a0c855700ae239a954d41929de155c03988e6a9df1004a77505ba8325484a8991310c5d53bea0c86910bde205c1fd88ff1096237ca77905b2832196ca9092a925c218ba82dd41920b6506434888df0bde07cc1fd88ff0cb653bc85c941911fe212c8ac88ef1f4653cc40b95212a2618bc8ee91312102500c05084fd1fde435c47c906f07d623dc48090fd20364d72a6ec6050c0e53727d7cfaf21020f4c96354dda0c25372970c66b116141f626d898909bd38167028f44a1ff017c1b08156a90b4564a4254499fee05d4a244fe99fd23cea8adc6110c5d404e47f865b0d22212c98790131f963cea8c1d3e92305529643086071da9369e02b88e71e364e449aa505783e6506447f884b1fb620348da81571e36239c47f9419295e1d9c82b8eb722f138160908e04a91b198ca46545ba8b623e27ccc69320513dbe7b78f989fe7222434f8ff2a8171a5c3cc90172a0a22aa91cc2d100be03226ecc8871112376296dc76711ed465608080ef01fa46544734dd9a86223ba701d35d22fd4e8e47886670d2a52fa7ccd24f1f315286478899b21514c06478851f2601527ea4784d4a433203c8c292c924314e3e97e8ed7271e46826f9cdf31ea5492647886950bd6403293cd2792491506e19b941aa1db07248764f819f6e43b2736cf8522493c4e7898e6c9e1b3c345a24f799ef23e02736ce6d293d46768ce94a0a5af4b5c47554e38f1e538a7cacf9511d94a4e94988fe9f5b20747d653dd8cb64f726e9cdd32745404e4d69012a9af1464a6b52eb831e4baa9b9d37311e15136a2688e89bfb37f47015489a91223faa43d48711d13fbe7ec8feea12707f484953d39bf64f4a6fcc3fb11fd503e219940ea87350e447551a9890246a26ebcdd711dd544e9279512a91f3fdca4750f3a17243caa16d24f2859472e24691caa8b71a5ca2d516ba49e0fec1f5916aa8b71e64a2d55059fb654127e3c4031f8d52ee5e28b41297550669279419080237e4476864d1bb223bc34e937325b61a0c91c940b1b4e3fdc7ec94a507f60fac1fa88ff1202456c44490ff20fa03fc07592e1033a0634a8a88f69bb350646fc88ed0c9a100496d924f2a42376435183f5235a23ac077817107f60fac4b288ff20fa441c9ad885b2406492c3ae9095287623e48898fd90a32133c25d92d125b2489475c95172122426476a8e4f25aa3abc92190611dfe41da84cc8872131490e757924324e61592848c8eb11ee0d140b880ef03e6015c01990bf212248a47128e0aa227100461c92db1bf2) (ReplayFast.packedGroup 6 0x375c9cc88f92a0e017ca85821f279a3854a585399a83223fc32d884b0d22499c8d48885117651ec7a486111f954ba6927923508020fac480941907f623fc425865b0d225484a1288ef289e23dc8e0862f23ba07cc4b292e92a0a23e4168805f06d24e648a782ff2676541c4738223043e3a4478a8e4f1cce49447e5929322d6421483c91f7240e3d747fb85e71c723eb4310910b24ca36ec2c1525191de506442589010d2222149878fbd24a21414761819f23da43b4a2c5505a83223fc32d884b220e1a449338887110a46a476a86111f964a4c7a4881b2a3e22eca1b90e791ce42dc87351a9a8321a4447f884b24ce196c8d487930eba239c45595051be54ba647794190d22493ca9083fb07d6240447f865b1096513c47b91c10c5e47740f9840124960bd415482af25d223e402f914f1c261464a3952e9a83223fc32d92e91e76212c883869124ce426c44388851be65144949859900e64f8aa12c1f328321a44a5c9425206223e47ec85191fee51340cf8dcaa38323fc425853d0aa2154c94988e7110a51e28e1d1c323822f5c72a8f5b29b54b6e7d4803325b552ce0f38f809de7079ca0c853d0aa2154c7dd88e71db20d9402b8ef3296548d6a0c865924694b5694192d4a46b48d417e9060a46b4184a0c92352a1e403447580ef11be1a449f488ff0ec63fa2806d00d20c2465ca87d50f00d63bdaa87d4190d22237c83092352a1e4fa4a72944b01de4034a578ef71b9201cc03b8069032623dc473834b281e4a4426a8e3f24f247fc4bd890129de22ac45a83f3111248ec6e99286a9df506446f92350d2253bc1fe8f6a9def506434888df20c248d4a8793e929ca512c07781f3201a4e440d788ab07e60f7ca88d4ff247553bea0c94af2a1e53bc07781f311be48d434893e920c21dfc3c5878f2a2223e477b8dc921fe23b447b93b327a9512ea0c944b03425442702ce05244d543e91a88df28321a4447583fd1ed548d62919060a5c307cc970500da01a0bf4830500da01a53bc91a88ef03ce506442588ff10aa214ca17906111be1a4429193e92a1e4adc02f93cf1d1653648ff8fc512f62404784912711da1a8c7e994dd22693c260f3805f279e3c22a6cc1e729b2025491c52b7aa1e53bc46f900d28321a44830852327d2548491a88ef03ce212c47f885511f220543c592b70bea17a42fc94ed11ce4aa448094c511ee03bc7ef54c591f21d84a62843526aa1e7c3d287a309c2112494c8904a5530f9c47f52b7a0c2506434892b6aa1f50643489061109623fca87890125520ffca6952a9a832212c47f900d255223dc1a594ef11be1a44830852327d2548491a88ef03ce50bc47691cd227e017c9e790551f5249e46dc513fa832212c47f83ff201a506442588ed11fe4aa447b834b285e418447c82b723fe1a4446f878b102a1c8c29193e9239a44fc4739489246a23bc0f3923b217203bca008fa103623c6c7d791d1015602bc05886db23c93e8680692a9246a53bc47788ed20c2148c46f94190d22212c47f88f7069650bc15b912727d2079c7c052b787fe3a128e6d419109623fc46f869120c2148c1ff8f6a9b73449c784cf091b71543ea0c884b11fe403495488f70696237c34890610a464fa4a90942f2a1e25ec2fa91ff227e49e447384d501de503a954d0610ec2237ca0c86910a464fa4a57884b11fe03bc7d484d5087a0d049134f8182ae0d947c0500d91d617d4a0c884b11fe418446f869107fe403291ac8df20c2148c91a89012152506442583ff11fd48d6a0c884b07ce23fa7d5cfab2469543e83094190d220fa47424fe99fd223fa830c40120c23fdca8783fb2832539495491cd11120fac48051cd91fe237c34883f51f794186a0c83fb11fe196c954903107d62402a87c40128320fec47f88eb25521a44a8783eb12014aa646f94190d2223bc0f392a920c23f6c40a88f9239a4adc7d051cda0c2205447c82d100be4aa447781e711be506434891cd249625b447f8f3b0fca1f8c47588f721ca48e48f6819f0a32460a8e6d1cd11ee4aa446f941907f623fc425906ea39b418440a88f905a253bc02f880b1fb64aa447781e72832473483a82771f9a087c47382ff21e204048bc8ef3202943c648088ef03ce237ca0c869121e21a8c94a84011ea54a5640a88f91fb64ada878c81511f2017c1688fdb20ea473411195211022202c47781e711be506434888ed02f643c447f884b0c5e4a5420092b71db2500c7cf8e67240a4d747f750f187fe506434888ef11da05ec0f388df256e500c7cf902928b243c289fc8eb01e244fa6dcc1e71b7141868309419109637e2830d06129de237c95494190d224c2c80f810121e64304a4680d722fe0fec83788f7207a0fac480503d9fb253bc46f94190d225384868903d11d9418680f94ef11de079ca0c906111d6154487e5061a0c20fac4805061a5520fec80f88ef20c20e2c46f929503ce5064348907f11ce45e444290d6a0c3418495488df07f641bc47b9419203e18943489159203642c4a8983f50a8e239ca3e945b21cd42c647f88ed0d4642c49ad84bb25a1544e46f929520de23dca0c869129de544c8ac88ef03ce05ec89283f5027e22c44428ed922f2370413f88e70432051c839940b21cd406ea0c901f0326406a830d2a911be0fec83788f728321a44a89901f0c56189408088ff22b2)))) (q (q (q (ReplayFast.packedGroup 6 0x545c1fa8f60a6cf506434894b907f623fc42594fb2396428c30195210c5e4d9c0f991b51f86239a8e5d0a3239623ac1fd88ff283252e49ee93952032239c97093ab256a034c851941907f623fc425869100d6079ca5c93911bba0b647b085d3080252fa95ad419214623b48e588eb07f623fca5c93dd25c245f495a52e1a72a079c8e588eb25c203bc6e552e1a396428c47688eb07f623fca0c94b927ba4064473939503ce1a4442594fb11c223e47e1952125c13f0ea0c88ff109604042a3927d02ae23dc7e193a9101a4b228e5d3952396506434888ed297223842f58fc921464acc1fd88ff1096457447b910b11f2017c8018ddd059a0b5c8629466a2170fd47ff51cba8321a4491a94b907f623fc42594fb272a079c8e588f9221623848ae88f7214601ac476817b20b242e410a90f3039247649c951cbaa420fd4a0c94b907f623fc3489235109653ec9ca81e71f7646d447391cb2a3e428c476817b0c5e1e2c80988e122ba23dc0359267261e426c9498901040e447c7ca8f2f267e375c84081370566033c05481571d0a0cbc9a48e22a52723fc4259293110e18448704f2f83ce23b4103911f1f2a4cfc6eb9081027e04dc15980991e5e5154a0d942aa8ab0a0ca2a5013a8321a44a5c83fb11fe212ca7d939503ce3eec47090a300d6404c95993912a4218bc338866d27ea0fdca665013a8321a4491a94b907f623fc42594fb272a079c470915d11ee404c47c910b03a2072c82cc1e71b96542c07f9058a0275484a5c878b28321a441fd88ff109653ec9ca81e71f7623848099069120145f68be88eaa72b23bc476941907f623fc42590a3297223843489395254e01ac70589010d3e470447c805f270e41b28e0c3fb11fe5064a5c88eb27ba212c85188e10d2254849704e0ba8321a441fd88ff109648d4a5c88eb27ba53eca15827b256b428c1fd88ff283252e447593dd0d22212c47088f92a424b86475901911ce03bc9708fdd03e6489c91583f511ee3f8c0868fff256a382a953d39521460fec47f9419297223ac9ee901911ce1a4442588ef11c204042ab854724fa23dc9d492c9111e4a9ca1d88f8a72b506434894b907f623fc42594fb11de428c470915d00d623dc9ca869f238241a447c805f270e41b6a7481f320da100498050699112506447f884b0f164a9c45a881b2a4241a494951c1a83247041ee8fbaa72b50641fd88ff109652e4470915d11ee1a4491a94fb12024e5413c942b22224a2a9cac901297223bc47c878b2a42404ea0c83fb11fe212ca5c88e10d224d9c317860d0c160f848095367a8321a44a5c83fb11fe212ca7d81f31f754eae02f815527564d9a7e1c05f1f854e1ea0c938305b24e1a6eed0a328321a4403594b91bba147c3c7844b090e143c0f29394a24b06448925155a136455445754fb9fb60da41b394fa9d0b3e040758e849f53239c23a862f1c9e47c26d3c05f11f220346d34e8581fe52c2851d4b928321a448518ff702ea3a12851d4b90a465064a5790a311d60fec47f876327ba03bc7d49226a27b23dc01982212279428e85194b911c2100492450a3a972148ca0c94af11c21a4485193f111d60fc41fb88ff1f3e4a449ee80ef291d4fc685194b90a465064a5788e10d220fc41fb88ff1f3e212c9f885992515428ea5c8523283252bc85188eb01de0fec47f876327ba3ea491350a3a14652e42919419295e1a44a0288ff25164fc42cc84011d095016a5c9419295e148ca0288f711c21a441fe83e51f3e48ec480869f11de3bcc317913711ce3e9c219875b0eaa38fc7249246a147506442583fb11fd3bce0f3941902023bcc7dd8dcb110a3f6c85154058ec25012a5cc3f525d1447688e88eaa5d35064348924f2a420fec1f5840111fe240442592e929724e8c47f865b0c5e477447580ef02e244b4a5f9107240648ec2e885d321723a6c4558f2911ee0d14a11948f25014e8e47f85c9274552e697488eb02e20fec1f589010802548492780ef2972506447f884b0d22196c31788eb287623e49338885235251ec72786111e7623dc1a2942325aa489a79dc8ff0cb61d9c9648f3aa97307cc91a92e911d603bca0c869107d624041fd88ff109605c4a1d88f9297223bc8c4924f24ce2214443909b0cb610044b291a91bb251ec773905711ee0d147e8922722f2508ca00803911ce0424086854729663adc92594371e0e42ac05490a6a86f23bca1b80af221e3f6c8408393040a06dc0da8dcf24193f4647f88ed26b6216c3518fd0a2f323ac1a288ef01de07cc0b8890111fe50649139423280200ac01c88e7021204348bc929710ae3d2475a922f21721a8c89294591c063edc1ce9008a0af2214a0c88ff10964f5c82b8857117650dc8bc90c121cd3ade47f865b10963cec75b8eaf1db14ba61fd88ff08024ba42f593a2a5d350641fd88ff0cb6212c1f5890108022594a90924f0d224ba40698fd90c5e4774a8288f905a2017c1b490a1289e23dc15c821d05fe01ac06981f3289a48e402f94190d225094a6b90b711de538485c935d218d513ea279418aa0b506447f884b0d22196c31780d32a093f66a0c83fb11fe196c1f58901249e1a448e0944f11ed4ba6a0c923507f623fc32d884b07d6240420089652a42493c348944f11ee07cc8e0862f23ba509447792e91fb20bdc06680d521564c2c86082fb29c2) (ReplayFast.packedGroup 6 0x3b542e79160a6bb3f7c9018fe4a30b50bc1fd90049e7f193c79f53bf91ce112c3cb93bf1daa4614458535f91d24d7c225878526ba4fd27efcfdf11ee1d9c8514fdf9fbe3ff426684d320a20fec47f876704fe17ac4758ffd00760d1483290d51fee548493e810107ea4ba475688e911f24c4c89e93f29fbf3ff426684d320a243542f588eb1fee54843b1876111fe23dc1a08fdf020252e4474927111f244f475888e7044653f26fed44109bd4abe3b392aea407199c9184ffd92ca3ff41fd88fe9ffb3ff41fa924f0cce43542f588eb1fee54841f58401120248ec90188ed020a039c6fe922b265223dc888876728593ff61fa8ffd207217ac475924f0cce52e447490d51fee54841fd83eb0802240491d90a9240642e447788ed228a4c5c22588e701ea508c47b8f2929c64c7298bc90107f617ac4758ffd0cce4c5ca5c88e921aa17bc7fb952123e642743c2923525063cd476a8e8927fe2164883911120a62264913810d21c603dc8c58f2d23893cd64758e4b1c8a136c83e924b11ee0d1491390651e6a0404946514591d242fc2e79144a07340e41f58900a073548486a8667249e4344200923a9ffb199ca5c88e921aa17ac47595211e4a11e423b88e701ea3ff481c9511a49e0fdc1f095109ffb0fac7fe86670bd623aca5c88e908f23fdc23b88e701ea508c47b876721aa47d4913928309ae237423d8f25120239e47eb8f1f1fe623b41fd88ef263a401273cc8dd2a4239e4a6a83fb285e211c95293751fe13ff633385eb11d652e44748ff708ee239c07a942311ee1d9c86a91f5244e4a0c26b88dd2a423a54a3083eb1202538ca6a51f591ba17ac47594b911d23fdc23b88e701ea508c47b87670cce3f9478794e307d6240298bc8f9297223a43cc924f07ea548447c94b911d2114c8c790d523e63c942f588eb262e239c07a91f507f623fc3338ffd103e50bc81b912926ea23bc33781ed24754356a5c90d4a77f239c44293bf110e112c4508797113a3b549d390a5290146168529184a63b212ca1793751e4a4c74a5c88e911ba54849ee806d0a3240a47fb942311ee1d9c7f2949ea9c7538c42d88ed1096211c424885910ae3fc4a17921f24014f7698e93dca40323b442588dd2a4221bc4358847285e48049e94ff1a97223a4a9088ef0d3e3fc4444936aa403040490088eb11da05ec7e480ff27f14f7e86893dea9c7216c425885710b252e44748849108e5484a71869f1fe222248a8923311da50bc2f5921f11d5538e42585eb10b623b4475942f243e23ba959c65b24613efe7df93779e36112c0ab533985724ce28aec8b1133222ca899caa326862a8285fc8490f2e22aaa65c8490f2e22ba9f7c33127dd40e60d3895b03594d1e0f19346a9ab1e14a6a50a591ce150c8524dd59baa40e4a654f9b845601bc8ef5021929e057281cd03920422402918c3fb11fd42064748f2500da4202a37d4b928dd48f63339028a85750ac19b832f1f71386ea5c869711d13a467488f1b2961387607e805b20d54dce34f93729c3f23b447b88e9065e0e4c70f8e1d1c3648f49188f9b217e472c4738477278e137c47c821d2265501e7dc8fb7020203f40ad88e71e3610cca03546188d651829ebcff702ea40a272fc7671cbd39b64778fb91f6e3f6c73653dda97223a42f58f989cf723a47db81e31dae39ec0b052899eea22c494488aca6cf4514a205375a6ea068aa7dcfdb06ce44a2a03c8e911ce11dc8f99407213948d627d84df09aa39f491a540789be1354a0392359d1a50d2a90c6930d1a5064474546da9723c6c12c825b28da0bfa76bc1e31f6e3a9a9e3c8e90f324f1a9e9c1e3217939ee78d8fe391f21e648f9508191ce4d3c8f9514591d21e5c23d91f29e3f14643268f1ea6bb3a948fa50cfa172433c48086a321a21a7c9ae9145210147c67469440a40b23dc90291f104463f8c832531591d2113498a4e7791d239dc73d846b284d45be3cb916e9c5f38bc9e98ed6a7df078c9f74e899d123a4c26d51cb886600dc47354b9a8321964a5c4e0991ce03e47045449a8321964a5c50a387f623faa5cd4b911c2506434890a307f6512447f50a3a8320fec47f884b214652e434891cb2a4248d4a7d862f0c0e18149b388eb27ba3f741fa93d711ed4d9ea0c91cb07f623fc42595210d2253ec317860311de1814851923500d64d9c02f94b911c245749bb92b311ee4614a71900311560b646ee54fb83e648d4a0c869129720fec47f884b29f6428c7dd855711d6239c9ee913aa46b4d9c02f94190d2248d4a5c83fb11fe212ca7d952123962384a1d81f311d6372c0ad915d1f7603fc07588f70c5e180c30388ef1f6e542c1bc932712024d6c443875921c14f5e47f88e127ae1d7c430921925bd4d9e8e5941907f623fc42594b911c21a4447c936725623ffca8b952107c218bc480860726b6221ca2f5517a97250641fd88ff26ce428c2a488eb27ba45f29b3d4b911f21e2c8e5941907f623fc42590a30d2253ec9b388ef03ce545c47593dd26f601aca90862f01de18147ee815711ee53a49d48da725914dee47c941929720fec47f936711de079c348884b29f6545c475937b11ce3f0c85154e9a8320fec47f884b214652e4470869129d243cc05491552105545e47c936711de079ca0c869129720fec47f884b29f63eec47091cb26ee1e2ca90862f0c0a)) (q (ReplayFast.packedGroup 6 0x23ac91a93ef1fb9505e98694b907d62404a6a8ed511fe52bc9e388f90aa2505c7a38fa91c9a393ca0e919927064aaa942d30d0a32480c347840124753f8e9868fe311fe480c3478519250a0ffc91d4fe3a61a146434794af07ea239c90192850d9a3ff47f1923b1fee212c9a991daa50b239ca3c83fb11fd3f8ea5c930d1e36016c7f150219e3604048109284a8f34c341fa92030d1e1d9c3ae8757109623dca3c83fb25b63d1e986884b295e10041f590291202535445d88851daa3d1c7e5859322b54b6e98692030d1e3fdca57851911d64b6c0788345244d3fde9868ff7043240a2746d4b909be3a34a208e7d23e547c6a5c91f09d234c34a5c92831d221d743ab88f7238637f2a7fd4ff03553a463b383fb11fd3dd6a5c8abaa61b23a4a5cd4b9080223c2840d08103453e667cc88f0a75b50bc9d68f17278e239a73bc75711d239dc9868ed503ea3dd2a75c05b29d53ace8108156a6ff4dfc08c8eb31d2138669138e191e8948c691881e302f6443485e81a911d624647f3523183c648c49a688ed11d605ec88650d591d20da447c8799262a03f447353539fb60da49a99016a06f212ca17875d297240dc92788e71c3a23e486a88ef27a63cfc476506b91d241ac0ab88f920c653ec722908ea8f7480c81b8e1d11f251ec1f58900a7df0ce49f7523591d223ac07781571e3642748f992352506262493d530d91d21d5c3ae8519261a509a86ad4b921aa1d5c9834e6d9c3639b29b9d37311e13e667fe8f98a137426ca0ece1b115d405e70d88aaa10301ac84053679c364d9a96dc02d25b5381670288eaa6e7480c9b954d59c3653529e3ce1b278d48d627a9234a463193c918534d8cca48c28e1c03308ee239aa5dc33f11ed52be23c94af11d13de67bc94bb2385386e70d934ca49f0fac480924f202e23aca0e81ed03c63c8ca5088eea83b405c47586691e4a10cc26f88e9283a1d5c9b393d7269d405e9eb8f25278e23e41f58901249e23a480b81ed21263a9c2198437086a428ca0791691dc13a9e84993d71e4a4f1c47c901703da3a9c84f83eb1202493c47484d509be1d743b3875722de23dc9b3827726ee3efc9918fdb06da45440fc817b1d4a40ac3c28e34a1274f5c79293c711f2405c0f68ea7213e0fac480924f11d219a44ca86552406424c26e8e9326ce4ddc7df8fdb1c513a4e0f68e92a12710d4770834511ed3a4e74a8e9321263e4a714ce2906da539c85f911d22a205ec7a58e171cf53e4e4a38f92a2a323bc8a888892512457472488471f5545a670288f7066a0cfc9ff9168a02f4f5c79293c711f20fac480924f11d223c490190171cbe42a447b88ef03c63a9c09c813f1ec6523c26a84df0eae4d3c9b353d7a49e23a47fb93d702de48f447853d7a49e23a4475866927ad427e1f58901249e23b47548175249e0fac48088ed1d5207b442d8f25213e19549e388f911d245bc26f84db20fa10cc21b875d11ee23ac851940f1dc250047029095067e458c423921ca64723e4a738f2511d23c6c9bb819b03c64c8c47790c31fda38ca72fd2031cbd41c678d8e9520e13a964768f25278e23e492788e9245a47cc7df93771fb642fc45688ab21363a94a17884b268a4b143ab84a7283a4b5a8b4cf1b22d239ec9a888eea2df23a48b79367245a3efc9bb8fdb217e434c4564f99a4063e6284fc655213d4d1e0bd93469ceb39d4739946109a93f7e2cc88eb01de523a955d09d20c64aaa851d2832222167c91355219ffa548492794b9240623a420090289ffb493c2f58ffd21463f7c7fb83eb07f62404a24913b22224d7490194e321195126a90944924d651bca0c946311cd3cfe20083eb1e7e2402a24c40107d60fec1fa890128924acc474526ba4d652e4474526b9ffa0fac4b283fb07ea52e448088ff24d601b4473844b20963ff42f588eb1fee3f940778093244d3f967ef92031fc949ae935840107f60fd4a5c83eb1202548486a88ff1e7e23b44b28fdf207e3c3c825900524063f92802d4b90bd63ff49358ff7200a4dd47ee88f6a6eb10041fd83f507d6240495988ff1fbe4dd490192a4a6eb17ac475890101de50bc0d3937527bd40161fd8fdf12ca0fd420094b907d6240447f952121aa3cfc476926b207e3c3c82592032009412e4738ffd21aa17ac4758ff72a42538c42c8857209653549af88f9213a47cc3cb93bf1daa23dc7258345057249f408092049e1f0fec1f589010bd63ff447f8fdf1fee44ec9ae94e324063c3a81fc5eb11d63ff447f8ff72a423c6c229844b0b9e17142df88f911ce42fc016913b01ea40fc7a8911126ba477c08794e310b2215c11794d5240e3b54a408415242149ae93583eb12020fec47f83f52a423ff486a840129724acc9b8879712ca3cfc4768e430f0a3b5442c938300ce01c42f58fdf1fee480c0498091012a023491d8fe51e0e421c9138de7032a433a935c40107f60fd4a5c83eb12024acc47f91dd24d650bc7998151034d49aea9090d5080252e41f5890107ea0fec47f8f3f11da4acc2f588eb0ba649aa721d1dd0bd623ac7fe90d51fee54847738e4d1c86393c9168ead213a4e0c47c8f1b0896239c016806d227603d48138ff91c12069c7a88389207e3e6c7a191e702160e9412a92571ea94ace2f58ffd2a42435447f8fdf1fee4acc425923b1e1e4014a6a88bb22fa2164a658fbd205a) (ReplayFast.packedGroup 5 0x146490184011c3648ec85c8f991fee4dcc75490d111de23b49e9934703c63ddc86580ff11ce51140d493c7012202540468071012623e471190891f6a52c4a168de728da50fa846d30d07b2480c70d840120524a14a17908d0b3246147e288ff0a3248ec85c8f3f07d62404a6a910721a25184a329088a50b4c349018e1b0a324a140f6923b03c623bc34f83eb12014a16a5c930d250a480c70d8ff711d603bc1fd88ff0a32548478b87670eae1d7447b9423244e4a0c74884df1e3641aa913c8eb01de0d149135423a61a23ac07784772846239a78bd30d1e2e548494292031c363fdc4758fe301de0fec47f8519211a444485192271c8239d4a3b932511ce06b4a88947a9e2f4c34a5c9521250a480c70d8ff711d63f8c07783fb11fe146478b93a509aa136c94190a31c0a41c491153a5a61a52e4475942f274a3c5c0778e1b0a321d9c3ae88f7280247c478d8e050066493c4735401a9724c3447580ef285e06ac3b388f7280236f4436875d0eae477478b8e1b2406146426f9283244e3864702833f1ec63c6c71391f3213a4c2474e934311de3edc90f9431247e4c4489a5285a61a4a142008f98a50b4c34a5c92031c363fdc4758fe301de0fec47f8519250a3f7498288f929d6239c23b8f872506024c27093a5230a3a549a793669f0f4c34a5c92031c363fdc9428fe311d64c1447c94eb11ce11dc07783fb11fe3f7428c92271c3238148888f871e36510c9b6908d274a4c0c84e8e831dda50d498484e111de10d4a5d8ed69ddb4c34901922308ee146477693ff1d2a459448084e105be10d4a1e933911ed4c16a5c930d1fc60fec47f92031c363fdc9428fdd11d603bc28c9305244e44449d6908ca60b4c34016930529724c3470d851920c63f8c9019283012600b427093a511ce39148c293151d2a3fea7eed4b9261a23ac0778e1b0a3213343b387570eba23dc01d8fdd067e0cd47028f1b23e64c244778ed70f3223e2942c1ed03c623bc986937307d624027f1cfe310960fec47f4fe3a9724c347f190b9250a0fd4901868f1fee52bc28c93531ffa463c9169017283a426c78d85d90cde23bc8108eb30c5e03bc0cc912501fa064407f88eb1f6e239ca0a843309c224e43188e229ffb4c34901868f1ffa10048144ffda61a52e41fa87970f0a4d4c7f1928524061a3c7fb94af0a323ff435b83fb07d63cf4480911126e6441c4778ed51fbe13849b38e49204218ba7f1d30d0d1e1464901840124754a16942884b07f623fa942c3fb261a0fd42008f9926a64a147f192030d1e3fdca57851911fe1d9c3ae8757255e51e447b83eb12024dcc47792350866505a91ad4b903c6))) (q (q (ReplayFast.packedGroup 4 0x37fc975931a9eeb4c347ba94b9285e3f6c7f192031c363fdc84684011f324a1481485f5282a1d9c47b876307f635ec3ab875d226649d48758d2719124abc6b28519247642e45b58c3924962ef481d9171298223bc60093311eee50ac78980fd01de03fc1f58bcd11ce2cdc97e89011ede39449e38f0d1d5243448d988f9196a2d7c5eb81a9233a410c5e491b9209239648d2924d298e0fd46c294d521ba3b548d08ee7275e37d47bc8e3b296a3754a038e1f011a388aa03d4b9035223bc7bb94071f6a4e3c03894671bce3462a60d30d08024dcc1f58900a85f4c34200942f03c623bc9b983eb120150be9868401285e23bc9b983eb120150be98694b9285e10047cc8fe32406386c7fb908d250a40a42fa94150ece23dc8b888731fb64abc3ae8519247642e49258f772856040407e80ff07d6239c48084331d524344a6088ed03524dfc815808d1c3e501aa15d42b29fd3f6ea5c930d1fc6480c70d8ff7211a10047cc94150eba14647ed935306d250bc47c90d50f3239dc47781e322e2420481b5353a61a0d9c9a9541587f623fa846c3fb211a0fac480508da61a480c28c9285211a505447384011f32386c91d8ff71fc64dcc75488ef11da078c9188e1d285e461447c88bb07b2499a846d08d07d62402846d30d297223fc8468fe3250a) (ReplayFast.packedGroup 2 0x3fdc9428519211a505447784011f323f8c81485f51fb61d9c47b92af0eba1d5c91d90b924963aa486894b91bf6381c7088e0f1f0206b48328f1b1e4a472c0498e8ca97352e470080eb1cd952e647794b902be3ee4717938ca9734c34a5c88ef01fa239c23b93c711f237fc7db94b124823c6c9a1909c9bff)) (q (ReplayFast.packedGroup 1 0x1004478530da61a0fec46e88fea61b4c342008f7503c623bc9b983eb12013dd698684011eea4dcc1f589009eeb3dd41f589009eeb4c347ba92031c36) (ReplayFast.packedGroup 0 0x261a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000000000200000200020002000000000120200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000200000200020002000000000120200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000000000200000200020002000000000120200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 56, 97, 113, 129, 153, 253] 0x2000000000000000000000000200000200020002000000000120200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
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
