import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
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
def ports : List Nat := [0,3,63]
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


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a433849) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17e2ec578ab)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x117197) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043e841) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1a233c668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f80e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ea2d452895) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4e01c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x104159) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ba3544e895)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744d88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x103175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb6d66234)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10616f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69857)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x20220438841) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de39c678c7)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3446688d)) (.fork (leaf 0x10616d) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a804)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee35c5b897)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10215d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x79072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc568ab)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b47586b)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x85)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1131a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744a815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb155b2b4)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac668cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11d80a)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb5563234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128820))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1be35c678c7)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xd618c2582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xd219431825) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc05792f0)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x105175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1da394668c5)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2d452895) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x87)) (.fork (leaf 0x1762b45582b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a859)) (.fork (leaf 0x19224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x101147) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x102175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0x10416f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c69897)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39462865)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3446684d)) (.fork (leaf 0x10a16d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d639c71863)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f63cc758e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0x114197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10c16f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1131e3)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd4179452f82820f8a296cacd0d1a1c12295c3190cd21b04331452986260c3c179452783522b32292c7870a3d148e4418b8d110d14864b8897305e1147e449888d05f1147641f8a3d10fd146e2a2889310c114661cd85178996125a289c9110a25145656b834f06690ace15988d90a27245417c44cd899613343b445118b4a2b24063850f81ee03e4179450d899e125a163c8b3116e0bc2159cad511aa0b1c46c42b185620acc179450b9eae3d9a1c4c3891b89141e1c48dc28a0b0e246e04503871236fa27fc3891b79036e06d8cd889fb036c66b44fb81b6335227cc0db19a513ae06d8cd0828b051466544e9828a3322272c145198d138e0a28cc489c305146614147828e32b226fc147195513560a38ca889a3051c65344c7828e3292257c429188d12a62148c44894b10a4621449588523102249c38718490f561ea8c14891b0f54609440f881e301a21cc40f18090e0e5fb843907062fa2245c43917c91226563869a890f2b1c34c4485958619ea241cac70ac91206561854c84ab2b1412a447d902a271223dc07906ea03a223acacd0e1e2d94386445f8d0e1c32222c7130cde1bba220c6470c922ba220bcad90ff6275c4cb407d80fa0bba1e8cdd7102e37621c4cdb9000236ea1c2ccaf0cee32c21c0c7710ee61dd43bb82f9115222b4574437f86aa0ce21b2c1a5159900ae074802b01dd051e65083191945051665f8cc10287050c349869515a2051c56d4143959a050c0a28ad10d2e2b6a1b0ccaf164632c206dcccd068e333a066c0cd18ed002e0058c8718ee0d8400584210852321c06d8c37188e31640058c8918de318a1b0cc4b1636313206dcc77185a2c3c617400b8882036c2148c49084230ec20b8c2b07aa306c1bf836507020e141c4836100163d947b18baa8017002c5dc436186c22f1a1c4c38917a10e161c28bde87030e045f7436586ca2ffa1bfc3d11819036e2148421070e0f542078c5d18be312c6268c47186e30e46168c27182a301c06d838306fe2f9c5f48be317ae086c5ea40db97ee036c5f8444198e6318a21cc43917a60bec5ea443986fe2f5a214cc3d068630fa210c387082e30a21c3c42108520e1c1c1837f17f22fec5f98be717d22f8c5eb821917a910a62078c0888430f5460b4417882e103c1e88c0a882f0f5460c440f9802000c60143d5981e0bfc60843d186ca0e1c5fe436587020d945f64381870a0e045ee438587120e145e7438987120f447b18f6117510f460058bb687130d845e2438786ca0e0c5f5436587020d945ed4381870a0e045e64385870a0e1c7b08f5f174d0e1e0058bb4870b0d845e1438386ca0dfc5ec436587020d945e5438187020e0c7af8f5d17490e0e0058bb287030d845e0437f86ca2f241bf83811eb63d645d0438180162eba1bfc36117790d961b2837f1eba3d6c5d1437f80162ec21b2cbbf06c32b145dd400b95822eb2004c00916b6002a1aec00916b2002a1adc00916ae002a1a8c00916aa002a1a6c0091696002a003c009166a002a002c00515f2001a1a3c00515ee001a1a1c00515ea001a001c00515e6001a000c00115e2000a18cc00115de000a17fc00115da000a17dc00115d6000a17ccac715862b92179cac515822b8a178cac3158e2b82177cac1158a2b7a16ec00b1572002216dcaaf00150b6654e800a85ab20ac00342d39052001a168c827000d0b264128006858f208c00342c59042001a161c81f000d0b0640e8006857f206c00342b58fd6000a154c7e900050a463f38002851f1f94001428b8d6e001a144c6b5000d09ee359800684e31ac4003426f8d5e001a135c6ad000d09a6355800684cf1aa400342658d4e001a131c6a5000d0986330800284bf197c001425d8cba000a12dc5d3000d095e2e780068497173400342438b92001a120c5c7000d08f62e180068477162c00142398b12000a11bc587000508ce2c18006846315fc003422f8afa001a114c57b000d089e2bb8006844b15d400342238ae6001a110c571000d08762998002843714c400142198a5e000a10bc0070a5a00120fbc0070a5600120fac0070a5200120efc0070a4e00120cfc0070a4a00120c8c0070a4600120c6c0030a4200020bec0030a3e00020a9c0030a3a00020a8c0030a3600020a7c0030a3200020a6c0030a2e00020a5c0090a2a002a0a4c0090a26002a099c0090a22002a093c0090a1e002a092c0090a1a002a091c0090a16002a090c5070011047e2828008823b13e4004411b89ca0022087c4e30011043627080088217137c004410589060022081c4810011039e1c28008819f09a400240bd84ce001205dc263000902e613080048167097c00240ab84ba0012054c2290001029e11280008147085c004408b82a60012044c1510009021e0a78004810b0534002408382960012040c149000901fe093800080fb0494000407182460002033c11f0001019608e800080b7046c00040598112001202bc0810009014e03f800480a301f4002404f80b20002023c057000100ce0298004805b0144002402b809e0012014c02d0001009e0158000804b00a40004023804e0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x2b2a373c6e715951bbe3778aca8dd31ba4565458d93362b622a5ca6515b914263a68ace89ab264456c449989322b72242c2ff0b1910063cf8ad280130024284425d95962b64098826304ba12121fdc3fb08022b9a252cad91456184c30140398072152c565409389aa024c64a8c8d191603fc564440f9896313404cc09915ad024e2528ac918c6319c2078c4b012631320b9c17315951ce656d84d715b605041c34735813a026c1774733959a058c09d8364826f2b3409b81b3035d1cc6105804501d11c6e688871b1a2514ce2998ad8872b0e54177453585f620cc2af85348e5f2b34389845e8e5b24944968ae88d531aa45fa44ad895a3cba387c4ad1e5912962528c808d331a6461041a9835230c2383c1bb0e562b32382cad100f2082c0f6470195aa1ffc49e88d48df72b3c2cf86fa8dff1c1c56646fb959e1dd43a8445388ca114c57346f795aa0d543ff88dc8deb3c3c5208f108de70d0c2cf89310bad1bae6b187791ac91b9673c89171cf51b7e39481d705f21b7600282f28dab367c1098d9c8d9335c46b98d631aca355c5998d4e8d8f38a444a8e2a8d83249c57446b78eca2b42199cad706662c5419e46b584a20fb2359c14107d51ac62cf893d0d5f147c33d82f8835b06b456646ad86722cfc19946ab9226243c57445a5916a145e28b8adc8953169456480c715fa030a231c46302b610c2249c8390a7e2172109cad304261f345664429959a1a442fd44218db21b6c17843e787ce2b6a1c3c4690c5d0d8617d853486231b5436682f0857b20c450e8864828f2b3c3aa8b750ea1051603f80a905dd036e56886890ee61d9a066c0ed161a03ca064c311061a2b9a04fce29057a38aa005c3610d56036c0a283d5197a051c254849300160e1c2108429193a322c64f8c4b18c603246258c8b183a027c56440c9984a30e40668c4b1916032461640cd988e30d46228c5b18de03346414493892631546318c6a8953318c2548c6f190a002c64f46ab8d2e339a1b0ccfb19f21aac674836119d51aae1ea8cb909d213f426fc69719c90f5626f86ab094a32141ea84a918e11aae64d84a518fe31dc64c8c8d163e322a252c3d518d6318a207c38318a10f561c1849318ad0e0e25286ab0d5a0f5420786a907051ab634c8c228d5706a461946a997e201345f946a79b56001c6d646a59bca00146f346a39be620d46fa469d9d520de475345739e0e289478444ad895a3cac3098f28895b2b642b98f2b095a3ca22b9c57315b91a6e7a3835d1e9112be7a780091ea112a62498c5b095e06a42108c36892712a434d869909251a6e0d48c348d3330745678c1f00c62b2234bccdb15a61b7466e43d19bb20f4456d82531bad07b60f68ad08d2b19d43a6469395a21a443e1876a835330b403d8c2e834b388c71b8e391c5238ac70e8b451c29020656681a5010206a233fc34305e519ee3fc88648ce324e44998ae88cd712b452c849e8cc31dd43b9851e8cb3000413986588cbf222444182c30cbb155c17c465b946a286c50a4659846a08aa32bc753159d19564f389ce88173bb42058eee8ca7287c50a465195aa2b3c2cf874c8c9f20c450e8a148c9b2b6c1c683f907cd192629682f087ff3bb41ff8eee8c8f2b34384863904660be231fcad9132e2e244cc463d8c6e1e242a1463b91a62b5231ccacd0bf6099438446378f1a1e4428f46339cf239ec2e5892f15a9121e56685fb0e12050c1328486895b12b43098ad8893b127456e40ab860202ac182462f84a20f8a30dc96112c60bc230cc6eb1595185e3638ad28c2b2b34131826b0e0d184e53c8ace8ac720ec41e82f0809b158c0268acc8c1f0fd41fb82f28c1b0ea41d382ee8c17229c45882f88c132b5446c8b8911b5181e46a8ad48c0b12ac1c884a08c07264c56c46019dda276c77745ff925624c417c45fd9256249c49882f90e462ba22fdc705159917e656c83f7025e0f2a2fbcadb04920fd42fac3ed164e0f9a2f9c4f115ad17c679884db1e6515ce7948f2b0ae629b456a45ef8d222b6a2f6c78315d117ae4ee89e115d117a64b6896b05e1179e68b8d2a8bc316b43b445df95a61aec3cf45dd91ba2b522edc815148e14da2ecc38d0b0d17562088ae68ba72b340d78b270a4d148656d8a850a4217464e48b8d1399173e33586628b9b3c5c1a88f188b9739e418a8e7a8b933bb477789e713d20be22e3c20b01e5171617c85c38ff223722decb0b01d9168e35e8a148b43392c730459d8d7a291441885788b373acc1a68eb48b173cd42c5459786662b5a2cac39b092d164e3b68ad08b1f0e4424c45698ad23cfa2c5c5691e7915ee2bd8ad48b1327544e98ae88b0f12ac24f458193962b6a29ec2b50a7908fe11f85808b0b1dcc3b6458390e621ac42f458190062b622bfcacb0dd609ac37445678ace2b422bec33515ad159654685648af70b8c59b82e48af32e7c50a45778e2a1c6457445759dda0fe477745739e5212cc795457191122d94443456f90d221c442f456b90ba2e4442d45699e720d6c79d4567950a159634887648a9b1a3c56d41af835e2b322a4c70516fa1c1a2a3c33315ad150e447889115d1150640b8ada866f0cdc56b453d84be0bc229dc3cb166e0f3229bc881172221fa299c7ff14ce264a159c2b315a914c61f48b3d07d5126e24d8adc80c7018c2d28ad481132b641e383cf0112) (ReplayFast.packedGroup 6 0x17662ec8adc80cb04bc0bc405b80ca016c3c5485995ba133c3c5884f83ba076c1774843836606dc294413b82761d12420c3a307420bba41fc171165205ca309c1b3036e0bca2fac5f515b512ce30984b315b120f62f1848486b30d6449e8ad4905b0a0414182ee905725944b382f08ef7150c3bd851e9053203c3c14827856a0a3c3af47d99d0a3a1c2e58e6d1c9e39623dfcadb07e613041f647b99592031c58380c08f6b3b3c77045039d863a7c28147af9cfa3a3a3d4ce551cdd1e9672a8e688f3f38bc721479d9c0a3862353ce051c3d1a8e35386a28f3335a46be46df9ad2360a36ac5731aa51aa669e8d528d4b34f46ac456d8ada34aa263c4c71a111a866778d088d37131c681469799de340a27fc4e30f7e39fa271c4e30f7239aa271c4e30f6a395a271c48d0f5e3912246c3d10daa38c21e8c3d10d4a386a1e8c3d1091a138c27f8dce87a30f44703448d8cfa12343d48d948cfb17343d28d7e8b9b17043cf8d6a8b8315cc3ce8d548ae715cc3cc8d3e8ae715b43548d2c8adb13ac34b8d1889d7131c2758d04898f13842638cf089ef1c840e786de89eb1f642e044dd949e25fa25dca4f0ad90df655686a0842b2aac33e416f842a05ba143c37d050d12de26e84ba84b3137412c447789ee11da194c4f7065110e627a84b687070e0c63d84390d36324a270c38309c2173463e44ad8ae612b23e6c7cd095920967758efa90473ba477d48219dd63be240fcee91df120767648eda90373b2476c48199d2e141a40bce771d15203673a8e8a900739dc74447ed9cea3a223f5ce4b1cc51fa67268e608fcf389471d47e59c4e38ea3f1ce251c791f867138e3c8fbf13ec70843899b120e223eecd8b07111f6e6b08d748faf357c6ba47d59ac235da3e9cd331a9113f669a8d4a8017002c69244e98016348a1c1c4e90706314a274cc4f18d112be7a084ae89bf3d047a2409381263432245c0931a15002e049800b1a1d0f562458cf281271f4c26f84fd09d2024c1ea8cba8fa7122c67b47d1891633d2257cf43095d15a679b8568895b3c94256470f9e461c3a2b9cf050ae51f3678185728d333c0434c469d9dfe1a62283cea50a0d141675185048b373a842cd869d1d59166e2cd8eb88f7f399c3dcce530f6b39043d7ce2d0dab385c352c3d11c0513ee6ea84fa89f3374c27c44e59ba21392351cdcd09c50f4627f86a30d4a372c1e88dda8d4b1a946f446a38d4637da1c4cd9b071113466cc84d0892b365c24a46a79b26123227fc7a909fe1a9c6c886d51b411a9e3538dae8f5335ec3d2cd670f3f35443cecd3b0f3334a4354cd150d2f3404275c4c719d913866488438898f1a6c34b84eb09c232cc64784c68d2f1a5c66f469b98f217366278c6483532f8c0d4450b97c206a2257c50b095e1a6c7a644af895e3d52285c50b0b9a1a6c7a545cd895e3d4a2b9c5cd1e2a15cc78645cd8b9a3c7234cc6991e2615cc78546998b9a3c6a283c5070d3a3ac2283c59b1d791416282869d1d5d14162cd8eba8a07140c34e8eaa8a07166c75b44fb89f6140c1e88de28a071a946f844fb8d4637fa27cc4f909f60f446f044fb8d4a37ba27cc6a31bf9139627284f907a2377a27cc6a51bd913963518dfa89c7138c27283d11bb913963528dea89c71a8c6fc43898712138c36a8da889c71a9c6db44d18a0e134436a8da689a31a9c6da44958a0a125436a8da4892b1a9c6d9448d8a06123436a8da2891b1a9c6d8448b891613ec0498cb709c9122e34b8ce2887310e427c84e309a232d221cc69719c106a624a81a90d32123421c848b0d5119e633c8ace8cf71dc43ba87770ee60be4338867a8bfb24bc2fe449795ba132424b41298632058c09d81288d8339e473d86330d81195656d880b0ca91bde1a586f68f2b2b5c1b586ac8d6b2b6c26486b486e30dc419c405d85fe0234039805c8b9f0c642e7464585fe01dc02e433b95ae2534048833a888b111456545198a322b7208ac721039e323464586450dbe04545644791860a2cf41834033806600b4079475586122c341814753959e1d545b5875282ab0d1c1fb8139036604bc0aa45d78b3e0d0c3c8892d0bad16f62de80f08a7714ec56c47098e122b323c5c49715b9127e24f8adc87c70f8c56d476b8ed62b423b3c76715a11d463a88ace8e9f1d3c56747698ed22b423c4c0070fc11c2e3858acc8e1b1c3456646f18de22b2a16fc2df15a91e0e00087ec86a30d4452b476d932a2b623b2c9c715b51d8e4e78ada86b70d6c54f4761800a20b23afc9c515b514064e68ada86bb0d7428040c381862b2219ec33d15ad1d7619d8ad68eb70ce456b47598686175a3a6c8db15a91d2e46b8ad48913050c244422b800208aa2ddc07b158e16ea3a4c8d915a90d361a68956878f0f1c56c4745863204a2170c2e115a90b8e1718ad485cf0b9c56a42e585ca2b5235cc3470d711d0e17f805c818f031c56440bf817e2b22060c0c1159103160628ac8805f0bec01741ab83562b321e7c3cf15b10f161e28ad887970f2c56c43c987922b621e6c3cd15b10f961f28ada87db0fb456d43eb87d62b6a1f4c3e915b5069e0d38acc82f705ec565417582ea2b2a02ac00300a905c60b88aca82ef05dc565417982f22b2a331c3190cc507c60f88ad083df07bc568421f800e087a0f9c1f315a11cf64cb8ad88e77266456c46ed8dda))) (q (q (ReplayFast.packedGroup 6 0xbba19ccad706960ce258fcad1150a1a443b546ad8d5a2b5a58ecad51ca2172c5524b1b95a2135c0a081ee962f3bd477b86011dbe3b8a58aceed13f23bba587ca0f070a13ac2f3856d0e3633fa586cad706f20dc419e809510592a7e3e28a9e961720bc41982f096132b5c19e894d04f20f02583c4f115ba2aa45694aff90622852204c9db08122b6a57ecad704ea217e1a7833489d31e9c567400b870a13a457e8cfd15f2217c0054afd8916002a57cca9919d125c675f88a71d810e166578971195e32c457c8385159d2be60988aca92e32b6433c8cb08deb1bd456d8f1112e22b1a507c1a9159127ee4fd8a0f15a9280e5018ac890bf0f5404942c58a7e124c162885e95ef1c6c6754af595b6094422d83e295e72b542cf89310c750e1e1c38ada95e32b7426485d893f327e44fb82f880cb06cc0324aef84a60944576c893127d2bae44286390a3d23064608ad8861f0924187875495cb323407f8c8a95832b042804ae395b21fec43282d309a92b8612883670611260e4c18acc8a570bc42f4868f0a55246e48d8ad095232a1c548849e805f00c4017499193222b5a43acad905f221d43fd82d310c92b7e22e8430958f29145664873959e1dcc4394ac5959e1dcc3398656958729142b0887e84df142413787508a931524566406b8c1e14c202fc06b00bd2b06161875e894312fc25184a0957f2b5c13e8abd86ce0cca4c5c51f13160be2045c3e307d6092404582f28e272b34389868508e9273628f89cc9577391c4bfce5f1ce225fa2a5c95b0a950ade15b82f29573132c250444595961c4c337844516c21bc2034c06900bd10ce2198ae6956f1c4c17c4ab58e2a1c22175c2eb05d217d2559cee7104a259c77a8ef70aea3b7477147f18fe21e0a558cee31de1071e68881c71a252abe56d813907ee14c23c0cd630f023592556c71b19fe1a5a555cacf0eea167c55047b3959e1ecc3b88752896312c41ae4aa59cb239b47404aa1959e1d3c5b987508bc32b4428f86610bc12a7e2d986b68707318c1c1450b8c82150a0d4c50b007206a254ece091c392a6e77689f91ddd2a6668881bb1a252a5e73c83251cf52a5656582f30c2600d40bd4a9393262a26449893494f7135c128830116920c2a53ccacd0d0e1404144870c94e72b6c1f38b3b07d529b67688ee294c301e407449d193a22b3252fc4df095d273e56684290d22273a52dcd110e52344a52ccd391a81295e5668ad10d0a1c3413d859294ab2b3456886850ed609ec3864a53912624ea528c36b149f03c4055850e847b08f42c947859ac61e146b245ff9cf217fc73d423d848608f43a44a418ed2099c35b4a398bba095c3034a33849e0f8a518c7f30f0511ae2358acc945b09fc13c82ee94432884565843b15b21ffc516822e945f220c5c588849453155c4414a218a8a28c449b459d9446167250dcd110e42344a50bcadb1dbe15d440f8ee51dea259a507cdc7047e3722501ce9b06b23a724fdcdc7100237224b2c3f312c927ae3ff899c93c3358c3c78d6493a31a4451f8429139f0894386497f902e1f6440c8e93103614144bf499b8ee2266a4e3c9c715b5273617c86af0ff22d8443145c39256170a4e5c67313b213523bfcad10ee61dfa15ec7ff0579272628780f4938f093c2fa49c584e2195a4d3c61b0c9d266e3bb8ae8933339c4742405f80be1d0a4cbce851d25191e0ef8191044e191a024c04910cd26560828ae69327147c17c8809111126461a5857c93171fec43049858dd208a43774983947e10a24bfc81f1d8e259c4bcced512ef3b9477a497586da0cca4b9c815147a22224b8cf0f08d63c424b3c7cd0d3a15a438784df0b1612ba4b2c3f115cd255e15182ab066525563ba82f892a7050c1f1491d923a2b6a4a8c3590af9253656b875b168215f24a1cd2f128335046ab4935926a2e2c49f493b8a8a24ea49fc559148a221249dca23126f217c5c28860926b15645228882890b166424245db8ac2176a490c51f05f21fec15e426384c61d4a48fc80905f124761f8845507d5246e3ba85b10ed1246630182710b1908ce2a2885f0466186229cc53906c1245e56886850ee61daa483c28b04d21daa476ca1d0b8b1ffc117c85d045e2192159cad50566144c2cf85c491af2b6450e895911ad118e21d846291cb2b543ff8a770c0d238e2cc874e91c3129421984a315cd129656c87ff0cea129246ecad505f2144c2cf874c91b72b4426b81410e09236617c82d3058a1352259ca7b09662b52125c5090496195a46bcad9072621d246ac39515a11c0656a8a770e01234e3d385de8783025404b82ee875f0ebc1e0849e9193025404b8840918f07740ed882c918708140d648c18ce627e426a477f8d121daa0bdcacb02ea2c840bd477b8a3e1dfc3bd48b9959a291c21446cf8d9e1b2c17848b182be0bba457c36b01220cfa456cacd14721c6438445d18ba22b6a15fc87f11060afc32348ab8d861afc17848a98a7e0d82453c97915ba0e961d2896f15b5227e56c8a770ffe1db22e7c6bf0b9d161656886890b09227617c851f1016222243acad90b1a1cec3fd867305f10b2639d82c90c0521ce339874e90e325744af82f090d31fd43c143958b5a1dd40e1c59316f61da20dec1bd038614a21c9c9d713b20be2106c39307290816102820d15cd219e018809702b200ba42dc24f0455) (ReplayFast.packedGroup 6 0x33fc5978cfc90273bb44098eee980711ac600ca3d15b52ffe277899097fb2b6433a87ff17f713545cc860297f314a4183433f867e0d4c1a28ae6848b09141154bf795961e9c37a4bf584a6093443f4bf395b6132c2974bf195b21db45c3873a97df178c2f282f097db06e40da8ae697d72ba43bb8a710ea12d3656d838708d209445a683e497d3397477a8be79ce23b945f2ce8517ae2eb25e9cceb0d422b2c68d8d1d153233f434b4b6f951e13243af4b59959a0c442fd41c5959a15840e24b578b362cde7408e830dca39943d246bd947e2adc35e871096672b6c3488a3f0ebd071656687cf085106fe0df81c50a510e9656d84c9074a0e1a3edca6f06b51f563ed87d51ac635946ad8d4f1666353254fcbb915b926b653b8ace872b2b441ca85230a3e1dec344876b136226b429b48e1823a2382400cb6f1001141e283880089cb141c5ac4495892a1392245c48b1a3d20760498d209003200440e44fb90023b5a27cc4f913f613ec7094a4d89f2383a3dbc4f91c191c9e74a8b568e47172c56a85ff0e4e1c8c360446b949a11aa101c7b704062b223dbcacb0f6e2b3a045c08b15b529e630d8bd28233054c08c482f94f22b6a23ec47d15b501960328aca8e9720bc3a5496f95ae0d9c136875c91a7058c59b483d91a62b4a359c5991079161e4b48add12b225bc2c38ad88a572b6c26586b2896b12cc25a4405831a14aa017c045005d0ffe7768eef07fe1012409c41510251d263a48ad48cb32a7c568438f871e093c32c45a78cd21afc33145918b4e164441e46a18fa21a825f1c06d01dd2f863ff8a1d10b90e7e1ce839f05dd2f7e11582ee97bb18341154bdb8ffe29dc46f4bd98cd21422541c39b15b5152e56e88b51506152a5ebce9316ad2f562b085fa97a70bc4188868b17a10afe56687c3057d2f463368662979f2b0417c4bcd8a560bc25e5c39707320bba5d9cbb315b12f261b6833e8a57054c0a7852a813302645644b0181de2c040784bc796de2d62017c08f02b200ba5e2c60115b52c0e2758b5d0bce2a6467e40f381de2c0c0794b559d02166e5aa8e910b352f0e68881c91a252ade38b8ab697830a2417c49979ce2265c5ab4bbf9c5222547154b459c522d1471547af8f5e140a5decae708ae06e42934bbb8ac2220a5dcc4f115ad2ede40a851c976b1da45bbcb770ecd12ce2598ace88fb28f423e4b3b96762b225d9c675143e180a08cc2c70909044e4b281130232183a5d8cad11a9a1bac5c0cd571ad91b0e5648c630d8525e640089788f0b014430940b387c602cc1f5470b959a1a1c52386ff17021c2a2b2c56515a10fee07d80fd07f6143a219c43708651b266b986c91a9a355a302c4cf0c091e061ce885a8cef1e043c282f8880b101457345d59dda3bbc20585d483ab358c3c78d6483a307440ea8ae6826304c433b8aca90270fe42098adb05e6279c4094baf9d0a3bd47498ee516ae2eb64008ed4975701e459c4ba995b611741f14ba795b611741f54b13880e276c56d40eb81d22c4c0754ba58f4e142233ccad90cf213525d1c2530ea92ce61828b3906052e863e286b6973f01e41824041808216f2031c06315912e764fc800305e52e4e49883931723000c18f82f2971304f41f14b85807e0bca409c00305f11e0e4098782835b2b340d58b0103592df650e887496b7082c1b24b17959604c40bb47ad8f4e1eb40ba405181da01440744131826219e456c402b956600ac05582f2956b1b1c71942d190ca08bc16882f8956703dc03780ee8f832b343e08ab4942f344468981cf03ae0bca501c37512e301e4180408782e6021c0ba496782861a441f3481b81f603f45734819819e0bca37acacb0cea287c374458f95ba12ac2c746c395ca2d6a34dc5e50d86157445444e1959a04e40d981aa881f0d1c17c43d5847e2c2c3c141a983521bd455941a995b21bd47738825162e259a08ac3851592103c67e83d51a0e2b340d48c631a3634746888d130d2e0454270456d870a33f456481a918c61a6c56685e715ee15b2282c6f5140625c471187e10b421fb440c881b142e3b5476385051d263a147388e5d034a392255dc6f5140625c471c8e491c662aea5bcc38519fe2b345658ceb15320f546838d1a92ff1bd4501897112fd2dce37a8a1696e31bd44b34b6f94062062281c9711406140a2cdca030b351f461c287d08d4727ec35144e593f613922e6c385141e17346c144f993f613e23efc9fb0fbd122e1c2848a96d30e141ea44c7941e0e142634093870a024a1e8c38513f6283c1e846d5870a283c36a45c1870a283c2e044e3941e27ec1c284e2891b283c1c289fb091a390a5b3ca0f070a1a6a33ec385141e19f25afca0f070a17346be4b5d870a283c2b644eb870a283c2754b5b870a283c2704383870a283c1c14573870a283c2b98d588fa7002c3e944fd801613f23e6c6f50f9912b637a84ac8d331bd434c469d8dea1a7240ec97110392d664b8881a96af280c282450794063a642834b5592e23b12400c9711d8d08fe400823f15a904fe09f874496970bbc5a4c24f06012cfe3648d371a811e3e3c9878f05f12cf612883008a832b3c3ba814684a7094c2a04b3b818a2bec061474b902228c23a4c74b170a1d2259bc45d027a0d922a5ca670a952cd604880ee96571584523887e964b28fc56d406380c62b3a591c27304ee)) (q (ReplayFast.packedGroup 6 0x3592271c38509c6399437287ae8b173b7476988131dc6162a3f8c8070fe122be1a788ae8b173bdc2c54ca58ffe18ea5e8cacf14ee19d428442d785ae2c62414ccfd10522b32118c23115b51b36366868b17a1327e47688d696672054599482996ce327a3fbc7f7105116264a789470b11328e5548ad299432a5c179831f9cf20c7c73d4c9f8bce2bdc27f4b919cf239ec54b8b910bfd32460a1855a85870b0c52f47218e421ca417c45d195b60e4c3b185d110161a2417c4231951a11f2111c22304621c22530c36b14c1312e4a388829863324417c4c17905e0be24f2ce79063639ea4efc9df13ca2ba23afcadb0ebe0bc25b9c13102f12c0e3bf85e094bf22145b18888941f2e5c31d44bd95ba128c25e849e9133172c727470f8eea1dcc4cd889905f1162e34c84ad0e1e15a42c58a5e93f708a437f481395b63b747718812903b1c3c2c547e98946129c573448d891a2b5a361cc4b0d8517c671f85f10fd1140e2f88c30835317c427d81a916e6305a27fcd2718962c0a1c2ce3f1896349c40e850313f6283c1c284ff1d1d0e2671f85f1071132762f881a8957738fc2f88aba8a0b38fc2f885048adb312c693856c961f349c6258b0e92ff17c44bf4c9b8be22dca5b8c5f116e11e7e71f879e8b9b312c69385cc8fd738fc3f545a19c7e1682263cc4b098d1b566258d270da917066258d270b81138e71f8d27189620742714b6798962d9a33ecc4b1a4e19f25afcc4b1a4e2d7a5aecc4b1a4e2d72275cc4b09d50e0e62583828bcf349c2f345739a4e312c2b947d39a4e1f4a005cd27001634cc6a545698be215a22c5c5f10b15326671f8e46992f349c6984c959a4e34ba649ce3f1c913246405889d16c62212647c94b0aae264a3afc5e90d1e1d7a646c51f145d322e4a5855d10fd303e0a38c0e99132b7425184bf093d321e2558b59879e0f4c24f45258c7a14942a14b1995ba127c59884988ab72b343e4855b16b10cf62be8b19067925563b989548e8b04b43a24b33951a2cca607c7510ea612cc6074c85987617ea641c94b1585265639a8546891b0dac2cb43c7879626541e3810d0795042e56c8add0946127c08583ce87a3349c71f8c4b07a21e7c4e0848c881310241a189f89903001c5734c7f89ae2ea263ecacd0ac2291438445518aa214e263dc6df09292d165658037159604b4224817286e70dcc0044135826a04ac3a249c1968a38522f8c5f113822b6c7988a8f1e6517c62f88ad093833cc426c8f3289fb349c69884fc8d93357436441bf828613644e08a72837b2aa456e40c9837a06fc06449c58516271263cc77903fa2b4263acad7106a02641b585468daf1b5c0ae8acc827704b409d4b3f95a2353c6ad8b3e98e72b742678c4498b3053c2af8c5892871f440498d311a8a356c6b88d851872053c5268495189e22a46c08bd3128635b2622cadd188a1e2a638cee31d022fa2637cad7069e317a458cbad1dc9168e51185a282c305844584c6d8f321a8a635c55f110931a6405888496230c1c588830898cf358c0fd8d6498cb0ccc5644c6195ae1d745a1875a8edb04c43b64c5f95ae0db462ec0910eb9316e6258c7715ca13aa62cc563145d1c16267870498af01ec0744c4d8d86312e6258099189930666a18d571831222e2b0894b111531563db8e208b1f12ac1c8858f1662127a629cad706963146048875a989f20dc41c82f098930bbc03bc0770601311e56c8a1d0b1931165a7849c988728fc4ac8a1497132b6c42082511711310636c8662971f16045c78500881f0c7c495840e92e3135c4b84a0384a2135c5014313862601bc3c84c3f83aa30f624a8d6d1b0130ee02b84d097d3166c76844d18c1e259a187c529061e0c1403782f2892b207424a4389903a1f546ae83891ae21f7c6c287e709a216843db87ed1c422f1c71b881f1c922fa45b846a3903a1a8a61cc81d09a11f7640e87dc986f20741c443d1903a0f42246c81d091930d61288570881f103c1794c33860a0c0c1bc8253111130c676e8adb09f63b940d488251da22dc476686011de930be56d82510d6a02141f1497982820fba02bc30900ae0c023f4ce091c4606943f08e490fd239743f68e71178e3a1440f8bd712f22dc2616c669162d054e0c68153159a15845ac4bd192c62f42615ce850fb230a63728e6494b335c436486eb14b1309e5dc8aa9093d309656786610ea5153626784c90a9a2b42589c04b0199233e54b85ff0006183a466c51f0d5e151449b425784ae233c46682d088132c4c20482f298471e3c5674c21959a1a1c38e870c983f2b4452b8b6d14a9307656887c305e21a2c2c947379a221cdc68949e193c22b3a60dcacd0ac21f2431c48a19c5222847154c199ade34dc3544c179d963b420f8c40903e12f064c28bc10ddd2e6656d875f17321d9260acedd07ae3b7a609c7cf0d221dba409cef11de6180476687b4856f3bb477789e91025027e7148e2b013e0ada608c6f116c32d843774c0f878e04c60988ace8f632b3c2cc85088f471e8c3d88ae8973b156438b870883e32c4c5ce408383e2020c0f64c0d810a0fb2605c07b0ecd2ea656d8141175124d66018a3d17e503ce03680f28c1738a43058e2a8c8f191c49a4c098d1e198a603cadb08d22fca602c07906d60c0240ecd8f04063632049c81d01262cbc68340938126347a597cd111a26) (ReplayFast.packedGroup 6 0x20c468a8ad91b2e133c192836b012201e46028aa918e612340ed81dd145a029c12a814504b21cc4011847908de03aa303c079197201346ca43259b2e133c56b8ac91b22300c56d8ad31062345456c8edd15522a8c5c18aa71e4231cc0ed81dd1af2366c19288a7163212cc1b585871c9e32fc4b68bef0d8e38546758b69012613f464b8d371a8a1f5461b8e8d106234547668acf1cca3bf41998b231c021f7c3f385a110aa2b3c2cc86b30b221d2403d8301060a094c4978a5f0a86181c28f48558bd20bec2ae855105de1b0c0538bd316220c0464a81eb03c635046a78d631aae2154693894290ab35b47108d81092a382470e8abb10a61722192cc03159e0dac4188d1715b62aa45c18d1515b231cc0ed81dd1b360c4465f84cf10aa0ccc56585990d66164403d80ab06020c1412980a714be0f041778893108a2254424851f0eb60ce4014803100461d341a38325081e2a5430980b100a9215642a859f00f20ccc180830504a6029c4988a5f0782211442483390e99215668b852d14be094c60248538b3e24c43a446078f4209ba296c84d0a3e19946604311997e345456c8c7303ba133c56687c90ac214b42fd831106d62b342b087c90d66164403d8cd286230c446608d9d197e2b343e485610a5a2fbc60d831119820bec2a88855109a214c5e58c311632167c3034d9d85f6345c5e58587136a2c6452f8aeb0966212c4238a388c0f12cc255860699a7334c5754d9b945a2af26ccc25314bd365e56b836b159e2b445698adb1a6e2b5c5648d911d1a2aa47908ceb16d2024c27e8c971a8a1f546a68d5b0dd635c43ee8c031062345477e833301220ce43568e4f1c021f7c1518e150d8e35e40fe8c950d862f4a0fec7e70b4235346ad8ad10dd635c47668ad91dba2b6c7328d411762361c61c87b71c4238dc6498e5d1ce2205c5e38cef1b023bb4777849513d210547048b911c3a3a147198bd703f93656180802b04a60d1c28f888486bb111c253835304020d726c9c399179628b4433455b92d62b343488d8d0ab617a26a8c037175711241a78b2305290f1e56c80fb01fa354428742a786ce133c56c809100f230145d580ab054e16f407d80fd0a1e04bc1e3810310361fa408d83c89b232c1c56b413b812e04ea6c7c0f9036e01526c6c5b30d65327e56c8a77193d362e4228849147136263638e329b071b642108c4f146135fe5c184009afb2aa456e4d7b814e0bba6bbc8d50efe0be26baca8f150a31126b9c6c719dd2fae5f58ace9ad70d1c04f4d698dd6353a33fceed1dde172420a84130cfd310e50e8c42968f2d1c184413b87822f2c09d4d6795b6275c40587629ac3055c09d4c5d86d631726afc20b01d1051656e8c7310b207740a24aa580f2082c07541fd8a063264552859a83f7358c6b281d503fa07ec36e4c5186d631425a2c203168933160da8cc49ab313ec7724483809a120a6aac6a319e233ec3cc4d5387962d3c1e24d51825e0f1a6a5cceb15962b3467f8a991a512ad655a8c989a9338746954d3f8c36345a0a9c68b02a534f61b58d1e9a7739e473d831b86360c8c5734ced9c2a1b1c67642c385a60b0a08bc117022534d656b8735091934ce5128d169a63361461c4d2f864a103a3aec36b0eb92d262648b4905dd346e68d8c949a5b13dc6894d2b9c66326242fc26d10bd34a634b85e69a4b20d455ecabd15ad348e01c803710b906060c081749a43396473641d19cf239ec65083230636074268fc075060134666c084951c11345e5c18a149a2b28744ac8b831429343e72785f09a1b335c7774d0b86d61cd43564d0397ae3a046814d098d12276433987730d71336640b8e85178e2f5c66c4ce79c6e1fb46498bc71cba207c7388ce69a0b179c6a1425581560c0412982549a07166c281446f824211ba680c7c917a933ee2f386a88c9339e473d8a97081f24c42074311959a0c443244cf98d5231b267bce331932396267ac7ff188d2f3e4e78bce99e70e4c2c04cf19a22344c50b83430e4133be7328d5b14b2361461c87b71aae35b43f28e211b0238dc24a8c931c121fac676ce1d1575339e5d78b7099cb360424a4ce38bce350c6ab48198612015c40c4ce180f21cc266fc4bf02360c2266ecceb15963a0459b8a97063e1e7c50b879d0cfb19f43514bcf905e2f3a66dc09b00ea03a266cc81f175a25de4bb8b7099af104c20a82f299ab25643274cd384a60c02668c959170628f43274ccf914e33363278ad89717144c4c982f90a3e2e2c3fc87608e272b343e18712866b0cd456b4ccb9dda10247774cc995ae024457e4b9d973a2b32663c5590e11226672d8e6d166e226474044a39596128c3f48bed198b07fc0ba4cc380de2c02660cbef05e215741b04cbf92d61d2a5b9c7510e9e080c5b94cab8ffe28746554cbb841203b2341ccbb15b119963328683188104ee0ed813a997b19bc3d386ef04f61d4a31bc6370a4932ee53b88d6996f16f465b80ea997301e40754cb78242206a65ac7a7159d108e564842508462b5c1b58332996729d45388ae8996302c4057817484af0d3c50e8a770e021bdc2cc8c4f04ad32be17885b58b6a1aca656c7ff143a29dc3014c9f993e2b6211ec775047932ae339899c99531e743cf47838fe61e0a653c9150e9131e63fe899c9027158c645458f8b1e2b7234acacf14ee1a52403cd6318f2)))) (q (q (q (ReplayFast.packedGroup 6 0xc2410a8b72871f0e3c5678a2514322dcc4cd866118950e3e6bc85550c662794573800703fe150c0bd803705b105c62438ceb16d2024c27e8c971a8a1f546a68d5b15a21bac6b887dd1a822ec46c38c3909f22b6426485d91c9e1e2c24f8c891e423a34565835d0aea3b347328edf0bee35e42aa8cef1cf22a5c4f28e010c262b9c1c78449069e00dc5a281ff0eb605c41db82ea890f2de464a447995a21f146c68c0307ba32fc23c8ad10f8a235468b852d0622270c52f4479936e26cc5818a5e86232b443e284c91a2e0dac296830114be01ec4df86b685b300e449b425d936e26cc52f89170bc10856493899a822b0b3c5658ad715920b0456c8bb91d9a09545698d8b19d62da40498c971a6e351456784fd180608542cf8115192a350416c8aa9159a1f2441885750992399477e8f210bb21e2c72781dd03b635e47468d9b1c2a0c443638c1b0ac23b7c2fd8aeb06d6050c129833307ce0c0459188cf03c6380412e42d995a62aa46758b69012613f464b8d371a8a1f545658acf04aa2b4c56b8ac905822ee41678215022a32546a086c90fba2ec46c38c3909f22b4467e86c30d2e2dac2cf8acd0f9220c456c8d8b099239946018efd1e42176472782d915b213242ec8e4f1b161e2c7908ad10dd6353456687c906ba20c42ba8ecd1cca300c77e825106ce2b8423c830100ae39ec027829503a638042f387b70d521b7c24a8e091d1a366c2f88505025a30542ad8d3307950b6670a86c7183615840e285fb15d6050c12983e7119e35e42aa425d9ac60e2210acd8b18062aa42c88acd0f9220c456c84c9159e127c2ec878b09661d240ee81db042a132424f84b315b217643a4878b159e07ac4288c1b0cba2a8c55386fb10a624b43d08543186508566cd8311183615842fd8aa3154e17f468b8261090e1a7c1be821512fa09744bd874f05220b6442f45fd959a31f450c89430bfa2e8a428c36714f516462648aa915a22b343e48ad91a6e2b3c7328efd1e42127c2ec84b31c9e1d2423c8e150d8e306c63e81c515462a9c3918d790aab3a346758b69012613f464b8d450faa2b443758d4d1ab635c43ee8ecd15b2361461c84f90fce16843f68bc719362eb45eb8e851ce239746498e371c421edc700834f18a114965e98c9488f32b44566825106ce2b841808853125601ec52b82f90006155464242cf97062b4a161ce3519310b0612a8ad315922b5c6c584c9159e2b2c6018aa914ee28743ff82c101220dac4188d151a2e258c4c38bb90bb21acc2cc8d3f0c362a8c553837f18a21ab4691885d0bba219412b821905860d1c10187970a2217dc31c42c38ea60b6429242c1943a09545698aa915922b5c6c584c9159e300c1678ecb04aa2b4c5548f210ffe28745678a7715922b5c6c584c919d62da404984fd192e34dc6a287d51cca300c77e892f058228745548d8b0992300c6c68bb90f1620c40ed81dd03d6345c30d82fb06d62d2a160cd4f1062345468b8edf12c625845f78bb90f16076c0ee8d79186e2a8c5c18aa71d1a366c160859f0b32186c36182fb0aa22f4c42c82c3162a325442d8401167e09cc3e48d851c022b346a58c390fbe271c60c87b7118236042ff8921092a234468742c18d8e38547468ceb16d2024c27e8c971a6e35143ea8d79186e2c6450e8d1712c2258c5f78d151dbe353c7658f210ffe2b3c53b8e651dfa32442c8861b05f61544428855d10b23804361824f0fbe2f4c3f38c951a822cfc6ab8d8518721edc7108e3719261fac16081f703aa35b46c084951c12387455d8eed1dde26044f789f50a121e8433888568583147c17c8a5f11060b041bc84790e9124be3ff8a1d159e29dc6c584c918062b446c687c51a7e20c468a8d1712c6258430d8aa3154e2fbc2a88bdb0b3e0b0c20042cf81220dac4188d171772127c3c58d9100f2076c0ee879116920b3c17d861b0b3224ba6c8cecb1772300c50e8acf01220dac4188d1712c6345476f8ceb16d2024c27e8c971a6e35143ea8c7707062f4c64a8d410d921f745728aa91e421ffc53b8e6515963bf45688d4d17621bac6c38c63187213fc27c86a90dbe12545268bdb0b3e2a8c553837f1d1a314c3ad86ad11da393c12b8e01162a19cc56285f109aa1e844f686c08d671c0462845918d66164403d865c99233244567465d8a3e297c6198253059e0c043a48379125619744414c918ce61354145874e8587287460187a10e8e13544fc8c9105860be460d89f30bea150c6cc4c91980611a46488a7297b72b3c048836b17720dfc19c88e4968f0a8c55e48578ffe2f6c43282d111221cb2428cd691982157442b8851110a220c5ed88e504a60de45a34d3f943a1b6436d8c4f1a7d362e60188a7071a2b6450e88311a2d2d1604c83c1080201c45a24d6984da2af2693c50f1601334e2648c05049e0dac03c870503b6077439a8731169526364c689871a2d2fa65d68c9a9643018c59d485592ca2152044c0fd15b20e343f48088962335a46b6485f8a4a297a2fccbd70b36141c0d4445390be2b5a0e9cd111a26285c0e98317063a114a14acad908920d3c01b826d0bf20ac414a4943959a158452f8d8b15d524be380875a82a72b343e7815290ab1fa41924479859e2c42237c4b30e910f261ba8d1e864b2b641e78b21079109665f48c9c84ab2b4c6be8d9115a62b2456b8adb1806) (ReplayFast.packedGroup 6 0x150a016c14d102a20c45668a8918b2157c29a888d112214dc425884706f2314c46e87cf0e16150c355827b051229f418440079806045456d8ad30fd22a8c553850b15ae2b245838cbf102a20c42428ad1000e00b46018adb197e20542428ad115ae217c08c402d8bd20bc468b866506d6215a003cc03022a2b6c65f881515a612145688ad715921fa45518aa70a1602445658aa915ba334456c8b0706ba2e0c4188acd1512001c56b836b1806045456d8ad30fd22a8c5c18aa7197e04642cc8815090a2b4456b8b0715522b74564802d18a6229c26788f108de309a016cadb023201ec288859910622b3454488150a16345c42d804d01d6084c6bf87a1005a2b6c4a2840f120a17ac60b402d92e62a4c2a18a7d105d001e2f482f11a2e19943468a250cc62e3c23e813114fa18f4082841513ce104c208847305f2143c23f834302de335c0038acb006a0c6401d802d02d230b2003c5bd06f2047c1b18973000e2b9a42bcc5310ae013451788d191262234424884511b9215e1058cb8800f001c2a1463d9aa62b62285ccbf102a20c44a58a5f191616d442b887f112617a43328c8f0a2616bc2cf863d121a1d6453e850a90bf2b6c40a836b10bd216e5668aeb145e14dc3de87cb10922114473885b0a85217e03d820b012203a402689090a6d216e53888de90af322c65747e995ae2b241518b071579103640d8cbb15cd0f1e3fc8761114a228c4cd40fd81f603f440d83c70fd21034192485190362cd2409cad10b6e1f0c2b2404181f201023e7cacd0f7a30821adc9e306b50a6e347865c852f0a5c14d83328f332aa456e472784f20512133c34b1299098e13382628dbf2514574469f93be3bba32ecad10b722e822fecadb0d1e08c22f8c1db03ba2c8a242cadb151a1d7c2db84848b9b05640ab82ee8b572d7c351459184da31ba2adcd0d1dd9103e481840e83e735e4672413b95a22a343e1813a80a707b402981f28aab2b343688ad1151a1f0c34889830d6e157c2db85e88a2316ac242450598a22b5a251cb3315b511e65888c18881f24143b143b78b9a12521c7cad9143a1ffc301438989660c92188c81510250c26538835a859f207c4bb42c1989e1e0c17842a78bce1a9214accf11a6e2d7a12ac5b70ecd074e07f80cc834b2b4454685b90f9e04ee34886b68243080c288411595a635f45698aa919d62da404984fd192e34dc6a287d5022a31dc1c18bd3192a350436487dd15ae0dac564809105823b3456c825515a6362c2648acf1596048422a846908ce38543638bb906ba32242ec881b1c9e2c0403c8ad11a9a2ec43758d87187213e43f385a1035e352c35486df092a293471084c90bb2393c23486c71c6e324c72e8e651ce2205c567809106d60d7422a84671b16322440d8b0100f22b443758e151e423bf474686ad1af22f1c70087991c121a8c70e879d1b121e7c64c8899059d04867908ad7022a0dac564809105822b6412a8ad31b1613245678acb18062b343688bb910620d74644849f0bb212cc0908acb15ae2b241608ad917720d7408a8c77070633ac67e869715a62b343688b69012613f464b8d371a8a1f545e98c951a821b243ee836b012209542ba8ecd1b1613245678e6518063bf4128846515c20a9c02b830115a235345d88d79052a074c03d86eb0f86361c6c08e010bce295c61c84950fbe1edc70486a9034a388c3cc8c930fc21a8c3f586a71b12326409d8edf1d1a25fa090c121159a1b441b580910992300c1ee8c050eaa0c04568807b0f86295c09d41218612301403c825304921e44429860704260484575804d0b7a32dc08183c6861334dc63b838317a632545678ceb16d2024c27e8c971a8a1f546a086c90fba2ec46c38c3909f22b443758d4d1dbe1b1c70a836b01222b642ba8ecd1dfa3a343568e011af233ba167c7d90e4e166c5d68ed1193906be0d181a1019905c60ff8209043d04ee568885313a20be43fc892b06fe177208acad315522b5c08a8acb159205c46bc825515a6362c1608ad91ac211a474686c71c2a119c593845517720d7441885751d9a13246758b690126325c69b8d45159e399427e8c031dfa3c8464485d90f16393c0ee813b02e209542648ad707ba301209dcedf0bee06bc3c581dd093e2b2c0cd818902f2271c1f388590276094c0188ac302f60de40ff875b068a1fa20d7cb79192a35046028253049e297c42c8893111a2254018815903aa2eac70083891cf239ec54b89e5081e184c102803d035d09764f28c810d8105e656583b1076e05de0bc8afb02ed085601c87ac82e32b4c5548acf04aa2b4c56b8ac9177220c4167811508d211e456887c50d8e385423384550582362c69b8efd02e22ee412a82c115b22b5c26485d91c9e2b4c5648d8b093e3c846758b69012613f464b8d371a8a1f546a68d5b159e2b443758d710fba04542348e8d0d8e38542338455059e2b2c1ae88310aea3b347328efd033608542cf86c317a632546a08bb11b0e30e427c830915a21f146c68c0307ba32fc348825d06210c2676f8d790aaa33bc4f28e01089200dc251421584aa045423485610312066c5dc82c115b22b5c26485d91c9e2b4c5648d8b093e12cc6448f2115a21b1c70a846708aa2b2c1ae88311a6e2b3c7328c031dfa1d245518aa7071e2b443e28acf0992300c1ee825d159e345c1b58a251432)) (q (ReplayFast.packedGroup 6 0x45460182d7000e0a8c5668ad10f861b443238acf16ae2ee45cc8ad9071a14145a2834b05652e665dc83590a092e3e03780f08343068462b813a971301ec5804b7995a216e43e28a5f0cc21da2032c06515952dce40f8e5916e239cc5d74b6b8abe30725afc7290dfd277e28f89de96b3008c01385bc94d712cc5358b1896af2b443e189429643177428f8a2f0ab2144c159874906b22c825a2c4b314d62d62599c893145e0884431431b905a0f0432240659cf239ec54b831f063607fc0328a948bb7252c2ed4b2794ee1772591c81512962caa16bc42305ad2c76129881518092c4628f8c3096070dac4bf4a9391d61bda11bc2370a092a3e48d89ac8bbb167c65342d194720b442ee4a7b814e2162513c51f113a155c29149d3944e274c2c64a7181222f224f7ca4d1c41278e6b5860a80bb077402e49df8ab222124a1cad10d0a1dcc4a146cf8d9e2b324d6c51f13261564517498385e204c4331498196da164a4bfc4cf173d25f617888710cda180a0bac9550ea502960c48175014a02c40d748538d4a11e2367c6cf10a60bc24bdc2030d0125de0ed851892bf077428c48538abe1f0c214408d811a214a497c9550ead137e13d8512895f137c25746b395b61a44425468195a61f0c2004077899e01da16bcbb9022a300c50e8ad315521a0456888311a2e229c4b0896305ae2ee40038ad315521a044188c03143a345c56888a7159222840ed81dd0b210b5e35982d7092a2b22359cacf15922b5c4d687ff143a300c28286b306b20d3c37b85990ad623ac47482f1043214da111c22305f11a065dc8ad715921a041a584948d032b2c5dc811518062b4c5538aa31062287468b89630ffe2b5c5648acf14ee02444af8873158a018c10187a10d0214141ac86f7125e21924afcad704ae14124a1c59316da245a497c9130a85243670489059762339238fc71d0e3e2ba2481cb510931239e4b084848c8f191c56648df87061a5a46ece2111a738dc34648d1812215f2340c037069e02fa333c9630cce1a0462048a189921e2a44ccd2b058622843ce81d518d9217e2cd81a890b72b3c69b86eb19f1215e76587b48fbf38043ef48558f522d5a380c0c701821ee4031870090a701d407840fd81fa2b62425cadb151a20545cc484790aa2b62419ce731d0920be01f860e904b00bc5ef47f7945e088449b47eb80f22c023f4c03500a91f7e35386c71a551f761b18964811303dc07d80f901111e6e6968d108f3331c477847659aaa1e723aeceed03e23bba390cd110e42344a393cad706ce165a382c011001a2e22332c96d0cc913e63ee84f88d8730dc27c46a38fba1f7a2b4cc370fbd137e2b484de8d37324c3f5468f9926397a346cc931cb9122e2458c968127024c64b46559b0e30e226dcd1d1929136626c8adb151e136c568423d847a2b4231ecd0b15ad17ae6698ad08b23366c56b453595422dca298c37915ae24f43ad80911591047e36d811e84cf099c56b45118eba2b5a285cd6915ad13f64298ad4892b314456b448591661fda23fc70515a111f663f8ada88e72ffc56b43d582fa06341ea446f8716056c21d8ade850b20d4142440f914e25ea1ccc59115ad0d761cc8d60867b139c1ae43099afe2b4a160c33d15ad0a562988ada846320cc34d418591a62b3201dc95f0d1e173a016c8991639001e5678ac91806045456d8ad3000e1e640c28231043a205429b83790bca0a5441c86c71c2a00ec67586c317a632545658c631a2a3b3456c86db01321b94554879b1af200b2155c03501f206dc01f8054852b2c1c56b418595a608c45648c0315b600ec41c8d1515b22aa41448b0715ad00ee0038ad304622b2460181150076001c04c8295030900ee567821d15b6205429b837915ae2c1c629803a852b2c1c56b4231959e2b2c08a8ac915b62b4c3cc8007013208c46688ad91d9a2aa45c18ad7160e1e6c6bc8aa3154e0aac63b838317a6325467582890d8e318c1b58e150dca00b65b4809309fa325c6a387d5186e31dc57284ff1a861b246c28c3909f21f9c56b8c531c9e16841ae8f211d1a3b7456d8efd00f21ab47008d370f6e1a9471084791c6e360464984951cba38244018e1d178e38cc64c802d1cb21e7c739879d1d0a1a8c5eb8bad1dca20945b88ef51dda3bbc2058413082210544f38cb70a1e01345808983159a33f46a7829485570264601850b05460aac2a3428995ae2af413f8726846f0d2c3804231959e2b6c08a8ad1151a300c569800715ae02644188815197e1d7c11b80db15462a9c583879b12361adc3b4851f030a25cc51789451336286468b89a1171608941a84185854612320b7c5e90581001e0038ace823f2b342af81198f86260a016ce591ce63a143d48d02800f2b5c1b58c03022a2b6c5698ac90fd22b5c583800718a600ec56b8b0718062a8c553850b170600b40488cd115b2082c3ad807919722c040c28197015e02c40bd403b95b62a8c5538b07102a20c45688a8d023e27fc0b7803b0efe1a243dd811882df28bc10c8937069e141208fcad110622b6c68b82310d1223445688adb04621a244188d171432289454688150ec62a9c5518aa915ba33444b98a2f128a154c4cd811f15b619542f5863d0f4204c43a9411f85f2246c2cf87970f762faa08cc76513c6150a01dc88d11262b4428982f91236167c3dd874914e2) (ReplayFast.packedGroup 6 0xa5c13f829d01fa2d3c5e580750a5a12fc1858321063a046c30983c5025e0bcc28787e881fb2b4408580fd15ce2fb40ff8209043e12a407a418195ae0dac4f383d3092a02442468bdb15b22b2c19e8a6304b2074c582845708da09fc2068c891796023466d80b1015e064c0c041d395ae02442468adb07a620c45688acf0c622e5c546890111f225cc5db80db0cc2013428f87690b3e1d6410981d28c631b1c56b89e707a612541a58e4f01221e542118a631e4209645678efd1a6e07f229ccad1151a246c3bf851f145e25cc10c855306f20be4356875b0ff224f4431452d90362b9c10480f489531de41cac07b03850a3e147862709510a3e56887c511aa2a9c5518b83051e251c31686310b0a147c52f8c310a72196468b8a1914910a3e5c18aa3154e2b443e288d5163e08e4314853711060e54147852d1a2d070e0e18ad08cb317a44d889b50cb107f670a8e011a9a33ac5b4809300162b4437587d715962a6463b83830d42346c6a38d5b1ae21a8c7468d7903f91e7e76f8e370d1a38042d08e151d9a38242b28e1d1cca34ac3728e5912850f5e7468d4d1a6e1aa463d8e091c3a34ac3478803178e207c5b88ef51dca2eb45eb8e851ce6396c1eb879e9493266c0e144a995a21f1446a8b1f144e187c3328537051e2fba1ebca490f390f4e5648ad70122096421186d508aa119c4f382d7011211a43638e1515a22b2c56786eb1a9a33ac5b480931a6e35146ad8d7100161f5c54c8c4d0d42346c6a08bb10caa13e43f38a95151e393c2d08f2115b20cf44188e8d18062b4c1c681150dca3bf425e8b4517b60f4c4238bed1a9607fc10486a9043e31ec3bc8a4d1c4238dc34683cb1af21d921e5cecd10062f1c3638acf1c2a382c70e8d2b1cb239cc4a18e8507ae2f5c1e58bad026232743a78ed10952166c7008e810e4e1ea258fc585144d2a565548ad2950b0d141af8c60949335e43b249e795ba2aa456945559a8215524e7cac918c6316a486cbd70dca3a123afcadb116622dc54688150ebd23ce00c801700362a5245fce370d3522be129887e912f31b43758ace8dab108c0034567959e1b543758c6c8acb38043638e091c6e1a6c67645559c2a35345688e011ae511ae3ff885c84b32b3412c8adb14922b4456987c30da2159c56e8bb9117e3b3456c855504b22b4c457846b15b62b3452488f315a22b6c56687c30aca39943638e151c0233ac5b48093001633f46838adb15a22b3436881c518ee0e0c34b84db1a8e1f546a68d5b14b21a8c3f38efd0f86159c7908e8d159635e469887b71c4238dc34d889691e72d1c5644897959e34dc5908896917f096456988af159a2b6c52488311a2922be56b836b17bd159e56d89690acd225e7008d19112d140635b85010ed51596480856489eb16ec27a88be912f1b1c71b8e151c3a34ac3478e71102e1f642728e011dba2b6c5eb8ced0a063bb4777859b13ce104c0168cf117421c9e70a86c71951159e5688adb150a2b343488567163e273c280c2410a0109665e98bb904b11c3e44b870e84b30964235cad70f2a0244564432584ea22ba191cd23018d096612c8b47159109664188ad3159a1b4456887c308d615545678259116622dc47942598d8e38547008d7919d62da467e8d0715a62b3448686d1159e313434b84db15a234dc6a08bb119ca1bac2358bd31dfa0c8c7908acb1d1a09643638acf1a6e136c6a08bb119ca382470e8d2b1cca2b446a68ceb16d2024c6a28d5b14b234c43db8e211c6e1a3c73887d900161bac3eb85690fce1a6c40b8e8d17ae141c56b8efd1596334456481a90a0a0d2c2cd8e4f1a421c9a12ccad91d9a0c942ba8e4f19d62da467e8d07189a1a5c26d8ad11a9a024c6a38d5b14b234c45268e211c6e1a3400587d509f21f9434d8e651ce2205c5e38e0904b123ce60f88f311f62db447a89ad0a6e1dd45b5490d95ae0dac5ef48f3959a2b44486891b11e623dc57586b70abe1a2c1634bdf884a31925d5c8a717552f6e56b834506c61d6a305c59f0c750c8e2aa8a6317a5097673d832304b9027e04f83430c152f4e56e8aa915a52f261a28964975f3114667878a97570e346664b7791f2240447e88ff16ee2222393c7271d02085c0ef85fe84b333ac5b48cfd1a0e318c626869709b635047328ad11a9a024c6a38d5b14b2002c3ea8d3109f22b2470e8cef1a563b7c72c87d9038a39b45eb8c77175a2b9466e825897470d3c4b74b7795a219845bb890c9743179c3b24b9f8bfe3a025cccce5164335045d8455597322b4c5658b2115ba0b5c56b8bb9064a15545644b998846001a590caa915a52b064078c8292873b3456c88031ce6250a1e9cb5716410c9656c838d095617641e98324951f2b641c68c8692872f1c5cc490d92862a3a42dc36b01223182280c5011582241c17c47659a9a216c56847279d022cdc18f87650f3d191e03a87908af316b42c945558aaa2ee415180910e4d155656784230c8e289456686d118062b2c16b8ad9089220c47468579022a2bfc3638e151c9e38046758cfd0dca3bf47668bb90aaa35345b4809300162b4437587d71e42341c6bc8c4d0ad21a5c3f384db0b42351c6ad8d711a621edc7108e370d1a200c5e38c9b175a2f5c7428e731cb234ac69b8e1d1a822432323cad70c8e2b4a5cccbe51935191e41880910c8e2ee424646478846))) (q (q (ReplayFast.packedGroup 6 0x167c497440f8a7e24da1ebc20b0e650f4e55b8710879b1e8c37843cb997a2b3a1e3c115157e2b2217eca7705f90f16567866f0dde09ec3a94373833e0c8e337817486432f0439d430b827a0614051c0a303550bf656c8a2b17f90b5e56d8141174d07060e082f285630bcc1588043055d0b063a986ef130a137a15acadb1dbe15d45584165858e32ba0b1c16502c50a760a186fd06c90a6e33185cf02620f320f6cad1041607b214bcaf91a350a4e56d84c9185d06be025820b035d065e0cb8ad6851f2b5c13e8974851b124c30d4287898a2b9a142cadb09922bd212fc4c506e5096653b897c83db2b44265814103d908ee2658978843735045c08ce483fb1a8468d8aad09b5074e56d84c90e0903ce07b80f2836b2b6c09c83f714e506be1ba8cb8832f0db44ca416382c60bba0c9c04b06da225415741819a6e35044298ace822b2ee45548adc82170244105807906d600aa081cd6d0ca902265e58ad8800f02245dc800681b71d8c5bd858081132b4c5548adc800f20c4003406595a22a3414d400795922b2c0328c03084628945698d1704b202242348adb12b22b640858007116e25ac2108aa3154e25b41638447172e25a42368b0502062b5c4538acf01b62b4454687c50b7223545f7865d0aa2070c3bf82f9134226d41e340db86da02445ed8c8908190226211806515a6042c12c811501b62b647658c03144a345c4ac8efd15ae2b240488103030202241a98504811331347008ac915b6119c76f88b51e421b946018e1515a22b3c3758d4d19d62da40498d371a8a356c6b8800b0fae2b2c54c86a11a3635045d8865509f21b1c3f387b71c4238dc34d8ad701222f6c5bb80891a9605241ff83d683030a34149857c81b72b24601825915a60194081810b022a2b2c2238449159e108c51280db08ce22d468b88a7097a022656b88fd11f2022429b804d01220dac5ed840c81b72b445678aa3154e2b5c56d875f151a2b2404885390f761e5c48088f9092a036c4b988931122223c3588bea82e31edc46e411588461b544f38c0315a601940858acb05ae09642338103159e2b2456c8ad706d613242238a251a2e229c568849501220d1442381b503fe03ec104821f0ef20454554849f076217d412982fd166a03d44a5804d0a6d04565688a8d102a26e45bc8b890ecd042e0858b471591042e418806518062b4c4f38423022a298c5128d17114e0604264849f023a3c840818efd1596096454c8ceb15ae042c4ac83bf02e20a3414982c082e3112c227844d050e12dc1b5817104722b2456b836b1c023b2c74686c7159e119c70a8ad1092a314c1aa8345096a0af40a4866107fe064a0b8c61b05f62b246298333096a0a1408689c68217300c569842300ca289408a8d17056a279c53188a70302132424f811d02062b2c12c81971596019456c84491c02300c56989e7084604545318a251a2e229c0c084c9093e042c2ba8ecd1d1a2b5c363811d159e09642338f211c2a040c77e8a9915a233ac11c81930ef22b24048881b17b605c44234197917622f426e8ac915ae0dac56c810b114e132424f84b3159e119c15a8ad10122206c1bf8bdb108e2fb40ff8209043e1de40cb840f04be1d3c03188c50645065e1ee89b91366302c180417197da05c20c9cad1159e1bac6a68b69012634dc6a28d5b1ae2002c3eb86a31af231343508d1b1a8233bc76f89b913661d9a0c0c423022a300c0328a2515a6345c4f38acb04b22b6c4ac8ad908922b246018d1715b6256469b8acf15ae1b1c56d8c0314c63c8477e8505051e0d2c72781fc81fb3884052406580ca2b22052ce650ac901962118c0315a6096403280a508d22b6c6928d14814b300c56989e708460f4c565806515ae20c45318f2104b23a3477e8a991a9a2b446758ae5012214143ca83550696380447682bd1c9e1ffc50e8d15111a345c2b58d230cee2b3c69b8c63189a1a8468d8d411762046c05287c50112399407e40a58d8e38546758b69012635146ad8d710caa1edc7108e370d1a002c3eb86a30fce16845658a9918ee13fc3548c7b1c1238746958e591ce6205c0c080a519fd06063638e1519d619f439387a91d0e33742fc40a58336029208dc23b0436186a085c38d191103f63638e1515962a6467586a11a362b446a68b690126351c6ad8a5900161f545678d371a822ec432a84f90fce38043db8e211c6e1a6c1848d7919ca382470e8d2b0d1e39c440b87d917ae141c0d4859b005a1c9c3b28d4b033606243d6408991fa23fc5bc406584b203f423486c71c2a2b444f38acf0dd635346758b6901262b2c69b8d451ab635c400587d71532300c5698ad907a62b5c048842314c631343508d1b1a822ec432a84f90fce2a3c727857510623a347908efd0f2a38043db8e2100ca0a3c3cf8d7919c9019656b89e708460f4c53180fd151e393c12c84690d8e38545688acf0dd635346758b6901262b2c69b8d451ab635c454c8ad9071a119c0488bdb067a11544238209097a2fb40ff8089043e1de46318c4d0d42346c6a08bb10caa1e5470087b71c4238dc346836b00161f5c27c87e70b422d147468f2115ca3bf463b840d035e065c67f80650cfa0edc1e54037806e0d3c06040fd95b6279c1e98ad701222f6c211883115b22b2c19e8c0315a6298c5688259159e12341b581810f8a0a3c582845708da) (ReplayFast.packedGroup 6 0x1f242ef4b4995ba13bc427850c91332b4c3e2830883a72b6c23481d281bf1a9c44c40dd81ba037c5a449f39ab635c24f6c9ed13e62ba25a3ce150d8e352244ccb4711311cae6888d130e4a1cac57443d38d760f4a0feca4503f91b7613e86dc96f70e4c06d45958b2a2b725bccad912b20e4c17c87fb188d2dde098846296e3143456e4b6d95522b725b5c22711111dbe17c89550b621dba5b0cad10f8a16e4520481b95ba132c3c546dd906a34522c6c58d16ea1cf21dbcc670dba07520fecbd5159900163698d370d5231340fe8181159e31ec1db880703aa00140e0440397b22b3a1fecacf0f4e113a1fdc3fb07fa100c40d42239836088a5aecd131a22358c6b288070f2613da5a7cd371a82291c0c08d6d1aae2b946a78341038a31da5a5cb7d15b1276e4ed8bf0946728cc56d4b47938234aa5a2cb2918d9226e70e8d2b113638aa596cce51ada2ca64038b1e964f2dfc3734b2589ae2d2a3b5c4ef15ad116e56d845b07361ad223dc7c904261f0c23d8ad08b2b13242ca42418ed6090435b4b2195522b4a32cc53f0cb12c7e37581d515a2000c63382f2961f167c3ac478392d61e0a2f0c8d50efe178461840db81b62b6a585ca3d0ac62852582cacf1a6e2c8257acadb147a359a2f7cad109b213242f786b69563246c28f4a439236264a51aca351486266a556c03f01992a56141802e94bb12cc52e849e951f2e1c431445188a21184573420d85de08343a24a29912628a209bcacd02b2082c0228136950f13bc45a4a8584a630d2035cadb071601aa539cad90cea287c164444795ba12ac1c6844694632c2c51848bd9cb239cc40b8bc7103e22f45b8489b9a56226444d8e2891cf172c740483b9076239a481cadd12061272538c14302821ada374cacb11561ba2468c7c30bbd1e7e105804b03610a1e1b48008836712fc143412f959604bc0d981768ecb056c56f4341989a0d02369cb0f09fe2b2a245c48b1a22024c5b48ceb19d22cb46894169959a2b4c369816889032b2401c848084e308bc13846bf869e1d920d0c1a30341095e12b8ad485371afc14d44b791a22b5a23cc26d096d0f2e1e58aca876f11e41db40cb88421e7a019c0cb006511e65ae8478878b0f14565430b86162b3226fc4df15ad08ce1198aca851b2e6c14649df833e277a0bac175159d29966858ad694b329dc6554311829a0c424b8c391114e0e3459285a28dfb25c456b42dd85ba1bf222bc26908ad0f5e1eb8acc806f00dc5644a49950a2b5a50bc39b1755257e4af8adc93a7274c56c49cb93962b624bbc97715b917762ee8ad49143228456e49e7964e2b523c1c8b30f0511c66018470827f0e8c0ed813e938b2ed4568435794ca2b72100c20106ad260656889810ed518ae109862a809309fc02445b5916e16d21b8c1c706e107f60fe8524936b006c00b81c09153007c00e81c0907f2b6c1aa852a9053029c05483e28cd72b647668be88a5f300c51e8adb09ae14ba293cadb09ae17da03ec0a9005201f2231c83f15950d2626c866a868320a429342cd956e11d2165c23f0ad5045e1c88462822710841788c4f17de22a2088c3490682259206bcad706f2024463040d585960b341e740d18226045c088860e80a30db40258050806703dc06a80d901ae034401949b1948a32324d0c51f14bd2656098853a8abf157c5228536862328f418841018412040410f4907920e2b6a0fcc50f03f2206a4bec29d034f2ca40d34975914e0e441c68c0115fd25c61a58c5e92df03fc31a496997ba0bba4a1c11515a5241e1238c0691bb2b444cd81c2917b3bd47728bad17ae172c742444f889e2b3a45ac4b314d22c62452c6d315a5149e67e8acd159633a438d8d28810330341f140338102149c01982f291471364543878a8607094c40a830290af0ba473c458189de2b5a122cadb0b020bca116c22d0489214e741859a908f018c274850882732b3430982f3027206b2415c04d10fd1fa607b8b8e8f6307fc10f46778496271417c4631959e29dc3d8882a888f18c456e435786ae111a1c0c67711460e023d1cd41167e357452c46b395b6291c359479f8ac633023cbc36700af094402b46e199ea2b62051c04d0ac2028a2b9c131040600e4370817288f331343e88d071a36350c2b98479159d1e566628aca873b2b6c127839d08f91df61278970888b2b2c35d84448ecb24f41a582d084bb097473c42718c06163413886ae81fb385452680fc865f0dac416832f0ec701d4580475f81ee330a2d5cd4f0b551a7e34f8eec8e6701cc6af417782ee2b2a382cc7715ca2d9a37ec77d0ef51bbe70087268aef12b440e8115095d0f3656585770d760f343d18b60879b2b2c35d857707990d56453838d071d071e1aa8ac8838334446898a1715961c6c56681c7038118ae03d862b01d115f656b83c1069615f2258c831147a12c222ac45515ad1b56182837910fd12c640a894b10fd111e22384b081db183c4b2803f0412041c07646958286094c1f1467d856a215c77942fd85fa2b6233bc99b114a0e0232cca2b08d518c6265849a8b03183c12383ec8a732b5c277828e82df0b1c0b740a381460d9214ec2130539137e1a783c112dd13762d087ec896f0d3c53844a984220022249c6130361115e1458981120d11561e0857c889f166434a444d8f4e19d4377444b91562612224cbc10847)) (q (ReplayFast.packedGroup 6 0x940178071000a272456b8831160a004c0f580cf06f2252c59240cf899615845228ac317ea2c740f44025804a31dc1c1852507f600046a5819b15922b942b640258002009400080cf0336121c1fd8c4d1a95033e000802f15a6003c2138acb0dae300c038800519d62b3467e81690ac21f240b6816b0e122b5c23b8439159e313456485250d2e0fec2f38d1116ba076410d811d08e22ee441a8123024a0dbc2618aa918a6127c0c484b4804b27240128029014f2ee4246402f805e1494626402f800235e46728b0503ba2b240388ad706da28b42788332804f252c31a4001989a14940178001159231dc1fd8ae50ad900062928ad307f6352c675802f19fa1a5c2f38acb14b626d45678b5d04361f0c6888d130e0e1c9450d88a901d62d3c0028ad701b21b4408e8835000220d436887c31a22344c383872514b6286c45489b505f6009c13f82770ac207f45dc818915b2269c5518aa70bc616cc0f78bbb15860afc31a888d0cc2150c129825b19e213340678966800307cc0098001014e09e41398bb902a607f40c48bef15b22a8c553822b0c5a252c06e81ee845715843e18d111a261c945dd82bf111a19842a185ad19e2133431a896704b6033e06784070eaa2a043ed41ef86f2252c30e894715d213241b8830f1242175c56a41898f861b440fe8561136a07bc1bc894b099230ec129824903122baa0f7c7c30da207f42b08bbb15860afc3308253068616b426684d0831307dc678411d97722b5c1b583331591043e27384ed15cd036656b80d915ae043c0488ac8821f2b5c277848c820b224444782dd0bda1dea075c00d002a07ca017c525005e35e45828ce481b30a0414181f281872b5c5168546817b20c44c9403180960db4075402f9af233942928d371a822e04567820b0282076c0ee84cb07f62b2c54c85e71a962b4c5a7800519d62b246318c5b15ae02f45648ad70f921b4456781db03ba132c56580310c4a178c31186270bca00bc0f28091159e082c0a081db03ba132c5658835105a28b4441887f0cc2094c4d38ad9067a05545c783e703d224741fa846703460624061850f03fe1f7407a40c387e60244479860f01ee0404573836301e900be017884f00022fbc53c868b15b21c440dd80c304a6093429b40c39596209460283b312f217d423484b080632b2456b87c90da2328c4bd84f103de07740ed8ad7145a20d40f28ac90122082c2658b1917b600c42598561106a2b240488acf041605040538c050b722c8c4a58a2f12de0f9c4148661020a043423381a3031203d410f832b15ce030c08e8b5a8063213c01880230456036407b80f918a61d6c56a83530476252c6028b0301562bbc0878d2f064e143c1948155097108ee2b08ac312de094c2dc8c0484572b2404880c1065603d20f7cad70122123205ec21b03de35944038793077602ec234804b145a0db40d8823b055e02f430940bb95ae30144f08ac9017615840178835136102ee567880715ae213c602894b13422c7440483e703aa2c7c05d822b106a28a24d0c94b0ac214da1ddc9e104a60eec127884e877700bc13f883513410ece1d983bb02ed2e3e4df8c12897312e425a4b5b80c614d25a7cc4d0a4a0fec5228d4a9657008c42741e9899607a41f149d781ee01bc07a4005800a121c1fd8d4b18991246566814116b501fe3db87e71c421684673400595a6001456d839b071a2b645c7800f092201fc4538a1d1736291468b473195b21fec4eb858c891f19840e14005800a0fec2928c4c800b2b4c0028b8f001e124403f8b9a800b00142928c4c800b35e467286d10e622e3c2478ceb15962e5c5678c4d1592318c5a787c915ae00bc0248b1d1656189c0024b4f99fa1a5c2f38b5d169d2e5e5cb8ace973720d469a4731959e31dc1c1852507f62e3c007807f19d62b2c3988b9b15b231dc1c1852515a60fec5c7848f174231dc5658a9915922b942b64ba18bce0e443688a3f114e20c450a8a2515922b5c5658c77070633ac34b8cfd02b20e3429288a7025e34dc2518d4102162ec46bc8ce48e632b4410d8d6316ba078c2f3869719fa2b5c39a836b0e61086e6a78d371af2086a5cdcad3171e124403f8b9b085a003c69a4b9b90621b446214b8f95a62e3c1d389c8971f27241d0839715b6334456c49c983e61494626478595ae20b419941f3971e07ca09bcacd008a04dc10580791391060e0c18784972f2ec469b8d40971f213c58246fd9a0e346a0f0cad11a9e078437e4b89869e11525c3cd791a612e060f581e31a9e1bf66b18b808b1b163456c450d83ba2ec40f943fb830235e467243ab89de143208ac11506fd02a651686fc80fb0fec580400595ae1b4427888a706d6133c7468a45106a02a42168aa9142a3bf47908a25154e2a8c6bc830904062e1c0ed81dd109e17c439a8a2d159e34dc03e80211c0238543d387a1189a1f4c0b986c70c9e285c50c8ceb1592318c3e8852515b23b3456d8edd18a62b940498d4707562c7456a8e4f0faa1e8c7768aed0d8215a469887e70f6e16847108e370d1a200c5e382cf175a2f5c7428e711ce6399472c8b23094634ac63b8ce11a9e387467e8004970f2914368842d15522b5c27884cf175d00160028e0896ff300c22e8acd0d761c225becbfb15b1216e42d8ad694970d4c5e448518ac2253c5258536840f081c42845df95a6) (ReplayFast.packedGroup 6 0x6f45548ad2837b13cc5088a0515a62a9c55181bd127a14120decacf04ea1ffc1178865111a18dc0de8acf085a0a0c140867305f2167c2a08b4915a106f65678a770cad06b617f882c835705dc564418595ba13bc24f4139959a2fb40ad81ac802b2b3c3a785090f5618da006c015001a004456e860d1691048e1fe861a822334ac16189c10f3903a61bd846500110356566804b08d21242064cadb049a301a04dc9590ca50186140882d078201843224059838e2c34564401d95a6016441a827d0a3e032400e8059106a09f413a851f050a148c5c6809b044227f449b40c99112094c40a8d3d09922aa456e409b85f21fe43b0851312560dac323401d95a6016400e883504fa147c15f8acd0a460134064818502b6026c5658ad50a3e0b7414285230aae289c2ae82f9137a2e340d581bd06962b2204dc09b06d61cca064c27d106a09d400e838b00b22b540748ad10192107415f8acd02b62b2c30b8139171a26f428f82e105ba0a14291804d1686048c32e809b05fe0e2c41a836b19b6084c10482110d6e240406a81d9022231820ecc29b05e221a41ea83ce82470bfc03a8af106d61e44189812307b60f6469e41bd95aa0bfc2bd83150ec21fbc17885a7159d06ae0308ac8830b20d413e82bf159a117428f8523009a1242091c3150a3e06ac5658003044208940c285cf0245061617881850a761fd4515886083570be418787610a761fbc4c14185959604c465a86f082730bfc28f82dd1112094c4088815138634f417883d90b9e265433140c980b22b5441a827d057e2b3422e851f0a46013409c82f90006061441a827d0a3e148c02c8ad505fe00741c582bf159a117416e804d147a22241298811102a270c17888ab1a7a173c331807506d6134c1ef83d902620c1c0d5853b086e03220c2cacb09c228f44b9888904a601d41b58bf8827320d413e81df147a2272074c83504fa147c2918553147a227202cca3d00b1035625984ab06ad016641a827d04ea0afc28f8523009a20b40c28213159a11741408163061600741c582e1113a22241108253102a270c1eb821106d61adc03d8059096603544c4898f10c1035650289370ade218456a81c7047e0c0416f82e709820f64186843301a9016641a827d0a3e22244e188151022094c1708326803b20d413e82750a3e0b8415f8acd08ba0b741428523009a0a0456c81bd01d220d413e82750a3e0b7414281bd17e22b641708523168600742a9821905f2227409c87fb10161d844658ad5062a016200ec83504fa147c4b9801c81d320b40b1813d030a06ac109832901d201340c28213159a117409e81ab06322b644de89fd0c7e105c39e8ad505f21fd4110822505e22b4c1eb8ad10d6e01ec2db836b0f22210c56584e90dcd03a644e888904420894129881513862b4c1eb80e906d62b540ec8843159628ac195cb270dd90ca628f85230aa6086444e89fd13150b864dd89bf111104e6547858281d3227c5674059896601640238acf14d2240a02cc2e305c2071c11f8862803b0bfc41a827d04ea147c16e8285037a2fc456c8523009a0afc04d836b00ea1e4419489bd171a0c3c17c82210aae03a400e87f510c6071c630401d85e21e44566845d0426082c5688ad300761adc565862902b6007458085bb00b216fc25d8483000614a409c8ad50156299c2648adc86530bfc0de883504fa147c16e88891022270c1788c4115a50c3e3fd876112560c5456a41bd95b220d413e851f0a460c3c194825310ee204440a89bf13860c9c4168d3d099206f45694329906a09f428f8a3d11110c9e41a827d06d6147c291889d0aa60afc566845d05ba013418c83d7030a0bc410986b700f608e41ab84c906010c3e5ba8ace85bb26dc4d78888857f147c2918a470ab22272142c9ab1352222200fc27509de10c200ec15b003e007400c845d027109de5418284829b2b2c0a8814d145614fc374425f86d603ba12dc217184508ee73c89271cf5038651e8adb15a2300c5228acd041607b40a080e10457069c1b241ef8a860af20f4c03f01e9032e06585631581009e2b0802683c30dac2a341d9860e1d5403d84d90d6d07165668cfd0e361bf20cdc7a31a61021e56c808702e62e4c3b6418996f62b6a05dcacf14ee02ea0b6cd01159905ae56b81c7129905a624e8b53093503361fa83f70a1e0dac0668ab3105d054e4278516824b11741cf824f07dd048e56c8663026214ec3078cd70a4104761a086a881d711b412f40dd95ba0e8424b40d990320fb205dc8e3159d029e314862d0a3900be1a5845480531f843f289c11c41009669b87a28003000463b83830a4a0094675800118ee0e0c29283fb15962a642f389ce804b2b2463b83fb15ca15b2000cc4d0a4a03ac5648001159e34dc6a0850d17721642000cc4d0a4a009456b8acf189a14941fd8d4b00022b6c5988ad3148e1f244188b1d10a22b0c52f8aed0c5a189c446830903aa0b6c3d0821b0702150c53f8c12804b2c146bc8ce4800b291c0e24001804a00045688d7919ca34dc567802f000a33ac5658c4d0a4a0fec10d8d4116ba07842f3869719fa00a45228acf1aca358c3c984cb01762b241dd8ad6805333ac4e74025890e0fec6a58c4c80032b240008ad70122009401480a6819f313434b402598c6313429283fb1a9600045658ae519d613fc63b8d7919ca))))) (q (q (q (ReplayFast.packedGroup 6 0x13460187030455124e5eb8bad03520b3c2cd8a9b173d014e029849286432b6456586c5143e19d4539832081bf31b406f43279a2e0c9c43242a7854e1192088c1111cb1188668385148c3f1be467f461d95a22a343bf4619933626022d5cd4f0b55185e1f98af91a090a6e14d812880ff134424b8d3100fd002610280088b531dd42d481c28a2f2b741cd84ef0a2d045e13e84ef022d181639a832905dd0966512843b04b20aa456c425995b21ffc12c4245836a0912254cd370f450dbe261836f0951074661e81d108c916ee6a785bb15a1124670484908bf315740b245ef844a088430c458f8b1e2a1c39d82c90ced16ae68285aa8bdb341415345e78b6a05ba1dbcadb09ae0eda2ebc60f021203b22e7caa915b9171e264838d093d0e4e53b89590cea287c3ab87750725124623b84908b7734dc4a085ba8b832b5c277848c88db353c6ab8ad1020611b40e885bf9a6e33ea2ddc46503a230f22dbcad51ca222f22d9cadd09920e6c24f451d9292251446e408994ee022453543ed8f8e1eec659403f95b6132442083ec80372b3c53b8147154214743a74019803600642878091007d16b61c8839b19e62b622d5cd5708c914a61b58cb883d314a428781e88b4f2b6c1c685f6808706dc02180548b070cac69c87a2832f2b5c1b381970e6a1d8c516458195522b742648c268af712ac58c44ff809a13fa201c7a70462100c178457385e21084604456f959e288c555851b05f2255433787530f4e2b4a2b6c36b1a4d11162228aca8ad71aec38944458f4e11121f4ce0b0d4d0b9e5548ad2857f0b9c15f43e595b60f945a883e88aab291c635455388ba25e20b3c167114a2b321abc769138a0d5c3b345459af234c221fceed13ea3bba00fc43f003d1506732802c80af132402b4485917e1494242453b8706071467544b199fa12c2248c8d3092214964e08e1c80830db40204523978e2aec1678e65121a2eb2290c7a91d0e2cdc2fc429d8ed20a743b344db81f22ab21c1c3831a36136c59780ce845708ac56644659a6e2b3c61e84650dd6353c67d451d84062dda139cb0704e618f224ec4b314d212721c9c2f9072631e228acd1b15f2095a219ccfb15f210ca286c20b00f2024407a450995a22b3c69b86eb0aa90c7651589ea862f184c18b831d17d907b6568884f03d913fe02585fa8793132412883c889d3132459e42438b3e090c183828a89c3127c56784b30cea2e92226c44d1595134e3968ab689a3110c59f44c7827a0f8468f82ee89831c3c4aa41cb945619d42a28225039512ee56887c30d6d12e61a2840c896b355c08143b7876e2b6a12bc2571a36136c59788de89630f3c68384db038a33ac46f449b95b22b2c5fb8bb30a7e186a1ebc7d307ad066e21c84430faa066a1ecc43908861f5419583d8892f10e422187d5167e0f62248ce390d19122e71c868e890b38e434d44839c6e1a3a014ca4d005111de5268e2288e31edc014446d9ade1952232cd6f19c9115e2458d4488ab122c6a3400b8916002a049c0931a89110e0498d468873024c00544378da61a92219c6d30d510fce3698d42870731343504377989a1f4212bc3830d4106965e78ada834306940d041378696095a092ca2b07e5004e0098124811f023c09b415382a62b72017c02f15ad060e0c38182815302a456b418d831a28c2189c37706250a2e1458ad485870b0c56d41e183c22b5a1d5c3ab15b9109e26785ee883b06444ef441795522b72203caa915a509362d8824c82d305a456e43fb906e1e0a188c14f06210fde22b8ad084b7067c12d43f5869e12521f9c67507261ffc53b899c87cf2b5c13a84ef0a290c96277832487b70dac55243d78faa0f5a0cdc6c31a6e066a1eccd310d850f5e0cd86c287ab291432741fd83fa2b321e7c3830fa10eee1cd8764876f05045a6432b95a2353437589f283a3201c4da8737076d073663b8ae5098d072e1958aca810707440e581cd1a7500ae048836b15a2133c03c88c7010600aa1d9cbed02ed0d062e08340873f385470e8ab486f73b344018bc7132e19aa1b2cc1115950ca61b6832886c7150c5748a3711110d5e5668213028625f219bcad7069e09d419b415f82be1e121a0c8970b550ca60258732864f28ec1c0431997462b5a18ac6210c3e21fa030cad708e6231c0304313842213142768008861f110c0bb430d838e1d6a185cad706d60ce2183c93d0a0a2b22173c7a9166d08365668a470d9d05860b0820c85c30d2c24a403f807e171a16ecbed026205da002c0051599069e49a8ac681ab2b34234814101aa082c02581a6830333fc245800b090e351c3ea8c4d1a96350c3648d3109f21f9c34d8e371c4229340c08ce4851729dc652426984d20a2c2c942db83be06443e1869107a50b0e264862e857f394456a87a911cd0aa64ae848505521d2a14dcacf14ee04b409887ff143a2df2142cb6b10fd09362cf8775122a1d62117cacf0b3e2f420decad10f8a23520b9c5810c0902fe44987f6808f09d43ff841f085e10b41408a0d140a28442798acf14ee06f4101804715922b4c2798a05141a10bc20f8275037a1ffc44782db159e29dc55387a1017e27b452c40bf8a3e167c00a85730ad624f42824047926e219449e8ac90ae600e41c78ad315521e9c5658173078604b441683c1017e011c24c41d9954e2a8c31b41bd9592) (q (ReplayFast.packedGroup 6 0x2b240488cd1008e170219bc443004a2e1a143ca7715362c54289860a846f2a8c553838081772b2456b80bb15aa0d2c28241fb933a078e60183f90a5500666b181fb03c6006205dc28701762e0c5648ad7012220c4183848d06162f8415e821910d6011c4d388b7046d0a1e56b8ac9069e1412112c5a10922200c5e38b7281772b5c56480bb15aa0d2c28240bb87ce1b1c700837708722a64112856119fe341c68d84430faa15742ab8ad71cca2e0c7468edf00762b240268a770ffe106c05d81dd03b60a1c6bc85911a6e3bf42b48e150f461f9c5c38c55117e0cdc1f386c706ee10e454c82250ac233fc6838d1b08861f54700803b017635e42b481db159207742c88e150fce34dc3d18b8718aa22fc5c1804d15ae0a1c77e8adb0282106c53b855d0aae399474681e70c46193c4d381230b3200044398e090bfe38743f68d2b091639c46158bd70a0e06a42cd8e811cda39641708e4e866f353c1108ecb075233ac00080cf1c12029467d8e1d1dda3bbc54d889b13ee17fc24581d50fda39c46368bc718561bbc5eb854110bd08865548a7710622b6c264838d0b8e0ee429585f51806094c4d3898d154e297c2cc8014817708941f387ff14ee15745648ad10f8a02ec1108ad715b6011c2374221875208841ac85051591088656887ff14ee20c450e85610aba155c5f084810a9e0df4506838f123209c43368489044102ee01d8ad7044a0f9c568837708722a642b08cff1a0e346c22187d51c020cac3518b8708e21bac6a6841b0ffe29dc2ae85571cca2b2477e833715ae2e0c11283e715a220c42ae8485038e0af44358661131a02ec4d344858a0a2b2219bc3a90002382423b8485066e393c1a58504866f3b2c3ff8a771c023a3469b83a919d600040678e09092233ec7388817178e0cdc3ef8d7918d9106e5548f2087cf2b5c564834f0a090ea60918bb2866f3b7c72c8c2b1cda124a112cad71cca2e0c7468edf18c60ddc21c8ac9009a31dc0e683db01221414418851515a23534185848d038e0d3c22186eb13e62b547278be1057a23b470087d5170e086401c886b112a21bc33086c70d4611c46c78e150b4219246658c550fda234c7388e8517ae141c55480471e423bf432789a701760b3c4c3822485cf2d8452142878c5a0e74427420384062b120bfcad715b616cc22e839b09920cf4237843b097a0ee41e18281174e05dc09e817f07820a1c5248bec844f074c2c842259d962eb2110c7750af1072e1fa8ad683132b5c1a78273096d01a6034861282e70fd456b40dd88ba007e1cd801e8077037456d8cd1009a00ec0b9855715920f6c56b41738076194c53b80dd15b601340b98ad7159218b40c48aa918e506265648ad714ee2b6c17e8189114e0e9c1d4860d078219141c7842d083604c419a80b7016a118a0c4c2e7075505ce56587a70cea0bf40b98c7312b61944092403b8ca61ffc564803b044e08841838ad7064a0f9a01dcad10ca629dc06e8adb09c62b2401d8abf1c2a037456d8ad115ae3a3473286c70ca61ffc53b8edd18c60ddc54c815b0312393c0e58ac901ba194c55f8ad115b606f43e282251aea28f441885e0844b1a0c56d41cb98ee07345728091064a14141838bdb1a36380441883531af2110c1ec832b0fce15142d08c5511a639c440b81cb072210ec6ba84a1147a0cdc11283fd1556049432c8870844b311424c84c50449138e56587a70cea05341fe8aab07650f9e4188862876721c4092433795b6298c4ad8a390ba108961e183b28397380470a8e651a9a2b443008ecb05fa2f1c675881f07e624147048e1d1a5639646158e6d17ae2eb47728ef50cba3bc47718ed10b363a042a085ff0dde342430f856683132b5c1a5885a80772b4432980dd15b6318c1bb8ac905521acc67f8d070caa393c2fc8c770e0a2b9428a86170076089c1128d130a72072c363837715a21acc67f8d070a2a110c36484391a9a1bac3eb8ac90a8a13e470a87e70b422b5c0488ae50dca2b6c3008edd02b635e448289ef11a6200c0c4839115b620543ff8a3d1062212c444814306f21d1419b8059166506267468d4d15a2318c5648ecb05fa2f1c675881f0ace382c1cf8e591ce63a145eb8bad1dca3bd432e8ef11dc63b442cd8663057d00ee6318ac901ba2b443598cff15b6194c15485f90e0a31dc32a8ad714ee0f1c01d86e51c9e1b1c70a8c6306ee2b443598cff1a0e14542218ac915ca185c36484391a9a1bac3eb854509f21f9c2d08d79120a27bc469880315323a340488adb151a1ffc53b86011dba0624790883107ce380469b8e0919f631b444d86ef1cb20afc3d48e730b363a1c5eb850709f6207c772858b09c6256457a856f19d500ee56587a70cea00ec0a6863d05e1198e57e86ee8cbb1a642bb8aa91e41062656d881514c6256c4f38a3d031117e603285f88cab2b5c1a584948ca7194c56b41cb83962b2a14ecad10b621dd414e465395922b541a5849481bb037456b46478f421eec3b887888c7f147c3b0463d8b3218bc488892e8c6b2b2c3d3814d024518be2cc88b70e910c8656587a70cea092c19040dd9552037211bcad50b3208da164cbf1059219da00fc15b003d18b6141886681bb18b450e88a1114e20c42ca8d170746037453287ff143a0c1c43588648c5b2b54564834b092918a648c816b15c217145798b4a8c47) (ReplayFast.packedGroup 6 0x39c44068bc70fb22f5c5d683af1da2166c740831f15922b5456582eb02162a5c309823b0c6607745c18aa3154e28f41ae87c503ca07ac0f3815517223284344827302b200f42e98561035109ce1b58b248443082c60282b9008a0f740ac81b083531c7c388410b8282133c08585eb03ca0552052ce15031e1b1c6bc8e0119d62da421c838308861f542b487e715922aa456e8ad715aa2b2c01684cf1e423bf456d8edf0aea0e342548d3118aa06a45dc8b83184e3a346228001014a3b3411083b905f6271c0a941a995b60e3419e84cf0216082c03c836b02aa0abc59a418f95922b2c56b8aa915ba00b41ae827305b100b60c781a915522b7456b802d09e20dac6298ac88353334456c402d831e2b4401684050f4e28f44188a231a2e25ac2318ac915522b740168ad7035220c40c78a2309e22b541838c631c9e38546bc8d4d15a21bac1bb84390fae38042b486c70fce16846688ecd1d1a3bf47328c77039a1454221832b1a6231544698e71101a2f1c3638e0115a238547908add1a6e06ac6a088cd120a2aac70484b31c3a171c69582ea88c72fbc44c41a995522b7456b81a915910f4e28f8c6905f10c8e2ea80fc805b2b5c0168ac906962aa419143af97723272191cadd15922ee428242eb9dba399472c87d91cda2f5c5d68503059e166c7768eef1d0227a420a8b9085b30d3c244412f91e62b2c54b831f19421924309812f112605ec51282d8805b33ac5658a9915522b740c78a3d15a23c8477e8d7905d6334476683230f8a2a9c5518bb917063a3469b8e651c9e2da41c183d908860cac6988e0108e2168470a8c550d8e234c738880d178e2b5456886eb1a9a35044828e091c3a34ac72c87d91cda2f5c5d68c9d1da2166c0168e810dde18cc11d8c6d19f6033c67f85610d221c441b9c71f0e450c8e7328e4f19d62da41c18d7907b2110c1958d3105d6380423885a11c2a315436388d31ce220340c78cd11d9a353456886eb15962a645548add1e423bf44e78d05120a382470e8d2b0fb213945dc8e8d17ae2eb464e8ed10b3600b43778c6d1a6e33ea175cac915ae0d3c5548add1772141214ace791cf624ac0978b170f5a3284001817483571e9c0cf82170645063e5548add031e2b5c564809117720c2a0c7caa915ba2b5c70a8d791a9a2b44375837708721f5c14a8e010ad21b1c3f3818f144620c456d84c91dbe3c8477e8e6515aa393c2d0837315b23b341c6857503562b243e285f31d1a024424f8d370966024c555832b0a1234c414b8c551a0e234c67f837b0ac2291473c8e7b05d624ac18683d30d0a23320d5c3731af2353456886eb06ee10e43eb82951c0215a45548efd1a6e024c63b8adb15b215d47668d791592318c0e6851503550dce0c7867515aa0a545688ad70f4e0dac5648091184a045415e42eb8f4e2b6c73c8e7b05d624ac1b988ce852b2aa456e8bb915922b5c1a7850483572b7476f8f2117723a3428441a9869e2ee424a418f95522b745dc8ad7031e2b241a58494831f3a345548add177233ac5b4838308860cac5648ad71a9a2b4437584390fae2b6c2648edf1c2a3c8477e8e650932393c56a8e8d17062aa456e8bb919d62da41c1844306562b2c54c8adb09923b7c56886eb1a9a38547908efd1cca35e41ec8d31031e2aa456e8bb915922b5c1a78494831f3804363847118aa16844698e71101a118c7048e1d1a5639643ec8e6d0a422f5c3778507035231b42cd8e811cf239ec54b831f1262184c3ae80fd1d960e342e383af077e0f0c1dc80071a6e06ac14a8cfb031e124a24ccad91d9a15d46228001066e27bc27c87e30aca0d3c24a449399fe033a231cceb07062b7448280011a0a2ebc0678a4519fd080e53b8add0b8e0efc1e1801b08c6080c35843a99c2a27bc1d4448998ba2b5a181c3030da91216048856c867f2fb446142bb95b6082c03c8b1b06d60cf415c82af008a143215cc07909ae07b41278c04855f2b6c26b8141123a149c28781f908ce2aba087cadb071a1ad201fcadb04a234f4048804b06ce11a40e98313108200fc516808119be206415784db05720aec104810f067d12063208b0e88370d741394135826a0bca12dcd6504b6358a20bcad7067202543c243b394560ecc56d43e795aa144c31743b3863a14cc1fc838b05ad0ea636388d2871f00ec20b437d95522b7216aca770f4e19d41fe824b07650a5e14b8382843338043ef86a7091500ee1d383c7074e00ec564821903ba076c2c84219871e0e9c1be8ac915962b443d38ad70122099c56a86c517ee00e410c8a1f0cea261443e82d4871f0e9c56481af071e2b421d3c03b0752076c1be8acb143e1b143d38675130a2b241f3848116c6101c5518aa7142228245068ad7118e106c56a858f074e15f2240c3a9159201341ed8ad688372b2c33a8a77078a1d4c18e824b0c6e197a1f3c37d07522b2c3d38675143e1b145fb8219130a2b241f38ad705920b8456a42c999a21b1450f86750f4e29dc110812305910f9e1d48ac9009a0f6c56b43a9871e2b4216accd115b613243628a1f15522b243d38091106219d453b835509c2048c0ba87530f663094031865b063a27c45518aa705aa2ba4338867b069a192c1a780c4871f0df45658ad715921e9c04886750a0a0c2c0e3834f15aa309415e437d95920df456a8ad7069614121bec0bb15ae))) (q (q (ReplayFast.packedGroup 6 0x206403d85930ef2048456581b707e213b456480d1006a010c0738ae703fe23cc0c5821e824322840278227159103f63ec80d31ce103d6732880d0fda39c42e58e4f0921038e275843281a7120c292848a81872b7456b83671e420adc1678edd08d20944264838d1142183c18083ef009e04f42c84007800e334456c400780120dd45648aa915ba034c6758b691af20084568838307b2110c1958d31159200245548add073238042388ad701223a341ba804b037a1f143758d4d15962a647908e65000e05740ab8aa715462ee46298d250186393c1e485a11a6e35044828e09092211dc73880e318da33ec0678cff01ea06544eb82b681c739944068efd0fbe39643ec8e6d17ae141c28182eb0b363b347408601152e278c07540d395aa2ee4629400799d62da46bc802115a20e0c1ec8443065634c4564800915522b741cc8e0108e22b2c56b833d01223a341ba87c50dd6353454c8f211cca001c108820901c62a9c5518bb91706314c6928bdb1c9e17542d080d3079234dc6a089051c12124423b8e7101ea33fc0678cfb18da2efc07540d395ba2b5c0488bdb15960cf41ba804b1b26034a07ace65101a3b7477e8a3f0d22310c7668bc7059e15845d6871117ae011474240eb9cca3b747008efd0d4e2aec6688ecc81a7030c644812d0a5a2fb41874007959600845688ac915522b7456b833d012200241ba804b0f8a275c0558bb9129a2f6c07e80071596034c07d80af016205ec0dc831701d5001e07a807b00ea109c6c980c3188a127c644812d00ce2fb40bb8007036103f656e80ab06ea024402589d715960cf456880fd00962b2c06980fb015e02c45de817b097e0c5c59c40fd81ea01ec03a81c31b261de46448bbd17da1ec2003c3bd000d03ae0d98b38815713b4075409d95b611a41ba85d7021d00860048aa915ba2ee40108ad506ea314c5644021801200841cc8ac880432b5c5c18aa915ba2ee45518aa719d62da463b82571af20f64221832b1a6200241ba804b15a22b2c54c8e651c020c1c2388ac918c6273c6298abd1a4a00846828e4f120a16842488e71015639944068e011c122b5c56e8abd04f20dd46298e4f0a0a0d4c0488bdb00961fa4565802100922b947468c771a9a2b4454c8ceb1e423bf46688a3d12ae0a6414f8ecd06260aac5e3855b00fe3b7417582cf0fbe2eb42b38bd719fe3a143e186910c92011404e40ab95b229dc3ff8a1d0dba23b44ac89cb16f2300c3708327048626941ab409d8ab21c4203fc4c9071a131c07683ee808b18cc11d8372807b2b7427384a70b8d00b614982b080432b6c2648049007d00265548add005a133c01e88310042288c0048bb9147a345c4538cd11a6e1f4c2c38ad5184e12cc4b5896d1d9a3a343638e010f4e35e470a8f211dfa2b241bb80930faa15a43f3804504622fbc23185e90bbe166467f8aa11a0e076414b893b14be134408589b7133e34c410d8edd1dde03f2022cadd15ae133c1ed8c0506d6011453d833280132aa456e8bb915922b5c0ac8aa915ba00b4010803d013a2b5c7468aa3154e2b6c76f8a231062380436287a71af2133c70a8f211dfa02ac56c8ecd0b4e2bc44ba85750b8e12f47278d37094e01fc0048a070241002636383770872024c3ea85690fce168456c8adb0282247451188311dfa399457f865b180629142978cff1a0e0a5c3d18d3118aa234c1bd89e504ba215c004415985c22b52090c4cf0c4a189c4578c0480ff38543638d791c020ddc21c80930faa15a43f38e650bbe226467f8d4f1a0e0a5c2688d4100fe34c46ab8e791cf603f44958b2c81572b741188a2310621ffc28d82c8813b2b240168adb155200ba01ecaa915ba2ee40e58ac88043008456c8cd115ae2aa456e8bb915920274554802d15ba2ee456d8ac9005e33ac5b484390706110c3ea8ad71d1a00847658ad91af238547908efd007a072c564403d9c021b1c2b487e701562b7456b8bb9154e00f456540ab89a234c43ff883114ee2b6c0a08edf16060b8423f8307000223b45798b1501f902761708ad4807b2b643ff8a1d106229dc267807906d62c0c04882e1060e02ac57982bd11da348c3578271068e199c339896108c6048400a402f95ba2b5c1ed820b00f20dac2828045166a1df4056815300ba2102010caa915ba00f4255818f0d8e3804565802d06ba33ac5b484391af2133c70a8f211dfa2b241c184430faa15a43f3809d19a23b345dc8b83184e2b5c7468c4515e208041cb89750002077476e8d37005e213c1e085cd144a1e8c01083390f2a34c41b4835f064502765648aa915ba00b456d838d15ae2b2c15d8aa915ba00f401684cf15b6111c56b85a715922b2c0f581e703ca05541b58b03012207a2044cbb9147a20c42678b1d06d622140ec875101120274670410b9ac6359412d8793162102965a286ee807b2b5c7278ad5031e1b1c7008ceb16d210e45658d7915522b7401684cf1c2a3c8477e8e650706110c3ea85690fce16840528cd11d9a2ee47468c45000234dc70487a31c3a34c469583a91cb239c4736880d0fb22f1c5eb82eb175a05041d78ed10b363a0454b831f0c2608847328e4f031e1b1c70a8e0115522b7401684cf15ae2ee462280011c1238746958e591cda3a340528cd11d9a3bf47908d7919d62da421c838308861f542b487e70b4234dc3d18d310752) (ReplayFast.packedGroup 6 0xe3c51e86e1135614da06dc53715aa26ac2be858d047e1e02061c15b17520b5c129810d15860cfa055c00708de2b5c054cadd118e31ca053c01d0142006c0178ac8803b0284564801d15aa008656b80910615007656e8007003a2b645648ad70122011c2e0401d80362b740038acb02b60284054883115a20e6c264845d15922bc421d846f15aa02ac56b85b3004205fc1d383c3077206f451e81770376342428f801d057a221402c8253018500867008add0142006c0038acb02b602a42ca80011c1233ac5b48ad10dd60e0c19b8477168e039c6bc84391a9a1f5c2b48e150d8e1f9c5788e4f0b4203d456a8e8d17ae141c7328e591cda0e6c264843b0aea20c47908ac91d9a2eb441080db15ba028400d8007015202ac568839b097a16cc56b87c5159206f4565815b147a11bc1408283067a20c41cd84c908ba216c1b78021068a2fb409c81790ac20fbc1298aef014e16141e940db9dbe17dc7728ef50aee1a6415a8ed10b363a0454b812f0c262bec14a40c3827a0fba055c01b0142001c56e839b15922b5c25e8042815302840038abf159102860038add09de2b5a03bc89511260aac204401b80362b54564800715ae0d2c42d401b95ae2b74003801b064a2b2200dc0071592028400d8ad700ee2b5c56e88c7085a0eaa03bc36b0665006e4188ac90142001c55f8adb00ee006c0558939015102ae00d8adb037a01dc64f40a9837a2b4456c87ff14ee256450e86830dc228f44e98893145227542c48937129e110411486468143001c56e84ef15ad01de56b800715ba01dc568807f15960d745648c7303ba0dac3c2407f89de2b5a03bcad7000e2b2c21d8add0722056c56484ef067a322403b800d18e6079c46381e503ba10c4230878506be11445f681ff0f2a087c05080af066901de0038add072213bc644801b06d62b240488adb037a001c565815b087613bc08b8831147a0cf41998bdb084a0c4c5f68177026204b441682ff00ee053c0a885e50aba1b6c1b0821508c501de3e28adb0bd215cc4088a5f01b6029c134851e8037006c56b402b85d225a200dc00715ba2b241b584ef00562b6c03b800715ba2b241b584ef0036314c56a402b95a2082c015833280372b640038ac9064a256450e873109de20c41b58acb060e1ffc53b88ed1a46235c4aa859f0036107c1994077800e2b2456e84ef07223224021cacb067a10ec1b5809109de056c42d833317b610941898bed02ee04b4658832e807f22344028884804304f41ef83e11a7a0bba004c2ef0c1a04ac094400780122aa456e8ac915ae0d9c01f8aa915ba0024003802115922b5c1b38a3f008628fc56e8ad706ce1b143d386910d021f0c0488bb906fe0c642a3833918ea1b7456a8a230b462b6445382890356233412083491555010e5688bb906660a2436e8ad8807f2b6c01f825115a201dc5dc8226804300245548add00422b6c1288ac9007e2b4456b836700ee2ee4113403f800e1e9c0048aa915ba2b5c1b380910632010c56c8675007e22642f985e30bca0ce430d8cad15a900fe56b8adb0992094423481d3007e0f24054827f15aa12240c9893d0579010e56e8ad715b609442648367060217cc113804f188900860108ac915522b740048bb90512334456c4021800e1e9c0048aa915ba2b4456b83671592024418c8a2300422b540218ecd0cea256453b87ff133a27645dc81151a4a23b41c9859f0249010e0038ac915522b7456b800915a21e9c04883190d8a0d9c51180211c9e35e467f800b1a9a1bac3eb8e010ad20ddc68384050186001c5648aa915ba2b5c0048ad10f4e024418c83671446008456a82fd1c9e35e467f8e8d06ee341c2028efd1532346c221832b1a622a8c5dc8115066634944a68279068a318c021846312d61fcc42e83270dc61d4a021ccff0016353456886eb0fae38042b484710b422b7419e804915320d9c732875f0e0a3414482849101ea39c45e38043042201fc05540c399d22ee408a8d250466318c14b80cf08860cac69884710b42030c231817d12d62c2a061cad700122b44003809115522b744a6834506a60d9c199827f04f20c643628a2300422b5417e8e4f1c023a343758d4d1dfa399463b875f15ca0fcc4828e09092203d423b8e71178e030c108807f00960d4c56e83670156344468989750392322425c40c395ca00240038ad701220d9c3af8c7715522b7418c802115aa0bf474686eb1e423bf40188b1309b601ec07f855b0c923a1469b8bbf17ae10cc5d68c6d018603ac3ba86f309922b8203fc46904a201fa055ce011c123c8417587df0b7e31b2021c04b15ba0cf41b380ab19b62c4c6c985cd01f632245de402197720ce2003caa915ba001c2678acb00122b5c0218adb0e72074c12883a100422b22073ce6501f9010e5548add177200240038ac90512334456c402d877e0eb424f402186ce0124624400780122aa456e800703a62b5c1b3804315522b740038adb09922b5c004879706ce094423481d31592008418c84df04da2324116802c80432aa4004800715b600845648ad914ee2b7456b825109920d9c18081d3143a1ffc0738aa917722b72073c2271612349404a804f06961e2c453862880872b54564834b17722c22010caa915ba001c56d84c9001209442348ad100421f141c6810f169a06d43df814315ae0d9c570803d0602)) (q (ReplayFast.packedGroup 6 0x244185405995a22b6c1be8ad509922b5c583834b15961e9c048875b06f220c45538aa31552287c33a86c5130a127c2ec84b30642195c1c78a070982220a004cad7001213bc1be403b9452264a019c94b0a6d00ae4a5888680130df40038ad700660244105802b00122a541cd838f0c1a01cc02e8adb00b20a3c40a8a3d0a6d002656b800906d60cca004c02b00662b5c0a3820b0122001c13e800900762054092882d00e6017402c8a3d0a6d01661bc894b01ae02b4077400995ae09f41408033118e20d406e814700561ffc54a815b14ee02440038adb08ba05042658a1d0b4a2fcc29580b304a604e44f3838f00b220d40a38ad701ba00ac56d8a1d05022a5422e80330282132c05980090f4e19d40a8853f184a24da02cc059041601dc0f8888701ee0de44a58be280b30184460867905a2147c09f8059110d03760158ad7000e0d3c13a80dd08f22b6c1c78831147a205419d887e80570df45658a2b028e1ffc33a8a770056229c1c886028057051c0038157055200aa0abcacb028e00cc362815680572b2c33a87a7029a28ac0154157959628ac3d38675130a2b6c22e8bf304a629dc41f87ff000e092c1e282c1029e27e431f4151918e19d453b8adb0996146431883b2829f261412583c505f1051e56b82e115a9037606e837c82730b8456b4047922a167c0b5828a80672b5c01980070272152c04885c115ae011c09ccad709e6008456a40c595a22a3430e8ab0806700cc56b84f3051d00ce019837c817719cc1fb84d4806704e456b809115b613cc0038033143a20c45048a0d018a29dc3ff8047017e264423789190176144c517851f0b3e254414540c595ae13cc0108ad481731b9472787ff1c023b7c7048b47044a0c1c2e2828680672b6c22e8ad709e62b440038acb0f4e19d45158a11142628245538aa3141a1bd41c78985145e2244447888d0cc200cc53b8449063900ce01c8acb0cea1e9c0488ad50696314c239842f0cae051c2598a6f00c60b8c16f83cd018a02e4019413d83ee108a09ccad7012213cc57e41318c322b42097ce09168e3962074c4c3042203a2094cd79120901b64148b2a80a72a0448d400995a2082c265814102b611740f6884f00da01cc0298009170904960ed829a81fb28bc448888f15a229d41f680fc82473b7c7008ad90aea2b443758d4d1e423b3468289051c122d1c72c8e731d0a2f5c5d68ee51dea15dc34c82b51da2166c15f86ef18da34dc67d412195a2353437584b4821b2b7456c838d1c0203d400088a081ab2b6c234836d120e03240a0832901aa060c2e6879e81fb28bc4488893102a14dc568861d0a3a16c41e940fb9d9a2b647908add1cb639cc7428bd7175a0ebc768859b057e2bc472740f58d8e385462a88bf1dbe2b642ba8ecd1e4238245a380d30b6e1b941128af11c9d03ae2bd8adc81cf1b641638d8281b72b5c14081e081b3040c375846c819b2334061c4b3155502ae51180a39556233203fc3f9133901a60a0845d09ae02cc16b8acb073a0244237828300c30e2c565815b0282213c55c816100d205e2017c20b019900ae227844b05a9007600587d51a6e115a00dcb6909a20e0a009ce011c2a1b1c0b840079552001a007c2f304920362003c01b003a00bc56a807f15e22b6433a800715ba16cc259802b12ee13245648ad700c20f0456c8141001e0e74009895913b501fe56e800709de2b5a017c02f0036001c56e801d046201fc2d980c3000e2b7400e802f00360f1c03f802b12be25dc2d9814109922b2456b87850152028c0078013076a1e02051c35f06d205041cd84c908ba058c4188a0d14122b7c1d888e10a56154c05182f50155030e252812315b102ae1748302805f00ac00e8ac9005e2b7400384ef15ad00ae055802b1592001c56b809115f902ae01580ab15aa008456440ab800e007401585b3003612cc3d38ad10df606ac183883114462332015c00715ba13bc56b401d80560074564800715ae024457e409798c61c12015cadd000e13bc56b401f95ca31dc3828432803b2b6c00d8add1592001c00e801f01562b6417e867514562b5456b800d0696105c0308097012a0cc430688b516fa211c11f802b05c902ae00e801f15ae2b2400380a906d60cca00fcadd000e13bc56b401d95b6006c00e801f15922b74003876b157d007e56887c50f4e28f420288991062118c4088315091e297a00ecac9003a007c0108ad4803f00746bc8e0115a21bac6a6801f19d22da421c87d70ad231dc12b8443065634c42388edd15b6006c3d38ac9000e39941e382fd060e38543638c55117e2b5c7468021014e393c41888d31ce2203469b81ab1a8224147048b4701ce39645eb8e6d0a0e207c0558ecd175a3b943628a231dea08cc32e85ff0f3102ae51585c50cb20b52053c36b01221d7c5688eed1dde156c15b8413082a136c3ba848504260e5200ecadd003a001a00fc01f1592029c0108ad4814f007c0038ad115b6006c56e82fd060e0e4421d8831144602860d587a7119a06440fb859f0eea05d460786e30595007e56e800709de2b5a00ec4ef15ad006e56e80071596006c00e845d003e2b5a00ecad715ba006c0038acb0142007405380ab15b228740a0839b09921174564800d16e2061445a895f118e0eec418843d086a2afc3c2837906d20d7c0618959071e28f406d8ad912b2) (ReplayFast.packedGroup 6 0x21d2016c0b300922b6c0168604807320c4039802b15ae01440e380390ffe287456d802908d22194128819280a300a462f803995ae00a41be8bb900720254113403995ae001c015803900e600a456d806d106a2b443ff8a1d038e0d2c1968865008e08dc4768ad10b721f143ff8a1d14ee0df44c0876900a202ec43a82f90a2625844b18ae30c761d1c231406d80522b5c583894c80a30e340df83b9152100e656b809100522d0441a807315a22aa401587ff143a2b6c1be8b0715462a9c28281c706a621941c0806d114e01dc02880f704262c0403d84cd00721e2a03bcad706a620d40158a1d00e61ffc0e38865000e00a4048837d00da229c56d846906de012c5a0827915a2016401c88a306ae225403d862b055601f45808981015a050c3a183e5145a173412381348073001c039802900562b5c048800906fa099c023883511da2c5450e87ff10ca318c1bb843915a21bac6a687d71c02016454c81cd1a36110c19586a30a8a11c402482791af22b6c234836f16822aa479086e51dfa07cc69b8e09007224844468b5701be33fc00f406d801200a441a8a1d10da345a01cc2671c9e3a3476f822503a6065c3af809d1d9500b604880c880570e64014c073000e2b5c583802b106200a46418a7700da1412014c02d00562b5c0148b07071e2aa45c1803880db23f4549405d8ffe287453b8adb195a01fc41f40398d8e3854700837d00b22b5c6bc8cff003a15a43f383771532341c68d8443167e34c462a88bf1a9e3a3401c8ad10416024456d81411806017456d8ad10996300c070806d0455017611580e50a8d00e669b805915320ddc6838d1b1a82355c7008e1518aa00244188007129601cc2da8ad71af23c843728efd0a6e269c5148809046207546758c3d019e382467d8b4718da034c37788031cb60b847398e4f0a4100b656b834f15b600a4568837d012201da015c37d15ae00a45688adb0282132c5838aa9170602440158a45142e0dac5528ce110b2068c519402b8056318c1bb8029000e00241be805915ae2b446bc8a99039a346c24b8443167e34c47008471106228740488adb09963a345548f21160e01cc77e8cff0e0a16ac282834b01723b2c1b5802f19c212340a2838d138d00ae1be8ad700522b4456d8091069e01da014cad7160e0e3c5c18073000e20ec53b805d005216d43e285b9129600ac36680cb17de00e44bd896f0f72031c0608063038e1ffc50787008057001c004805915ae03746bc8377153233fc6838d1b088601cc583838f005203bc0158ceb019e34143648d311c2a10e43ea8e010ad21b1c3f388310ffe287477e8105038e0d2c691802c820b2b5c583850481df2b5c58383f481bb0ddc21c8059153233fc6838d1b08861f54003802900e62b5c583838f1c2a0cac06e8ad700ba2c1c18540dd81ba2b5c1a78b070a09037670086c70d461f9c0158ceb019e34140908009106201cc3ff8a1d1d1a2aa47908aa715462b5c583800715b6016477e80d701723b2c282830711da0af46918105040500ae41887ff143a16d441d8a770f4e19d4089851b005503562d08802805704f4015402980122e0c56b8c6306ee01cc02c8a991dfa31dc0e68ae51a3603540148cff01ba35e407781c7069e20c45f0803907aa38541bb843908861f5470085690d8e1f9c3ff81c71a6e1e8c6a08d31005a13ac67583fd051903be56b8b070a0903760148cff0f86035456b8b07071e00245c1807314ee001c5ab883113620f5454483e71236279c30d88f511f6157a014c0d518c60ddc21c80591532073468d84430faa002456b80731dfa1c1468286c9005235e469884f901ba071c1a7883117c2380401c84710059037656b8b070a0900b60038aa71546071c15e810517c22134476837d15b6132c7468aa91e422c1c54c8d37054e02e4765838d040600b4050402998c60ddc02c8a99039a346c22187051a0a1b2406a84390faa00247468aa91e422a9c5518ad7160e001c0398adb1dfa048427c80d7005214140e3834f10622f8447682bd0072213426080b91d96080c3d381ab045e273206bca991a0a35e4482403783fe00da06acad7160e017418540c987460352059cadb0742032203bc8db0be21442039c37d17722b5c56a834b00ba0dac3ad406199d60e0a02ec09115ad01660048cd106fa2ee456d807302820df402c83a515ae001c1be8acb143e1e9c33a86c5130a0164030805d00e629dc56d84690cea0244023883f13f20c72039c06115a2017402c8adb08d2001c56587a7143e19d4362898514ee2b6c1be8355029a1ffc31e861b093626741fc86b480c32b541be85f300bb2b5c02c809104cd01660048cd11596016433a837d15b6017453b835480bb2b5c1be8ad515b6016458388c9061501660048cd10012016402e806112c629dc56d8acb0cea1b141be83210c9e078c18e40618012016402e8061159619d431a406194ee2b6c56586c5143e19d43d3837d07fa053c19085630ffa07ec50a405d80b22aa456b8ad5000e2b2c50f86c5089a1e9c33a8985160e0e3c07588b50642092c32b8a07141609ec46c8a2e8057252c4b1866705f21ff4404899d05a600ac5ca888080b32b44003800906fa2b6c02c805d107629dc5658a1f0f4e19d43628985029a1ffc31e82f10c36269c4ce849b1882300c1fc81430a9a0faa02ecad7160e)))) (q (q (q (ReplayFast.packedGroup 6 0x61c0bd40199dfa00bc51e86c514462a8c57f8e150d8e00b40248d7900122b641ae802f0312380463b83cf0872073428a84430faa15a43f38029000e2aa43628a2312ea03ac72785a1106228f405f8f210dca3a347668d370f4635046988013009600247668e8d1c2a1b1c01680491af22b641ae802f0312380463b83cf0872073428a84430faa15a43f38029000e2aa43628a2312ea03ac72785a10dca34dc3d18d310026200c5e38d41154e20c451e80bf1372268c02181f5042e096c0d5866f1a9e355c61e8e09168e006400f8cff156e1ae43c681d90f0e25cc1a886de80333a3456b80fb0dde31b400c88da80973b7402581f504b606ac2e48d4f19b2355c7398c3d025d012e016800915b201241ae8189008501265658a230d8a00a41e5804315ae13c41fa40439062001c5118029005e28f405f800915b22b5c27887a7155200b428283db18e61ac402681dd0111010656b80a9091900be016820b15ae02440048ad915b60e34265802f008203cc01c402f805a2b5c021800915b20cf456d84cb071a050448e802f09da2b6c048836b00f2149c3f5856d03f20552017cc63008600b40048007155238543638ad71af231dc1e78439039a145422187d515b2012470085690fce2a6456d814109960e340488ae51a6e1e8c6a08d31005e0a9c5b38cff06d60f6c2468ce1034620a442c404987ea2b5a021cc7719d2095c0048ad9005a2b6c2658aa9071a2b5c5838d371a820f3c22187a308721f5456586c71c2a2b940038c63139e10dc06c84f90fce010c56b8b0707e9010e700802f1af20742017cad915b63a3456b809101ea3bf401782d680732b6c23482448063147c49d402d9a9a31dc1e7843915a21bac3eb805d1c020124675825708860cac351800915b2010c56b8acb022e3bf419e836d000e00e4546802d1c9e2aa47908aa715462c1c0488ae500521b947468ecd10622f6c6bc8d3108e234dc6a081291c121d7c0538c6301c6012c6368cff0fbe04ec0d08693044a01ec484831307023b740188a8501da0e34264819d07dd01260168e4f1a9a31dc1e7843915a21bac3eb805d1c0200a456b8b070072318c0e6851508860cac351854508e2010c1e38efd1446001c1fd8aa91e42024457286e51d1a00247668ad9106205ac0538d7900b233fc5b38617120a382469b81ab003e31b43ef822500923b72036c381081d012e7668e8d0b4238042488803178e382456b8091129a0d4c025836d1e422b9463b8ad9003e31b43ef82251dba0e3425e80fb01d212e45e183d080b31e9c568881302761a4446887c3179a16c410e82c50d79010e01c805d005a393c5548ad7160e00a4746800915b2016405380431c2a1b1c6a68c77079e10e456886eb0fae3804675825708860cac35187e70b422b940048d371a82048409480131c122d1c70e8e591ce63b3400386e510062f1c7008e1518ee0f3c12b8443065634dc6a0812118aa1b1c5548f2115a21bac77e85231dba03ec377806d1a6e35340718c6280db35e4636404395ae0e44644804280b3016401c8a3d0d8e20c470a805d1c0200b47278aa91e422e0c56b8b071a9a31dc1e7843915a21bac3eb8ae5000e00a43728e8d00123b3456c8a2312ea02fc63181cd0a2a110c19586a30a8a1f9c00985a110062f1c18380a700da33fc5b380d71c122d1c72c8e731d0a2f5c5d680731dba0b3c77e843b014101ce0d5804880db2b4409d8b570b62273202ccd7918ee33a412b8ae500522b4456b8b0700722b2c63183f3005a393c70a86c71a9a0f3c21c86eb0fae0174700844306561a8c3f385a11062001c51e8a23017e1e9c5468aa917060244372800915b234c40098c55100624147048b471c3a39647398307091a029c02c8425085e0f2c4e6806d1555016656c8acb144628f436388311e422b447468ecd1dfa28542918edd00b2030c2e3406d853a013407e405d95ae2c1c1a7850480b32b2c5118a3d10622b444d180510ee615fc29f8ad1136617a44dc825480a3147c5c585ef145d011e21d882d0ec900e60048ad915b60e3456b8b07155212f40488bdb1af2011c19e803906da012c0748469081a0fc408740399af2353463b83cf08722b4437587d7007238042b4800915b2011c54c8adb155215d476f802d1c9e001c01486e51d1a3b3470a86c70fce168402c803915ae2c1c4188009155200a4511805080b333ac0308443065634c40098803178e207c09189ce80a32b4456d8ad90356012618380cd0b8d00e656b8b070071011e0048ad915b60e3456b8b07155212f4048804706da012c4a680e908d20d4c25c83f1021d011e63b83cf19d2095c1ec8443065634c4004800700522b5c5838aa9007238042388acb14461e9c4188b8315a2011c77e8a09017e012425986fb078a233429889928093002456c8adb071a1602023cadb1d1a03d44828d371a8100e656b834f0a0900b656b8b0701220c2a015ca2905cd00a656b8b0715aa0d2c2824009801233441be8bb91552001c1be807315b600a4234803915ae016401685b5008e0124059884f09963114015805906fa2b6c01c8ad700520124059884f1192206a023c839189e186c336805c8057001c015807315ae0df402c80290072099c02380490166213c3ff8a1d15b611a453b806d038e23b402888a70a56169446086be80db253401440519232) (ReplayFast.packedGroup 6 0x1c8202ecad91d9a0172032c8411141017602e8065008e12bc02080d9013a15d476e8a6c81d301042488be701b1039e5228c1a80ef141c03b40e59de2037a071cd370f4501de411807681130ddc04480a281c312c41e7862080873bdc021409d9dee027206fcef70d31037677a804281b33bd404e40d79da63b8a023cefd008d016645f805881a7168402c40d1917e1fb2063c8fd018d0336219811c80e713e4039407f9dbe3b4c7718ef70cfa01fa065c7150e32134a064c23f071102ae41880aa818f298447c882a801f0a4c00740c39cca172c4cc40098012355a060cad10b621dd44e240ad815a3b2a05fcad115b61f0c3488a470a0102ee73686c719ed024e7768eef0816156c20881070175012e049804a817b1f2c3de86c08177042457340b9842613fa059cacd0bfe011422f40b1959a291c3488548815f31dc1a040699da601a2056c575178902a62a18884814f2b342ac8b5e81470ddc29d40a19c9e004a01dc94b007501de77e8076811302241c1409d9dfa1a7203fc69900fd023e4188a5280ff010c03f408995f21bf203fc041095d01de0238ef500ee12ba03ec281118e0c6a03bc69d0081019641180650aea3b7202eced100b901ce70a86c70fcd01b63da8ef280d313ec7734065975a208202ecbad1dcd0166738880c80a339c4743400b80161f5a025c4390fa9012600587d4808f3c843e640439e4212b2020cf21103900f62ce8a9e801f003c56d4039914e16b201bc191027900c65a180a8805f234456940298c5e2b52012c5c715b9007e0be818c803706ac56740198ad62b32004c38307e5001e0038aa915b9001e5dc801b0052001c554801f00122b641448a3d0032252c1888ad7099e31140ee81db154e16d4418802f0bce28a44b98acb0cca02f419e859f004a0e440ad878504b229ac644836906be0b7400a402580122b6400f801b000e00a400c8aa90512133c622802f159607744a5883112e6225401b8a3d1452042c6bc80310b6a0c442f485e70bfa353c69b8a9919d6176c67f80cf19f631b422b8487004a2e1c70a800113de38047048219073e1c9c72d8e730d8e060437288030d4e199405e85af111e144c76e8f21154e3a347668efd0a462a8c0ec84810d3d00de1ae8ad70836354411a8b8880632ee456b8029000e006c554801f00122b64265838d003216d462280eb051229ac0ed81dd0622252c51e88150bd200cc0738831005e179c2ab8973159619942898047113a2bfc2cf8849108a18ea017c7a7062228f440a88310bce297c33481d90ea5006e5dc86c7003633ac5b48ad7003e2b6c0048ad91a6e024c1c680691dfa35e41db8e15000e3a3455480610952066c5c387e702e6043200dcbb915ae024400f800915b20edc56b8831000e00a400c8adb071a29ac3d3894b0a4e101c0b980eb097a00f4700801b006200bc12982f7049e2b0c0478858805f252c56d8141071a132c48e8bf3034e17d42338a2901a2264c10b866f04de1d4c031878f16760d1401b8a4a8037007c0048ad9076e1b1c70a8adb099600640038029005e101c6bc8d370fa60ddc04987d50ad21f9c62281dd03b6288c6a786c50f4e252c7468ce9078a006c1c18d311a82355c01c825305ee2b0c3c28cff1dfa033c2dd80f480732b641db894b15b60504265838d08fa069c3268efd1452014407a81f7187d00de5f682050f6100c62da859f0bba22cc201402f871a2b5c535894b01222aac0d581730062010c0ef8115017a0bdc0d3401f95ae024400380290032007c0178ad715a216e43e281c30c3a2a3403285b507f6179c627842117de15442788d770a26099c0b587f906121cfc3a0863a805f2b4454680650f8a16d4188894b147a20542b185e9058e059414287f11aed007e56b80911772007a015ca451115007e56d84c915ae00bc0048ad9071a007c19e800700322b442dc87c5005220c4015846904a20e1c133816b021e1efc0a18a71130223fc1a487730ef20acc0018039062600da015cadb0992380456c8575071a3b7c54c8ad10f8a1bac6a680070dca3a347668e150082252c3638ceb16d210e43eb8aa915e234dc727809306561a8c1c187e7066e16840098803178e35e440f8123019e33fc5228c83121600aa021c831144606ac05140419062252c3d38aa91446127c0d584b30df6147c466893b126e24cc49c80bd0dc628d43a9403797b62fb44b281ff020100be56b801f00122b6419e8adb071a13245dc8ad700122b64048800715b62b5c356836905ee0d7c2fa80d1006e259200fcad100321f1400385b915961e9c362801f0082002456c8029005e2b6c1c68a2315522b5c04885f3106213242e384b3155600c428f88cd0ff22444404876106b20fe43ad82f70be901065658ad10cde1dcc1b282650b2500c6418803105f100be5118ad10b721f142da8aa700ca070c2f38c4f154601b2016caab1399007e56b834f0be6141200cc02d035e2ee40048ad9005a2b5c55480910082318c0048ad9005a01241ae81890052001c55486e51d9a3bf400c8ceb139e34dc56b8d7915323c8400f82e11c9d007e74686c71c2a380463b83cf0872073428a84430faa15a43f38ae519d60fcc3648d3118aa22fc0098803178e2b5c04882a71c122d1c72c8e731d0a2f5c5d683af1da2166c15f86ef06820dac28283db0fd633fc05880af0332)) (q (ReplayFast.packedGroup 6 0x39b40828b55021a356456c8ecd104615d406e401f95a6008408b800d15a2001c56687c3003e132456d8a470da210a200fc06915a6008408b800d15a2001c56687c315ae2b24048848d106a0dac56a830700d6291c21486910d961bfc03f8007159a2b443488ad30f862b5411e8109048208341a48811114e007a03fc07f033e085c48b85850c2a1c7453f8a8b00f605d418087ab04a602a203fc007159a291c5698021001a2b443e186910dfe10a40b380b115922b5c048848d106a0dac6648ad5060e147c07783d3110a2894394825302ee34f402d878480d701a40108ac9022e33240068ad1000e2b4c56687c315ae0244246883506d62b54183850515b60e6c0ad84b300d62b4c0038acd0f862914368863880d72914368810d084a10bc055807f0e1217ec56c806f028601ac1f581d702f101fe0108007159a0c04182825309fa043c08040698042393c73286c71c2a35e45648117199238040068ad10dd6001c67e8d4d001615a43f384dd15a62b343e18ad701223a3404280190ee61a141a38a1b122e33ac2c984d916d201ec69b81610dfa02ec4a0832b020630f40098a9d133233dc5eb8e6d10022d540678cfb18da1bbc3d287af00d201fc5698007015901fe76f882300fd02160108ac9022e33240068ad1000e2b5c048848d106a2b541838ae5159a022c2b0855916ca31dc0428691016a12cc53b815b15b2021c08c40b5800e2b340108117001a2b443488b650ab22b246648ad30f862b5c048848d106a2b54183805f09b2132407e8a01017d021674680211c9e39943638e151af2380456886eb000e33f46a6800b0ad21f9c26e80e10962160c698801313322f5c4008ad515b63b7c1cd84c9029e297469b802d000233ac54e80cf19ee39b45aa8d591046021463680cd18c5021609c808481172b4c0038acd0da2022a043cad315a2001c56687c309b2109c1208827047213d40a6405f80422b2408b8cc915ae0244246800d15aa0c1c0038acd16ca2b4c56887c3106a1b4420f842f08ea017c5698ad1000e2b343e1859f0eea164c29a807b039e02ea02fca0501dd003656b8ac90122123414180db06d62b5418385050062133c00688c700fa25fc0aa8ad9105a05740ab849d00be018c05b80b5114e10ac20c87ff05162b6c252808682330e4452e408b95a62b440038acd0f8620d40108ad511722b6c1cd84c914ba291420f8425085e1c242fd81230286147c33083430b3e14d40eb808a822f2db45694029800e2b345238815083a008456a8ad300520f9c474890f12261f3c1b140d795b62b4c0038acd0f86035a010c94300422b2208ac007159a29144d3403d95ae001c56684ef0079037e56a80df15922b5c1a5811681bf2db4569409b947a026a06bcacd0d220692056cacd0da20462036cd791879010606b8115008202b403680de817702ec56440a18266049c05040e7826e2b2203ec00d00fa2b22021cacd0da2039a020c0430081041660f810482d3181c56440c98c1203220b2ca4f159104a6477812882c70264186411391922b2206cc87910f617ea023c81f008e0364020c0410225058669b8acf000e33f422b40418272010206ec13901b9035609c80d4822b04e408a40e9827203a2032c13900c901de09c8076808704e4021407f827201fa023c139008d017609c805c806304e4018415d8272145a0adc1390b65009609c802482b304e4270400d827200320a9c13902a5055e09c816882ab04e45a4415196422b720a7c1390b29053609c88ba829704e4450414982722eba0a3c1390511051609c8c7282832aa456e413f95522b7202dc13900b504f609c88588277127c09ccaa915a504a64788a410a2504860908ada81a30b3456640a18296052410340598d8e38547008e6518aa034402c85cb01410276094809d12521caa04ec1290139048656686bb05f22adc2ac812108e904d61bc86ac825f1a441204007800e2b22094c923124a1c82092c0211c9e2b5c04883a90922114c7004123910a1a542fd4007800e2b4a06ec8b101b9043656980070219039653e835a81bb037453680e4822b0374072c0e5022903a656d8edf0aea207c69b804701da03a4089403794ee00da090cb7f12a5030e4588bd700a3030c02841178be6125206ac0d510662f1c5eb881f1162011c06c81158082044e4a184ae80a32a740284111870219ea087c5c315a9043656686cd026d042e56685ff0e46331a084c5a915a1041e5dd837110c904161a3863914ae013403d8a4e82032bb417c40fd848203ba02ac1d700a900ee2ee803a818b2b545238691151a205409d8981018a030420e87710eee15c43b78b8b128a252447b89dd196619c415940fb95aa167c48a863a806f19d43d38036817701342b08a50814b02946148b54814b2d544298e791cf60c7c3d2892b014902e656d838d06ea043c161860f028602e2028ce651c9e02ec02840f590fa22e204fce791cf617fc495826b02e9021676f8e651c0217fc5aa8d5900fe1ebc3d286ef195209dc22d8085013d014e568879b00a61caa004cc77096233f4566870500122bdc67140f384c611d2077cacd0a3e1abc49b855913f503263a680c90e9102e63f480b9156502b60568ecc80931154024408981121152070c0e108a903b62f6846480ef2f5c6ac8076809734dc02540eb87d2044204ec72b125a) (ReplayFast.packedGroup 6 0x2c41880231512291456983e700d20acc47e806b11f22314422855f1a2e14f45538014805b00e40118ad3000e2b343688831148a00842b080430bb600cc56d88fd0992285c01d84b30275008e0038d7919fa008c6988089000e34dc05187a28047399400e80211c9e35e43638e15007e008c36187e701a5008e01c8ad71062001c5668a4500422b545698ac901220c1c1b58041114e011c56d84c9027612cc01682130f861f240118ad115b22c0c0b487ff15e500b601c8ad70082229c0238adb1a6e052c2648edf159214141a78e0106d6008456a830701222b9401f8e651d1a2b4c0038acd00161b445228e4f0d8e385401b8041114e00e456b804715b613245648505069e38040108ad5007e39947468ad300162a8c0038acd0da220c45228e4f1af233f438d87a7173a288c0168aa718ee12c4022899917ae200402881f5042e098c06840518d62056456c8ecd012e03a201bcceb0002014454e8bd719ee2004736805b1d1a2b4c0108ad500162a8c0038acd0da220c45228e4f1af233f43d08c6300ba2d5442a8a97063e00dc37781c1015d01765eb880100ee0174553843f03dd016e02d8347008618e408280790175016e56b8ac9069e3a345698aa3000e2b343688831148a10044ff8aa7008a2d5402e896308d6046c0734059800e33f425880e11a6e1e8a00ec00719fa0072022cacd02160114079404780722b5c5648505069e38040108ad5007e39947468ad3000e2b3400586d1148a393c6bc86c719fa38546688ad91d9a2f1c01180470e361cbc5ce802d0bfe31dc4cc84b118c62f5c382805d16aa39b467b8a9d1a6e03b2023c0391d1a2b4c0058cd11d9a2f1c56c8ad700822b24282834f1c02008456a8307007e39945518007159a1b444188a451c9e1b1c70a89ff154e00c44cc8bd700ba2d547368cf7153a00040a4814509b22b4452a869101f9008e56b8ac9012212341b58ad3000e2b3410987c30f922b4403c84cf028a076c0ee85290602008c6bd404180722b5c5648505069e380401f8e651d1a2b4c0108ad500162a8c0038acd0da220c45228e4f0d8e385450a85a307aa2a9c50c8ad91d9a2f1c023804113322f5c02e8b551cda33dc54e80010292051426c84c915a2035c3e1812e808f385456d8edf142e052c2ba80470002030a020cacd017a00c6059819f021500b60038acd0016291456986d102da1f242b08ad71062168c130802d107a0a4404c8537026a00c201fcad70042393c5648013069e141201cc13f15a500de569800718362b343e4802115aa17fc085894f145100c60038acd10a22b4c04c802115aa1fcc35d87c90ac229145518a2318fa2b0c0838aeb007e0c54065861103b22c3a016c007159a2b4c3e48bef1079002e0058150801b288c5698aa31062001c56686bb15a21f0c553847513021c64088400b80722b2456b809115a6001c566800b15961aec222802115aa0c1c2468cc9006220d40068ad10f8611d438b89cd006e090456c8391069200b201ccac9000e002c5658ad3159a11140108ad5060e3324018800d15a21a4456d815b096602aa018c00700162b2456b8091091a0a0c41a80db00422b541838acd15a611140188adb0736056c0a984b300bd007e448888f0c6e150c65986ab01c9002e564811715ae02440108ad515a6001c5668307091a332441a801f1cf239ec3728931001a2b443e1800b0bfe2e4428f8559144200e4523869108520b6c44280a702ce1b2c4088177041a04ac0d640399592045c6648ad70122123441a801f1cf2008456a8e7b1262002c28f83070bfe28845c8892b000e1b940068ad315a22b343e1836b15b6132401c8adb09920e6c73c8ac915ae14141a9836b15a6001c03a82ed02be1e14090808100b61164041817680730c04129893e80171b1c70a8d791592045c6648e0100422b5400f831f1cf239ec4958b29000e33f4372800d1a9a002c2b487e715a62b4456687c31cca24c454b879b0c662b5c0488e8d15ca393c1a3891700321dcc34284d919d6164c69b816116d201ec19586fd017634c44a0801300b230f454e805119ee2f5c73688010072067c11d8ad3000e2b34545870b0e3e1eac04f40399dbe318c0678cfb014a35644118041070a010c63b401f822e2b5c5648091091a0a0c41a80db00422b541838ad3000e2b3400f8063148e205420e803103ea2d5c343803902a9018e00f8ac9022e2b5c048848d050620d406d802115aa0c1c56d839b02b6054c259805e8063001c5668835148e205420e8ad700422b54289807f006201f456c8063051501fe0108ad3000e2b3456887c3018901ae47e88f90ae101a601080fb000e2b3459989ad11f20aca02fcad3000e2b345ab8021148a2a2415988ff11f203044c9401f9592045c6648e0115ae0244246828301b60dac2828e8d0042393c6bc8ad30d8e001c67e8acd1c2a39940068ad11a9a1bac3e1800b0ad21f9c26e8069003e15845b28c77096203842c18d31002626645eb880100d600845648117001a2b440038acd003e15840268ad30f862b5c1b58091091a1a44216805f068e245c2c284d900f6059202fc11700422b541838ac919922b5c048848d106a00340038acd003e15645b2805f0042001c5688ad3159a1f0c56a84d9099202fc50080fc80bf04ec259805e80d72b6c76f84c9029e07cc54e8cf70da2))) (q (q (ReplayFast.packedGroup 5 0x97c109836b160203c4013836b1592024407b806f16022b3436883d4804f229c56686d1009a250c50385970bf62b3c0a1800105420b0a011cacd0da216e43e28831008607f4522851f0d1600ac407880917de088c013402181be16d46278007159a20ec02181150a3e2fbc2a8891f005500160028acd000e2b3a002cad319a22b64564800515a2250c00fc14700022b3a00ac007159d001600285cf15a5001656b8ad30f861b443488a3f01be2b24567800700022a8c00280ad023e27441b58cd501ea0364026886f15b22a9c4a18abd060e051c00a829f05fe02342f480ff15fe2dbc50c8d3d026204a41a6401595ae35e40b08d37002a2b3c03087a31a620f5c0008ac915a61b4400380050732380423880df15461f0c51f8aa7006202441b580ad009a1fa45728cd51d9a2b6463b86910e1a27443758acb1d1a2af46298307028e164414c8e4f1a9a25040368125003e156c010807b18c6047463680eb01aa3b74264802509d2041425989010565008651f86d119aa2b64565812d000e0014564809106d602b402687e910621f0c348870d01be070c52b84bb0eea35d407784f700e228940bb401f806a03e402a401590622b4c00a811f000e2b3a00aca3f15a61b445118a150bd22b5c56989430da2026c56c87c301be2b24567801b000220f41b581470a16058c08488cc80272b34005c007159d00064a18023007220c45698007159a000426484cf00762b6a000c0211c9e35e40058039005a31dc02c8d3115ae2b24282834f0026380400e8073012212341b58007159a20c40118a8915aa1b947468ad30da229143638e15029200dc6688ad91d9a0054259813b004a229c4b883971dba128c0008ad1153a213c67b8b5901aa03e433f4015800e2b345698023006e2a9c40a86d1148a008456a8aa3106200a400a86650f9e007c2aa816e80772d5c03f403780722b4c0038acd00161b445228ad70042393c6bc802d18ee01646988ac90a0a0d3c0098e01003a01cc2588ad5060e008c3728e8d10621b1c67e8e1515b63b7c50b813b1a6e12cc02f80151436318c38280ed153a33dc01b802d15922b5c1b58079014200847278d79001631dc02c8d310a0a0d3c009801d00e60d4c0488bdb15aa008c3728e8d15a6001c56686d11062291447e88f9018e22dc2af820f134e0ffc76680d4806f00cc47286f70b3223a447580211c9e35e4005802d18ee01646988ad7159214141a78013003a01cc1a9836b01222b5401186e51d1a2b4c0038acd0da2291429b855f009a269c3f48cb90b7a2b64766820f01260352019cad91d9a15d406a401595ae2b24282834f00422b541838007159a) (ReplayFast.packedGroup 4 0x380400e856906ee071422180e31a6211c400c85ff0dd633f47278edf1d1a00243828c3d092200cc0758c6d1a6e33ea012c02509922af40a580670051007e0088ad9007a007c564402d9592004456c801f15a1006e0088ad915922b2c00d8ad1159e00f400f4025804e001456d800106ce13a40088ad9071a2b240a5804f0b21006e565801115b2009c569800515b6000406f8367159e006c003803d0f4e2b34017802502c612cc055402b81d600ca014c2a3053e0f8a008c02715a6001456d84c900020d9c12880df15922b3c0038acd12862e0c0108a4504f20a8c152827f142e05240158011027a0bbc1f182bd07822b4402781430cc211ec4c084e88003000456740138da2004a013c4ef15922b3c55f8000802f2b240488acf00022b241a58943129900565678b6d002a2b6400b8ac9000e0004566800515ae1b441b3802916da001456d800115ae0d9c02b80070686008c013402980de03dc04880f11592291415680b8804f005456c8ac915a2250c00f40219592250c55e401595ae2db400a8001159d005600a802701be001456d836700ae258c4b08343159e16d4210802080232b6c00883a3005100ae5648abd04fe0d9c56d80df127a05ac5848095022600a603280670585005600a8acd0da20f52013cb6d000a2b24048806f01ee)) (q (ReplayFast.packedGroup 3 0x38c6988471173233ec2488c6d0bfe00aa006c00f05460082004cd791c0200440138ad3000a2b6c003800b19fa005405180490ad22b646758b690886038c698847101be1b94566801b002e393c1c68edf1d1a2b3c69b8aa30012004456c80011592250c0a3400995a235345cc87c3154e1bac0678491006603ac6368cfb136a1e6c04e80530c1e246c2cf893311fe0322003cacf004e001456d801115b20e340008ac9007a00946318ac915a6009c06f800515b600440098017000e2b34553808f007a1c6c016801f001a1a2c0048007159a1f0c52282310ac2008c3e082c7115a17741268643196500265728d4d1af2) (ReplayFast.packedGroup 2 0x2b4c0a08ad700022b241cc8027000a2b6c00080091406009c569800515b60024264800106ce004456c838d002a00340138ad3000a2b6c004800106ce13a403d8011000e002c5668a4500262b443e18acf14ae33f467580cf0dd635e47008b691a9a012c2b48d37002e393c76f8e8d01be000c4da86fd0886))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000400a000000400001000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000400a000000400001000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000400a000000400001000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 156, 178, 205, 207, 218, 235, 251] 0x80008000400a000000400001000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
