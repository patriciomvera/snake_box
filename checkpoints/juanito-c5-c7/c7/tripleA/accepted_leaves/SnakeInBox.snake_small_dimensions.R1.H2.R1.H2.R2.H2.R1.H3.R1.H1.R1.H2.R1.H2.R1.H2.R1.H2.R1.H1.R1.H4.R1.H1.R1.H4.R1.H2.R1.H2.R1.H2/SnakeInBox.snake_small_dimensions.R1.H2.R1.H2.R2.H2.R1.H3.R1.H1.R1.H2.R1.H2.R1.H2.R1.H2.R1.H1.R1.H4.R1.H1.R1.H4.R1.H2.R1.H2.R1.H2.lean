import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x340580a012223044010) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1f21e43a869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x820fc1c837)) (.fork (leaf 0x15229c51827) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762744d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3e871) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb4d622c2)) (leaf 0x1e2304588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a432849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f43a85d) (leaf 0x130830))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x16a2944a885)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e21c428831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x720a40c809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1e23bc74871)) (.fork (leaf 0x18e29c47887) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xc057923a)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 1 3 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xd219c31827) (leaf 0x123896))) (.fork (.fork (leaf 0xe210418829) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23643c859)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x108a0f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x7f07e)) (.fork (leaf 0x1422744681d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e430841) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11c888)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23c4748e5)) (.fork (leaf 0xfe1ec3785f) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023f47c8f5)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x10c175) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc216410819)) (.fork (leaf 0x1c629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d45a875)) (.fork (leaf 0x13623c4688b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xc6d8630a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47b879)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2bc53827) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x60040)) (.fork (leaf 0x1422744d81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021f43c871) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0xb7d68236)) (leaf 0x1e2304588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a424829) (leaf 0x12581a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1b22644b895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xe218428811) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x19e23c2780f)) (.fork (leaf 0x1822844e821) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2023c458871)) (.fork (leaf 0x1922a444885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc357f2fc)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x20230458841)) (.fork (leaf 0xf21c434867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2644b893) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce38c51863)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23bc3886f)) (leaf 0x3a05c0b015229044028)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc28831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3105209411822042804) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb255d2b8)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b23244c859)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xca13422805) (leaf 0x15229c14827)) (.fork (leaf 0x16a2a452825) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xca58d240)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [55, 56, 119, 120] (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432863) (leaf 0x122814))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f22043c859) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce12423807) (leaf 0xa213424845)) (.fork (leaf 0x16e2a453827) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1c43786b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3c861) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xb6d662ca)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa33462885)) (.fork (leaf 0xf21c434829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x114197) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1d239c718c7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1422744c895)) (leaf 0x1762ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41c821) (leaf 0xda1341680d)) (.fork (leaf 0x1422744c891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023c474871)) (.fork (leaf 0x1922a444887) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11e88c)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822fc50841)) (.fork (leaf 0xee19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13225442815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce39471863)) (.fork (leaf 0x10817b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x10714b) (leaf 0x1ce38c33863)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc36831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ba2744681d) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x110a1f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x3643c85d0b616628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1d2394648a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb0559232)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc33837) (leaf 0xf35df258))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc21741081d)) (.fork (leaf 0x16a29451885) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x19626c4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc216428821) (leaf 0x120810)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 0 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47a879)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1101a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x6604c)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f438841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb956b2d4)) (leaf 0x1e230458831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1ce32463847)) (.fork (leaf 0x107169) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b22644b819) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1f23a46c8c9)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18210418821) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1922a448889) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc4581300)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xd219c24829) (leaf 0x124818))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x15229444885)) (leaf 0x2e0580a914c29044028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b428831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3a05406805)) (.fork (leaf 0x14227c4d88f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x12e23c43883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xbe57523a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1c43684d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13a26c4981b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11a884)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc34839) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc5b877)) (.fork (leaf 0x19a2b446885) (leaf 0x126645274))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1161f7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f21e43a859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1021e420839)) (.fork (leaf 0x16e2a453887) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x2023e460881)) (.fork (leaf 0x17626c4981b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1021fc3e841) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb5d642c6)) (leaf 0x1622b454891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ae2644b817) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1d232454889)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15226444887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xc157b2f4)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 1 5 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc58841)) (.fork (leaf 0xde19c31847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x16a2644a885) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x10317b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1021fc3085f)) (.fork (leaf 0x1622a452889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc36869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13a2544681d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3043085109211421841802) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xbb56f238)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1b2324638c5)) (.fork (leaf 0xf61ac3182b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429845) (leaf 0x119802)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1e43b857) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15229451885) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 3 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424845) (leaf 0xfa1b42e84d)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1c437867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc3)) (.fork (leaf 0x1ba2744d895) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021f43c841) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xb85692d0)) (leaf 0x1e22c454891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ae32463887)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1b22844c897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc608bf)) (leaf 0x1da2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1a624c29813)) (.fork (leaf 0x1822844c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x15226448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(prev h 2 3 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1021fc3e87b)) (leaf 0x3a05c0a914c29044028)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1b635469853)) (.fork (leaf 0xe21b434851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x9211404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11d80a)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x13a26c4988b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23a454869)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb355f2bc)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc3a839) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe21a418829)) (.fork (leaf 0x15229442825) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19a27446885) (leaf 0x125643274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcb58f240)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431825) (leaf 0xd0599244))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1f21e434839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc216428849)) (.fork (leaf 0x16e29c51827) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1c43786b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5b036)) (.fork (leaf 0x1422744d88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021fc38861) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11b886)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a424829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023f47a87d)) (.fork (leaf 0x1422644b895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1e23a4588a9)) (leaf 0x3542e8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12b826))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e23a468871)) (.fork (leaf 0x19226444885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xc257d23c)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 5 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x202304588a1)) (.fork (leaf 0xce18c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16a2744a885) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1021f43d875) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23a43c869)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc34831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18a29444885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbc5712e0)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb155b2b4)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f236464899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2a452885) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19a2744688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc958b240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xee1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e46c879)) (.fork (leaf 0x13a2644a885) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f61f43d83b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1b634c2d853)) (.fork (leaf 0x1161a7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1be33c6588f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x73)) (.fork (leaf 0x1422744a81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1021f430841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xba56d2d8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xda1ac3182b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023fc778bf)) (.fork (leaf 0x13225444819) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x106605262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023e4788e9)) (leaf 0x1622b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1ee35c69897)) (.fork (leaf 0x108175) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62ac538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15226444809) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc5d84306)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 6 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21a432849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ae2644b887) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a25446885)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c434831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x9a11406805)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23bc768b1)) (.fork (leaf 0x14e25c47887) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1d636c668cb)) (.fork (leaf 0x1da1f43886d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f21e43b839) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x107145) (leaf 0xe21b41882d)) (.fork (leaf 0x16a29442825) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e23c4580f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xccd92242)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1141f7)) (.fork (leaf 0x1a625c4a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21d42c839) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021fc3e861) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb55632c4)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432829) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x16e2644b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d43685d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b23244c889)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23bc58871)) (.fork (leaf 0x13222443885) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1bc33863) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2644a815) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1021f43085d)) (.fork (leaf 0x15229c44829) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c430841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbad6e238)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1151c7)) (.fork (leaf 0xde1ac3182b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14226444819) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x132834))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023fc7c8f7)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1e43b867) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x14226410819)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15623c4688b) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xc758730c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 3 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xea19431845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f23dc74879)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xd216424847) (leaf 0xc21742884d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x43)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f43c861) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb8569236)) (leaf 0x1822c454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19e32463847)) (.fork (leaf 0x1d21a424829) (leaf 0x12589a))) (.fork (.fork (leaf 0x108139) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3dc5f8b7)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1e43a855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3a06c0a813)) (.fork (leaf 0x1822844c891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e234458871)) (.fork (leaf 0x15222442809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc3d8023c)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 5 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x20230450841)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c49887) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d638c51863)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1021f43c875)) (leaf 0x3a05c0b015229844028)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c437851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x10a20c02803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xbdd742e6)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1c436865) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a464869)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23644c859)) (.fork (leaf 0xf21dc3a869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x820e418829)) (.fork (leaf 0x1ca2a452885) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a27446885) (leaf 0x124e42274))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xd219431845) (leaf 0x122894))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21a42c839) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x19231c24847)) (.fork (leaf 0x1ce2a453827) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x54028)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3c841) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11b806)) (leaf 0x1e2304588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e438869) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x2023f47a8dd)) (.fork (leaf 0x115197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1d239c718a7)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622b4548a5)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x12223c0880f)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x15226444885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc1d7c23c)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023045f841)) (.fork (leaf 0xee19c31827) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d639471863)) (.fork (leaf 0x10c17b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d638c35863)) (leaf 0x15229444829)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc34851) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x113183) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbc571238)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120890)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 3 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde1a433863) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a25449885) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1131a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x70060)) (.fork (leaf 0x1ba2844e895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x2022043e871) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb9d6c2d6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x19231c43847)) (.fork (leaf 0xf61b435863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1b22644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1e23b4688cd)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x103175) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18220420821) (leaf 0x720dc0c817)) (.fork (leaf 0x1c629451883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1922a44c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 2 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21c434865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2644b887) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec2e83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19231444885)) (leaf 0x3a05c0b015229852088)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ae34c49853)) (.fork (leaf 0x1e21c436851) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a09406805)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x114a27)) (.fork (leaf 0x18e23c43883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbed7623a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1c43682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc788c1)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb3d60234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1f21e43b859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1ca2d452885) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 4 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1a432863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a626c4b893) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f21e43a839) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32c4584b)) (.fork (leaf 0x1da1f43682d) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x42004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021fc3c871) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb65652c8)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19231442845)) (.fork (leaf 0xf21c434849) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1d42e83d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1ba3344e88d)) (leaf 0x1762ac5182b)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b458871)) (.fork (leaf 0x19226444887) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11e80c)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023045f8a1)) (.fork (leaf 0xde19c31827) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1aa2644a885) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x104a07) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622a452829) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc36851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x10f183) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbbd70238)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1d232463889)) (.fork (leaf 0xfa1c43686b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x119882)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1e43b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15626c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217428821) (leaf 0xc8589310)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 0 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xca18c22825) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1021c430851)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1c43784f) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x64048)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1021f438861) (leaf 0x110619268))) (.fork (.fork (leaf 0x109159) (leaf 0xb8d6a2d2)) (leaf 0x1e230458891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ae32463847)) (.fork (leaf 0x104169) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1422644b819) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1a2334648c5)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19226448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc458123c)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 2 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13225c49817) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec3e87b)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c436869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10413f) (leaf 0x11221404805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x12e23c44887) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762744d893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f22043c877) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf21a41c829)) (.fork (leaf 0x16a2b452885) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2344280d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xcbd90240)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a62cc4d893) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1f21e42c839) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xd212423845) (leaf 0xe21a428849)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1c437867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc38841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb7567236)) (leaf 0x1822c454891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x19a31442845)) (.fork (leaf 0x1d21c434849) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x2023f46e87d)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023c4608b1)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c698c7)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e418821) (leaf 0x15e23c1780f)) (.fork (leaf 0x1822844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a458871)) (.fork (leaf 0x13222442809) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xc2d7e23c)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 2 1 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1822c450841)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1d639c71863)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1021fc3886f)) (leaf 0x1622a444829)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234466891)) (.fork (leaf 0x1e21c437869) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x18a29446885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xbcd722e2)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f236464859)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x720dc14827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1101bf)) (.fork (leaf 0xd219c31847) (leaf 0x123816))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1021e430859)) (.fork (leaf 0x1622a4538a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1de33c6588f)) (.fork (leaf 0x10716f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1021e438861) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11c808)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1101c7)) (.fork (leaf 0xf61bc35863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1b22644a819) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc788ef)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10a175) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x820e410819)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xc6585308)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432829) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x110a1f)) (.fork (leaf 0x13225c43817) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a31446885)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e220438831) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x11e21c07807)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x18e25c47887) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbfd7823a)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021fc3e879) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb45612c0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21d434839) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109145) (leaf 0xfa1b41e82d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e23c4380f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 1 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f446168be318262fcc601510fa21e4404602510fa21e3cfc5fa510fa216443c5f2510ba20e442c5ea5107a20e44145df5107a206441c5d65103a226440c5c951139716435c5c6510da21a30e2888d11122023cfc887910b220a441c6268c4f187244246188f37182e30145fa8be517aa2efc5d5910d973e2b0c5d04f379872302456b8c0aa21330e460f8add18414446888910b221e440479f9105220630d461b8c1f184244245df8bd517ca2fd46028c171832302c6018bf317c62f445de8f3717262e9c3278ba09e6f2e2c79b8b8ca213441c8818bab175a2e845c98ffb1719444688891011e7e443c8859105220e440c87f8c1b183a30246028bf517ca2f4c5ea8bc7177e2eac5d68b9f172a007c5bb8b7ca21744148858bc0a20b2ed486c8bb6a22344048888c06a2032fe48718bfaa2233cfc8888bf69e7f2fa486d8beaa223443c8888be6a21f443c8858bd717b22f1c5e08bb51e7e2eda888d111221e2f6a888d11122022f12888d111220a2eca888d11122122e72888d111221a2e22888cf251e462dd2887d10122162f0a880d10522022ec2882d109220a2e6a884d10d22122e1a886cf231e422dca885d101220e2eba880d10522022e62882d109220a2e12884cf211e3e2dc2883d10122062e5a880d10522022e0a882cf1f1e3a2dba881d10121fe2e02880cf1d1e362db287fcf1b1e322daa87ecef1153a3bba879d0f31bd943ee8798deaa1f343cc6f450f7a1e6379a87acde521e72a4c6f150f180122cac00550ef80122ca400550ed80122c9c00550eb800a2c7400350e9800a2c6c00350e7800a2c6400350e580122bb400550e3800a2b5400350e180022b4400150df80022b3c00150dd80022b3400150db80022b2c00150d980022b1400150d780022afc00150d5953e2a5455650d3953a2a4c55550d1952a2a7c55450cf95262a7455350cd9312002a865c987001543264c2800aa18f260c00550c59302002a861c97f001543064be800aa17f25ec00550bd92f2002a85dc977001542e64aa800aa16f254c00550b592a2002a859c94f001542c64a6800aa15f252c00550ad9292002a855c947001542a64a2800aa14f250400550a5927e002a851c93d0015428649d800aa13f24e4005509d926e002a84dc9350015426600589330011425e005893100114256005892f0011424e005892d00114246005892b0011423e0058929001142364838006a117241400350899206001a843c901000d421647f8006a10723f4003508191f6001a83fc8f9000d41f647b8006a0f723d4003507991ba001a83bc8db000d41d646c8006a0e7235c003507191aa001a837c8d3000d41b64688006a0d7233c0035069919a001a833c8c9000d41964638006a0c7231400350619186001a82fc8c1000d417645f8006a0b7001c45e8004a0b3001c45d8004a0af001c45c8004a0ab001c45b8004a0a7001c45a8004a0a3001c4598004a09f2284001504d913e000a825c89d0005412644d8002a08f22640015045912e000a821c775000541063b98002a07f1dc4001503d8ede000a81dc76d000540e6370800aa06f1b7c00550358dba002a819c6db001540c636c800aa05f1b5c005502d8d82000a815c6bf000540a635e8002a04f1aec00150258d72000a811c611000d40863078006a03f1834003501d8c16001a80dc609000d40663038006a02f181400350158c06001a809c0030bfe0002808c0030bfa0002807c5e9000540362f38002a017179400150098bc6000a803c5e1000540162e08002a00716fc00150018b7a000a7ffc5bb00053ff62dc80029ff716dc0014ff988ca00227fbc46300113fd623080089fe7117c0044ff188ba00227f7c45b00113fb621680089fd710ac0044fe9885200227f3c42700113f9621280089fc7108c0044fe1884200227efc41f00113f7620e80089fb7106c0044fd9882e00227ebc41500113f5620980089fa710440044fd1881e00227e7c40d00113f3620580089f9710240044fc9880e00227e3c009080a002a7e2c0090806002a7e1c0090802002a7e0c00907fe002a7dfc00907fa002a7dec00907f6002a7ddc3a100093ee61cf80049f6f0e740024fb5873600127d9c39900093ec61bb80049f5f0dd40024fad86e600127d5c37100093ea61b780049f4f0db40024fa586d200127d1c36700093e861b280049f3f0d8c0024f9d86c200127cdc35f00093e661ae80049f2f0d6c0024f95800a0d640034f93800a0d5c0034f91800a0d540034f8f867600027c6c33900013e2e19b80009f130cd40004f87866600027c2c20900013e0e10380009f0308140004f7f840600027bec20100013dee0ad80089ef305640044f7782ae00227bac15500113dce0a980089ee305440044f6f829e00227b6c13100013dae09780009ed304b40004f67825600027b2c0ab00093d8e05480049ec3029c0024f5f814a00127aec0a300093d6e05080049eb3027c0024f578002026c0014f55800202640014f538002025c0014f51800202540014f4f8002024c0014f4d800202440014f4b8002023c0014f4980ea00027a3c07300013d1603880009e8701bc0004f4180da000279fc06b00013cf603480009e77019c0004f39807a000279bc03b00013cd601c80009e6700dc0004f31806a0002797c03300013cb601880009e5700bc0004f29805a) (ReplayFast.packedGroup 6 0x48a674590eb1d1946de3a391b6a44f3fbc7fc81faa44b05a43db522393b629fc90e8a250f8e20da910c90d1226434290fc2170f262a2a90ec9db0f75486e4ec8911119548665348aa0a42f1cf486a52158f361ef2909d1230c4a187c908c11d241f020c543520d94462d8c50f520b91da23cc54b9209869a0fb2903c79b0f79426e03e807715453e7e7cf920389a6153a8fed0ed133247f2842caa114ca421453551f185362a8414a8a8d13de0a744ed8a71058247c454d920312ce2a2c84d8247144947de02e91b0a40b3f9c869509ba406259454b838d21362a844ed8a8d13de48148f58aa114e247da902ca7113b62a344f7813d151247ac516890f14ad480e5508a7113b62a344f78a29240604f40a48a890c3e47ac516890f14d2421c358520395422a344f78a7113b6289c5148b2123ee47aa900c5f5111547de5508a2d23ee29a44908f36a3ff239c47090d0a3ef2a845168a69124241ec1f98a571626268c54c51ef80aa174c54351fd909a250a8f8c29d052a0a6c1608aa114e22a344f791f1057a091c54591fd165a25c48f78a97145629ac8fb8a9aa3fb2a8454689ef151646ac53889db145247f486a8a9b154229c454689ef145629ac4d589b723ea23b454b51fd954229c44ed8a8d13de28a48fe89af13722a6c8fa88ed152d47d622391f4a3fb2a3455089ef14e2276c5148a6514d642148f551fb827e1b3454451f9a0e6405680a90d0a15341cc86851f185822a8453889db151a27bc5128a2723e208645508a71151a27bc53590a916b22a5c4ed91f91516114c54d91f721aa1e743f087df205e19443dc51f9954229c454689ef14d62d6454b897523de2a6c8fbc9ab136e47d61a684c4a3e72a343ce870d0fc147c654689ef13b629c45128a2d23d547be8d5895d21a947b689181690f6d47ae54688eb11ca47a6868879f0c6a1f7a8f3d1ab23cb1c1c86a51e392ba259c86a51e1852a0a9c8a651df88f6477610a84c2a3b7091454851d98b662a1a8ebc353153547564fc89f1151a13bc55051d38892112c54591d18bb61cc28e7c3b707662a242fd8a98a39b1be437390d4a39705bc0f951c98a2e28f455051c783f647160d681b521a5470e087825d03f947065478a33237f1a243fe51bd81162a628ddc6350c2e19aa8dcc579154146de3a581b121aa46d687790d2a3670e0c1be90cea363015c02f8a87235f189433251ad8aee2a828d5ca8d0dfe1e743f051a98dda469e31287b6a34b2a4436a8834a34704f40a091a1906a2a428cfca83152204f454d519d944a2d74511519b86462a5a8ccc2471521465e78b8f26a24f449c72b5195a24e39528c9d1271ca546468938e50a243448469f518fa24234f28c6d1211a75462e8908d38a313448469b5187a24234d2888d1111995445688a8cb6a30b445465a5183a22a32ca8c0d115196145fe88a8caea1bb4374647517da1ba32328bdd0dd191545e686e8c88a2ef4374643510fa21e31f28bad10f18f5442e8858c60a2e7442c62f5107a20e30aa8b8d107185144968928c0ea2df44946065101a2022ffa8b6d10117f93cfe79f8beea2d73cfc5f65103a2062f7a88fd11f179945a688f8bcaa20b44145dd5167a20a2ee2889d113172145968898b8ea1ff43fc5bf5163a1fe2df28b0cf1916d1457e54f8a00a2bb2a5442e515b953e1ea28acca950b49455e54e8522a2ab2a7426c515395260c9a8a8ca9305f5453e5438023155e00928a6c8391521452e2e585dd229300ac5435147951e14540d6823104f545162239140a2871bac3db5141869a11ec10c84c2a27f0a7c14d8a8d151e1e6c3dd513d828a04f454485db0c3e199289dcaa10aaa0f6c2bb513993b6289a89bc967144d44d64ed8a1ea26727bc510513187da3e9c1f8512f8e021c2c86a512d952e0b8c1a1831ca25708440f95129891a125486951279c9a438472751219a62437c6994f3787de2a6a887d10b18ca443c79b510ba20e442c890510fa216443c6195107a24a441c608510ba20e442c60a51259812302c891d1230c462a22891c0bd0c522a1a890cc2f188a311c8848c28a20f441c8808c00a20f441c79f8bf0a20f440c8838be0a207447c8818bcea23f2f1c5e49119811a2a242fb8089150d444688a91111971445665590e519594446888910f2216329c64a911d222a31246188c331842304c3268c0aa22b43748889103220e3cfc8859101194e44746548c8f223631ec6319115179e2f8488c8bf11802305288ecc9519262b8c61c511b992a324c6358aeb18d9446688191071e7e440464a8c9318c631946288c53188a30bc88a8bcf17c22fc46008c111812302c085868b151144566298c51192a324c5e38bc9021a1a345445111a1ba444464850dd990643746425111a222442c8878c7f190231ac6369115182630cc79b8c63222f31445738c529e6f3cdc624511598da31ac6048ad91815443e885910f1831442e88591011805442e8858f3f17e5442e883910b17c544468819110a20f440c8838bd0a207440c8828bbca207440c88990ff174e2ea45cf8ba117222df45bb8ab716f1444688891072216443c8808f3f18d23cdc6248c6718a631445e88be317e6300c60c8c33182630546048c0b18022fc45f08bcf178e2f24087869315113cde8879103220a441c8858f3f2202442479b910d182e2e9c6188bbd1896)) (q (ReplayFast.packedGroup 6 0x2a5c1a990c1219a501c9db8a8905260482a03c0f7020246caa02c79b24c1500e0a486d11521500677989e11de94ffe54593fd84721b2c54853fb95424bdc9e68a9110360b729afc79b26bd4fe613d8a8ea7ef27dc83c8a8d047e19a29fac23f15194fce1238a90a7e305d40b88aa2a7df0c2455153ed951e0a94115827aa7d71eec3de9123168248429f4c177030e434a984c34b26114f9e24190d2a787164c9e153e5843211ec0fd53cda79a2a829f1cc1f0c8630829f0c4c71fb6130a9efc1fd159207ea9eecccd0e12333a9edc70515494dc69b881faa76f022c9db53d9889e25cc54b53d7957204829eaca99111e2d5c44653d3874e0ec486753d18b622a1a9e7c29b052a0a745508a8d279b27bc9e353cb863e2ad48cd53c9a20a447a9e3ca6b15414f162cf93c387120fb29e0c84924354efe2e585b0a77b2a8c02581a4a77737bc4278df0a77337fc7008303061a2a8a9dbca992232020c9dac8912767210c54353b1907e22429d7d3ab074a0ebc9b690cf275b0dec79b53ab87e20fb41c0936ca71f4e3c9c153a99512047409191190116020c54c8a871122210c54b93a7869a4e641f653a5876e11ec2a953a383d6076426353a18c6a19048685393a7264e0a9cfc1f515fa07f29ceca912702086416e539ba232022c9c1539986f60e049b0539794da2a829cac21b243e2a429c9d38f150d4e4610f847b03ed4e3e54c8b3f11294e3641c938b8fce1efa9c4c74b036e2a3a9c3caa114ce2d4c5365385a49a1eda9c1c88f15314e0614d829d26ff299c550537d92e625c48ef8a8aa4872a248738f9b2486048a9a2cdf51c094d469a89344a6f70e942a753798d962a229bbc5d10e614dd626384c31fe63f6c869537395320cb455e832ea6e32aec0fb536f93b6450a9b6c3c30792433a9b5c7e115194ac637692b0a6d3020c0b181f2a6cf2784280920ca6cb2a2c2ed89710e61474e22391d3152d4d8e36a934902454d8607a80fd219d4d7e54688050fc14d7654782771ec609ea9adc17f02e6434a9acc24726994d5e54886d5106d4d5611587bea6a721e44418aa4a6a30a9c4068a8ea69f2a6483d9083112946c633291b10bbe2a5a9a6ca910d9620da9a5c6cb25ce4d261db8a9aa68f0a8c1588a91268b20445465343811604729a0c85110aa4b4a99fc8e311d2434299ec3a307860fda92ac10524aa433a99dc17902fa2a8a99cc80b106d4cde547828704f14cd65448085023d4cce1958a98a663063c869532f8d6a2a22996c5db11da1992995c5db11da19ba994c6cb15122a6c993c083076e0472992c3d115454c8e03c8aa2a6434ad4546531f816202e4867531da63a1484550531d947a1474547531b92da4754513531987e62a6a98bd313156a452298ad1d509ce289a989ca871eb63d840125311824e2a22987d08d21a14c367cb92faa61723bc974530991622a62983c6eb15154c163cd87a1260709e4547530182ca44aa97fc78b0f221e6454592fd82ca07ca97dca9905de0caa97cc5cb0e614bde5508a7913de203c53552f585220edc2a752f382ca4bc604192a0a5df2a641a192ed85c60caa975c4e723593fc60f981fd1eea3fc486952e992d6287a973c11d15114b9623f81f2a5c702dc05790cea12f425c847849b25aa2a82970ca8d0f36205c3f052df863a2a5a96eca890d622d1c35a52db890a154a96cc9af1356435296bc4d50f6d4b564db89b921a94b4e338867b15494b46544925f21a219dc35851e58dfe4792967c78b10694b363bd878915494b2e54385f52593210c2d852c78aae2c542aa52c5874a144c2c1927325872bfc2aa52c1868a130a95fc1690de22a2a95eca8d151e1e6c8f3873f0ffd4aee23c83a925454ae610c847b0b32130a95bc2a30536498495ac79b151d4ace0b28169150e4ac631687b6a55f057c0ca92ada4ce132a955c16102d6499a8f3ca8d23ce1f82954c3190636130a953c9e10f6d4a9631686ed0f7d4a8e28985810ab14a86147821908f607ca94fc393152d4a7653b9132a5372a2c38187790e6d4a665438abd252f009c543515195322a5c4229150a51f4a3c73d528da51a3b0a94ad28f1cf94a4e9478e7ea5234a34762528f9cee43a473c528d9d7e43bc760528b8a360a142aa5289a4be43443cf87bea42f1cfc90b5287897212d40d25285853e2a3414f829b05462a3c3cd87dea5072a34402879b0cfe497c837906d0fbd48a69148e8ea50348a4748527fa4523a4a93ece9f07a63a8293dcedf09363b8293cc4c3098e3f2c933527794fe0e945428a79154211ec93ac5130aa549ce1d285830a261562938c29b05b949be87490cea4db43b420c526b950a49a623d854ea4cf123c24490d2a4cb0a2423d9248a4c7202c41c52618ffa2a3a92fc6190c5e434292ec97112e62a2c10a81a4a4b7246c1df8a98a4b3439c269836aa4af166423c8552a4ab1a040848a8ea4a72a443658834a4a343a427683c906f1493e2668af5098d49362cc924b93b627842a7524994fe29e45428aa1248f14542a9524595360d1c2c683f0a4871a14920c68921a148fe1908a96a47b201441c523ba33a287c855896121a948e61c2837f219d48de5488a79246b203c41c4fa795423e9c7d58576a26b29fc89a5233944628844ed89e1150a1552918c9db13c21542917c70903122a32916c6cb106948ae0da847103e9) (q (ReplayFast.packedGroup 6 0x370c40c8dc0a8a3370c9a88dc0a89f370c9a38dc0a89b39b48738e6ea8972a6ca258a891d2e0eec74a544b9d2e496c74a54499d6e43b475c54479d924f6476354459d9e43c47685441a8822a3c78291c91e05510e51a8a8ea8833c1498e8f02a87f3be48ea8efaa87b434c9338435098950ee93391b8a84f2784a1354398ba21bb439854379512048408e8ad3286b0fb41f891311f363ee4867543380522ae4013504180862a8a9c6d1d513de46b2a15ca8b0f064d929ffc18302f62a8a95bc61721a1504e6f788451be141c66ff8e0110b6214c55253a993b62892a01d403219a43041a98347069a2a5c9d49071150e504c3658a90a8072c5c9d4940321820d1c8668353256e27849ff942aa0131bac398542b8e7e2a3c8a18a8b0d9650aa9d4d2b7151205044f093a9243f2a2414983b7069a2a5c1a990c1219a4edca14811ca7532a248608293076e4adc4f08141162e0d4c866873f151e1d6c9d491230f6d503e4f78a24a56f0d3454b834706a6430486692b720e22a1ca078a8f0e7e504c3658a90a81b02c405c936ca81f43348608353068e0d3454b92b720e22a1c9ff940f21962a6458b90c721e2426484a940d243e496c9c190090bf6504c9c4828908f62a449cf855727224afc0b2816302da145441c938d1516434c97b90410e9a25c4546874f0e621cdc2d485c9031e1c6438a521fa81e2c5c934540da19a43041a98347281e2c5c88c9383077249a295bd2b7162e2a241db829308f6492a95bd40f162e4adca068a8f08f6487c54483b70526153a90fd0c10e7e11ec3a5834d152e0d1c1a990cd20e22a1ca098a9127fe1eec3db87e702de20e490f81f8a7ff1a6434d9382a81b4adca0790c1068e2a641a990cd281a0a249ff940f162e49a29ffd25b270617ec34c9389273e4afc3db540d962e2a241db9268a56f2c5ca0792b722324304866834706a64e0c1dc9268a56f0d1c54c834d152e43341a990c1223222444218a8721964adc9c18a8f0e7e504c9db8a911512503434d890d280a1eec54687a523fe287c4b893fea863129c8dc542ba18e432c548828f044250aaa17ca8d1f623ebc11b542d9522052416e542ba79e0b72934c28924d1503e86592b721820d3454b834715320d4c86689db14ae245c48c890b12222a240a08293281e4edc97353b5951a4cec11b822b282b185c3dd540fa19a43041a98347069a2a5c5448293281e2a6458b9123021e50a439f9415276a2a3c543920b0176287c3db87bb26c21d64874889121a221a480e8668a853448c1499389273e4afc3db539da60e474a9c5c7df1519509654786850f4a4982a0dc5d1150d4ed654c88430bf22242a0aca89153202d4a0a93b4a56f4adc544834d152e0d1c54c835321824334149941b150e210c44891190bf24e2423d81f7273e4e4410a8a8b0dea4d92a13ca550a9d506e86690c106a60d1c1a68a97256e2a241db81410526503ca0d8b1707e6509ca128a8f0e7e1d2ca099419276e2a4490f934b273e20e4891816f2715509654482932182431c86690cb26c20f34a12941927124edc9ce921f042a4e7c0b79364a84f2a2454c90e709a602ec1b592e705f244644485425a18e432c1e683c9272e4dfc550942515161bac3ab9364a84b2d4c1208a8ca8470b745485415951244642fc92e7016a2a1a975ca99112a1a7c4485405951e2014a025419a7125042838ca990bea210c44852b7a19a43041a98347281a432c54c9403069a2a5c58b90c70d962d24548828f27e62a2c2ed821905ba08f454692b71542206c53393c720e25064a099389150e4b2c37e93e4a8332a4411e8a8d153217eca0c93830f3e4882a0dc34715320d4c86090cd28361b2c548828f25d617ec9c1891728294bae548828f068e2a641a990c1219a504ca0a8a87122e4e3aa0dd41b25d62a3c3cd8a8d284609045455423a5d62a3ca0d90f12196431c8608353069a2c5c1a38a9907c60e441f4838f0e7e1d2c3f390cd15122a5c9db879b151a1e941ee85db2846210c41f8a870526503c9cf92e72426058c0b68ad30cd2434c8d984e921d63eec868907320f24dfc53792670af5508e54b85db15120e4454c889510e60a4c1c785db15124edc1c8940f273e4b9c90992bf15a61edc33491b320ca41dca10d0eb21a14bae1f48a8907060f8c1be834d152e0d4c86090cd26c2502aa0ed07721a1501e3d0822b1519506e1f4838307c60df41a68a9706a64304866941b1512501ca0e8a9110424bac39f8a8f26c2502a975ca9126a22a241f483dd07c60d3454b8b17068e0d4c86090cd27124edc9758287151e20144058a8d1542139c2b984b1094e07e495f938d0c4a2a1ca0fc16302da499a975d35115120e0c1be940f25ce4d845698a8f236620144058fbb151a4bac550541da836501c54483e907060f8c1be834d152e2c5c1a38353218243341468829281e4d84547821905ba08f440b8a8ca8370d1c54c86cb16922a44a0d85fb0bea504c543541ba1820d1c54c8a91069a2a5c1a990cd1122210c543941328334fcc54594178dd61efaa0ac3e3162e11ec281854ea8270a3c9c48219282311ec9b8540d8d1a1a3c9c1540787060fa41f1837d069a2a5c1a990cb1512501c93093612819503e5448a990242048c88c8ab92769503686690c128172a2414393b7024150267878f10a80f2a241f483e3069a) (ReplayFast.packedGroup 6 0x52daa5cce6929715136733944ca97f52fca5454c1a98252eaa61d4c329795346a6894cea9a7534ca275121a24252aa8c7d18f299546368c694cca317462ca6c5189a312536aa28d4511a36461a8bfcc9722fd45de6379176a207440c892516ba2d645ba881d103220145ae8b5916ca207440c79f516ba2d62f748b48ba322cd45968b2916116f5510e98e9442ab1f0e344788a96a55f064c9575437a86e2a6aa1acf5b28694fde83693f6a6531b54994534b8daa4d2a9b1d36315114eae9d58a9aa4d729fc935513d829244f28e1cae5238556369058a9aa9f711e4a7d548d8dd65232a4fc99d293d4df64b5937ca6734ce45485367a7b24d9a9e0d0e727814d5e09e9356a67b4cf454d53c3a7862a6a943d2871515562e91e8a90a437439c90d5589a7b21152ac3d123017d45062ce9140a28b16548a25433a8662a1a7d9cfb31511561641c8a90a5334a648a45583a1c602b2ac0d0d7007d55fe13e8a8eaafb09dc547557ba1ca0572abcc273151d55de11b8a8caaeb15cc550557390022a3aab8c837152155be86f8776aadb20ec548556b8fee2a3aab4c7f9151d559e3fd8a8eaacb0c7c54b556394ca2a82ab0ca631541557e3588a88aabb00a4543555b804a2a1aaacc1a51515555e3ed8a8caaab1ffc54755538fc62a32aa8c7e11519553e3ee8a8caa9b1ab4544554ba1c2228a86cd0d90bd555264498a98aa8f43ac4845545911a2a62aa1d0f1131555068718612aa7f43a446f553d90de2a5aa9dc575154154e613a8a8eaa6f15c455055358af62a82a99c891153154c644a8a98aa5f21d454b552da1da250a8afd1d522bd436e86d809caa571cdc545552987ee2a6aa93c7331515549639c8a8aaa471cc454555218e6a2a2aa8fc6af151154763558a88aa371acc54455198b6a2a1a898d1311535545e0908a88aa2b048c5445513824a2a22a88c3ed1535543e873836aaa1b0fd454d550b823e2a22a84c023150d541e86d8600aa0b21cc54b550390da2a5aa80c871152d42ce4358a96a18f431c85951b7837246daa7fc21908ee07caa7ec1f703e606d40d68fcf21a553ee2cb83b30ab553e62cb94f7868e130aa7ac9dd12c2289aa79c88b1531472698e91c9151d53c64b4895f21a953be06180c5219d53b687388caa06b26c44d98aa4a16742cc81a54eb9516479439b54e98d564cbc82e908128f1539e30f9142a9cb43bc21a84eb085d538e86f820aa9c32a6c1d994df868e0fb2a6ec73f132a1daa889d11317495146a288d44a9b751446a354d9a8a23522a6bcd931b2953566c98d96a9a736d46db54d19b6a36e2a27d44f1b89533ea278dc6a89b5134738544ba8963a62a24d4491d75511ea238ecaa88b511476954cda8a2352aa65d4511a9953266c98d98a98f364c6cd54c59b263672a61cdb51b7553066da8dbca97f36d46df54bda89e3722a5dd44f1b9552e6a268e72a96f513473a54b5a8963a6aa59d44b1d3952c6a248ebca95f511c76654ada88a3b52a55d4511a9d52a6a278dcca88351047835115a22a3322a00d4011ded50fea1f8efca223444467154a78f161e3426151d1a3a22a2aa52d3c707a629baa51c793292d528628a847b0b02155aa4fc99f133646f40f9549d811612140f9549ba6c209e2a4cca89075603f409154978dda1bac5438083239552563768a86a9272a84834906d14d1524637d86e921a9523e09e8a9aa91b1bc4376920f2541522e5458733205e1cc2a44ca8b12da521e3c88730a41327bc51353858a5e4e14544853d11e6482280bc7bd202e1edaa2eca8b0dda5172a42c90f2741520e2ea85c5154952064f78aa0a8ff446404186af16921ab2a39c91728e551f68f290d50dca1cd2a3dca8b04722a329c2d385069a2a6aa3cd02121a151de0b681632252499c9fd5385a70a2a2c29785390442113426184cf166229f459b853d13b608e454688eb11e62394a0a8a9b07ee43442b08aa112424e1aa3ac96d12ea130aa39c99b14ad51c64f78a68a06b40d486a53858a5e14e429e853f2709518611d8a8ca70b23cc4ed92b1150e187c54d9209270a450c1f694610432472c0a491190d55482654d813d241151be3cf86170f7d51b637686eb0de22a1c04181f4a8d719fc93054698f7e4a9437591cb150d519e3ce87bea8cb1e743dc5463954214545475461922e515aa0ac79f2829517e80c901d24c1517697c8a8aa8b71e6c3df54598cee19fc86854579532021c97754558dde1b8c96c5453a23217cc2fd92ef150d45d6150881b1519443e1f88a9a9f673ecc7dc8124a2c7144c2bb50ff950e008c5588028a23b19a4333912323f62d2497351058cca19b447288eb2209437654d83f5162e0fca882d01921a1447e08090cea23747943f0510da21a3102888d111222b445488d9107224a440479f9103223e44148898ba517424374545911d150e01645cf511da236441c89291011e7e440c88f910522262e945d085cf173d437688d9107224a440479f9103223e44148898ba5174217745cf511ba236442c86e8ca3223a310288dd0dd194a45f4651911b18ed4436886910922e2310a886d10d22262e94882911f22063cfc880912522123092889d11321fe45845b38b6522c62ddc5598b78a1bb4374887917318a631448ba8c6b15ce31b2a28cd41272a350aa27d44f151e51445488dc3053a3702a27d44f1542)))) (q (q (ReplayFast.packedGroup 6 0x1e6caaa55bb95361b2c54483b70b2e11ec9258a8b042a1b54aac95df27d61f343cd8a2524ca2a3a95acf7521a610d47f384caa07b07ec0ff86f7241d40fe54595df2bc255642e68fe7150e434c55c8f7503fd576654d86cb15120edc36a859724165762805ca9b278b0d349e255e1a246036433455d9951657641208a8b2bb211243658a890ec24e540b4847b03e6020c54391191536165ca4e8821105a448c36986c723922a34af084c3069a0d4c54b95330b9a4764a8290b31ffe402c8248a13154a40fc81e93c726d6145495a55d995361b2c54483b708f6165c9258761272a2a2c0b481f301062a1c3748081223207eca4e8a99244e208441691230da61b1c50f8a2527b2273c85591df29220d341a99389152e53cca9985cd110641f4862887923b254147ff9075154a40f4aec935b24ba035caef901b21a2439c90d854f22aa1374ad480611e5e3ca48ae91592b76217aaecd1c9151a576497b87cd0a2a5552af3d4f32a66417483e90d0abcb145455092d9278d574e5458af72ab14d3e2e690b2abc32a6c2c98a8d0d962a2454581690ec24e54a4e9227104220b41db86d52392576c9f495e12bbe1f5c3e4850f27d654444ef930927424d3cae99218abc722a485955e18a1a5562aefd12301ae574433455db9042576c3d88a0d26d5576e41095d9151a20b48e495dd0f361f3454795db1451577689187baabb714544df92f6abb32a34aa995570f3627bca3155d78a2a2a82aeacaa125ee26fc89955d39536472428a8b3524c25444840908b261254c2ae8c0590b9e2a1aae7d02321a15736543923b26a6170c8ec8ffd0cd1572e05980bb219d572647290d0a2073dec86954af95364db4a23d1b3263142feaa490bf29e551162f88aa4a51b37cc70150f59be6381aa69d4d321e953566b394d4a52b359c94a54b5a96a355aa28d4511aad52ce6758d04a45333ac68552939982334a8bfccc119b145de8bb917ea2d745ac9499229296b52d4a59929125194fae9f58a88a5234a44a229446a55f059c9575445a88a52baa1ad43515354d8e3659362a88b4434a225113a226440aacdd1132b35441e8899106ab3b444cace516ba22645aa949d113252548a68899228a96b444ca5a54b3a22652ca946d11325194a468899290a88f444ca2354afa22652baa22d11328894f2688993c8a95b444ca56510da2264432acfd1132b3d45c68899170ab8f249c43155c5924e192aae1c9bb10c157064dd871aab7f26ec2d555bd947e1eaaaddca3f0b4d56e615d852aab6f0aec27055b587aa0e5aad9c3d505fd56c61ea8064ab5f128422c55ad89420ca2ad5c4a1037956a62508062ab4f128424f55a589420bf2ad1c5270a49568629380c0a217149c26d5107a20e442aaced10718b5567e883959ea2e345c4ace559ba2e2566a9e4d3c918ad52b6a568c56a207440c62b559fa7923172aced4ad18b9566e8818c5ca21b440c8865441a8823c2aa1fcee7287d52e6772943ea2033b9488054b1a9623b72a5bd4b729715666a5b8ea6a2df45bc75351279c72449a892ce392249565e71b9124ab2b384c71255939c223892ac8ce131c4d43ce8798dfca97f43cc6fd54d9a9b237eaa62d4c5297d52aea6294aaa97752eca5551619ac235da8b3cd611af1448668a9120a2f3345c89052819a2e4a02888d11119f945f68888cfaa2e745cc8be510ba21645e29e4d3c91879440e8818c3ca95b440ca5651699e1a3c428b2cb7722c93cfe5bc9164a1fb2de487e5449a8923b6aa5cd4b91d5145b6a5c8ea4a89b51347515103a2063092883d103220d4f2688193c8a8833c04a20543f9dda50fa880ceeb287d52c675894b0a96f3994a5b516f9cc652da893ce4b224d44967249126a32b391c8ca51879c8a46528c9ce432325536e7209192a32338fc8c850f39bc243caa6ccddf21e543ee6ee90faa99b376c87d50f99bb243e2a65cdd721f143de6ea90f6a1eb374c87a54bf9b6652faa55cdb1297d53066d794c0a89f36b4a6054c39b56530aa67cda9298553466d394d0a97b3694a6854d39b46534aa62cd91298952ee6c794c4a98f3634a6354a99b16531aa64cd8929914a3e6c394c8a9ab3614a6a54d79b0653528b5d16b29ad4a566bf94d6a2d736048b58d64a52735a48b5d16b1aa948a68b58d58a24334b489052819a5e44828c7cd2b231d49fe694918ea31b349c8c6544b9a4a46328c5cd2323154626690918aa96b52d48c454519a3a46228b5d16b28a152d668f916ba2d6340aa59cd0722d745ac674528d99da45ae8b58cd0a52333548b5d16b197d511e8b58cc2a30b32848c25181993e46128c1cc9d230552bea579180a2ff32648c0516ba2d645faa57d16b193545f663c917ca2f331dc8be517b98ea45eaa22d44522f145de6389178a2d745ac8bb544598e645ae8b58c54a21b45ac62c5107a20e44328b8d171221945ae8b58c3aa95b30fc8b5d16b18454f268b58c26a227444c9e451979e26465aa00cf15232d45965b29164a1fb2d9c8b2543fa87e43f4a0054b1a96252b2a24d449288952c6a5894aea8935124a2354b1a9624a42a24d449251952c675a94b0a8933acca2454b7a96e52caa5cd4b929695136a26944aa96f52dc93f54b9a9724a02a26d44d245152dea5b8e88a97352e4743544da89a3a12a5bd4b7252552e6a5c9294a89b513494754b79cd6) (ReplayFast.packedGroup 6 0x2a3c9ad851b23c2570c4f089db24d1570e54d919d23aa0d34ae1951122623e6c86755fb8c6643427acc59715353cd623d8f34aadf38ac4408e28ab33383c70595972b31571e9b693189f4b2a6431d93a1154a422c84088a727053cd628a8a8f166a14449058a8315164564adf8a9b0d962a241db86d52392492c79a958f11da23ac47293192a222a5c2af856506864fac54c879b0f4a2a34868935b2b864db47d2854f2be7242c52b4f3595361b2c54483b7166a492c289920b15061b549748a971e6a1bdc54380b30176572c9b6837b26313cd69058a8315361b2c54483b7166a492c50f895727b246748ea92e90a2a2a3c54591592b7e429c0b486d523923cd481e81f3293a46dc0418a99150e16b4a4888492bc241e4af98821137e517caa1887d21a157ce9058a83233a47549748a970a2a2a2c8e495f32aaa4534ae3915d84722a32af9cb350a222a2c54d86cb15120edc36a9463268e2a349ad95c3069a4eaa79aca970a2a2a3c59a85110a26448c0b48a9b15120edc1088213272a08348a69463268e2a349ad8f35010601ec54385ad2b864eac19f8b0d26320f441e48aa325c64fac33487a72b770334abb4f35952e2a6ca8b943703ea3d6c7a3833f161a4c641e8936d15464fac7d1804b0f4e48fc79a9576a4174564545816915361b2c54483b70daa472423d82150b2e482cafc903d24961bdc3ad81d31ff24ad45439517286e56ec05980bb1f7609bc1a68347151a433c9f58a8f152e2a6487487a50f4e20fc86886892ace209c4058a1f144a2a8443491d5268e57840679576ab7f429c0b48a9b0d962a241db86d50ed2121cadf8aa114f257e4af9924b22ba563c4769511152e0d0c54c898f27d640c486a912b92ae27ac513515d94f2121c3b481691512287c8ae89c5236a44acab755f98b2e57e2adfc4870ed205a454d86cb15120edc36a85110a2a2cd4547924b2bf22a0cadf958f11da4c64a888a970abe15941a193eb15321e6c3d3899b151a153c9ad8fa52aee3d649b655bfa4962a249748a1f152e255c8da95beabf308540f9949d01062a645438843152e40461a6844d098556a6545946304822a32aecd1b72bd1456654d86cb15120edc36a95f522b22a0c54d86cb15120edcaec84872b52164c9258769151605a436a9011154245748da81f304224e54ab7515d92ae27ac51450119536164c3658a89076e1b542899011152e25acae690b30b9a2a1c05980bb295d404654d8a89076e402a8acca9b2b52164caec84870ed22a2c0b486cb15120edc36a82150892402c0f9949d0986020c54c8353150e2a5c2e6920b0a0e42cc2a7895b13225242ad4ca9b0d962a241db86d52bea56a2ae1cf5d1eb255daad4d5d9090e1da4545816915361b2c54483b70daa56a454195f324964ba48ce8a1f152e42ac4e291b503e656fc108956f154146d6041808b236956fe54d9517286e3d6c1a18b0d15324c644cd936d1f4a153aaf9ca83090e1da454483b72392160c2ce8aa12ade20849ca89bd278e07cca4e89eb010646d654c8a87131e5242ab7ca83090e1da45449237229a2a34aee880b151e4784ab78a99131e46d4af781f3238e020c87795f2a36b2a3c0fa8083021e2a1cabf9491044e46d2ab7ca8901165274af781f4ab5357642438769151605a454d86cb15120edc36a86c7239208542cb903d03e65274913924b2232020c0408a99256a2a1cadd95a927b211349068a9715421734ab755a9950e1ba49259123151605a42619559069a0d4c06b95d12bbe2a5c859950523b2256c8019077203652444c8854f1f4a455426e95a91e5301847958f2f1e52191c32495bf2b864564808915cabb32a6caec86cb15120edc36a95f4abef4b6481893eaab33388470e8e331c5e461ca6d8e611cbe56648b68eaf296157d62cb920aab9b2a6cae68a88abe752445435463900a203ca3155f184822a2aadac2391519571e3d887cd233950ce0d390d2ab9b4c2445491bd286d49ae88c876703e957762888519207f2a844058a8eabdf071c1379516abb35764545816915361b2c54483b70daa11ec10a8597249640f47fc95ef20162a5c81f8a8312d628a41208a8d13de2a8428a8a8f0f36577281fc6d515361b2c54483b720162a5c54584490b2e085423d84cb207e091c120850727d62a3493587c5229957be3658a89151611ec10a8a9b076e165c92595d922461b4c36a86c7239257bc5418a1f25d24f644e689c1152e0d3426794372a22443c88c80830116036c2b09533150e2a6497b86e9151a573411c95eb229957be3658a89151605a423d8215207a3fe454d83b70b2e492caec86d523924ad4add8a8d2bde4f6421a844d143e4834869926b15423dec7d2915509ba5694a1986532adf42cc8eb921b898e15848875433952e448c5458a9b1512577c11f86690b9a2a1ca198ab922a241261a39436abdf2a34545847b042a2a6c2cb8ff9256a448c3658a89076e1b4c36a86c729f2130c265955915320d341a98239047e5744aef8a9727d642cca829031203a427c4ad900320ee43549c495ef10fa4124862935321a257ac873921b229a55bc2a78a790e2e4554550871d09be1584ae395b5263245747d48394abdf54cc9db95ed8ece07caaf5c813100e518aaddca9b0d962a241db859708f6492c54595bb27b210d450f90d3104e49940d88a8f2bd3)) (q (ReplayFast.packedGroup 6 0x2a6c7b580eb288d3e6e53c914cabef2a2cafb8a9b0d962a241db86d522b254540b4932908f60854af88a8703f62a3437d826f2bd246dc54755a3ab460adaafbd1592bee1bdc9948a86a9cb2a5c4b588a913a957deafb8a8b22b2539454d86cb15120edc36a951525ce3cec0b4932901022a1c3748f9aa7ff2a5c47693fe9ebf27d486a53ff952e210c4b585cd2bc54fc69f893ff21a53d8e7b18f5f2aed3e6e5418a8b15361b2c54483b70daa57d423d8215249607ec91392e9143e48ec1378a9727b24e24af4834d151a443c267935b1ed63e3c7c193bcabef2a2c8ac94e515361b2c54483b70daa54549738f3b223205a436986c7239257d4afb882d1042088c7cd8aa1256a1bdc37386f90ebe1d443bd8a87010a01f454c8fab069a0d041a98fa9152e3da454794252bd25554ab38a8d0f5e1ec4078868926762894aac89ed13d6574407290d121aa19a441f95332a0a400c9a94f6980fa3cec545851904da09bc07682631ed2132c7f79287276641027f7c07d27e2434c0c1817b21353da603e8a8b1ed25564021801d213655ec24990d29f571d44410882d1f761b2c54486d52a22443c8988fab1fde2a3caaa95670f6203dc51290cf13da490a7f7cfef1ed61b2c54486f7150e021454c807d0ea21be43738a8b044620b479d91191f7605a454d86c704da09bc07f826301ea4e6491c8a972b9a4f6421a8a1f144244cc86987b523aa2a349ad93b32af655dcadf801b21c257544f592cd21aa220c86c55d58b8e18fc33455cd951613147c78f6927664104aac4faba496529c90dd3d9143d4ad655086d515361b2c54483b72bea54549738f3b1f7605a48e49227265211ec81e8a87249609bc37486fb143e2a3c8ab93d9236e14a48ef84cb2b4e56ac1a092d51f0606ec7e2849c9f372a2cafb8223104220b436a8a9b0d962a241db95f522b25394a8a8fbb02d2472428885151f364ad454794250ea2486caaa95670f5e1ec434480f7144a287c9ec95592ba24fdc86890e726da433c7d5910eabef1b5454d86cb15120edcafa8a8b22b25394a8a81692bee573437b9329150d4ecea7184a509265564869801d2af5573653c8a8b08f6085492581fb144a09bc4f78a8f151a202c11c914cabef456455095f7104e4ad437b9329150d56a654795e90e7e47349fdc95b2b7727d4511521b951e4d6c9f48a8d0f3657a49b5873f13ea473295ac515151e144436a8a9b0d962a241db95f515164564a72951525ce3cec0b491c92652484c040847b042a2a1cafc81fb0df64ad48db95e92aaa559c54687a701e2486c1a6834106a62a5c2e690b327b2497426580e5093215742b186692b762a8aafbd15926523e6aaedd5d12ab13e6e28a8a8f0a221b5454d86cb15120edcafa8a8b22b2539497391192a2a3eec0b48a870dd21bec37b862508f60854afc924b03f6289450f92b5236e47549ec90ab23be556426590d5069a0d4cae880e50ac2158c9338a970cd247649fb93191ef2406c7cd95e9151a55dc7af80cf219d57a654791c928c657a27cdc08b1532439c7cc90d10a9e21f44c893b6a9cb165c54d5241924243427b4d3f12409482e7f984ca9f534f649b384b5226a153a7d5ca9b06a20d042cb90e92392144428a936d2b8e2a3c7d58fa91f5a482ca128f690f7649844ef92409ed31e6c3d38a8d26b655dc15685631ed2539486995bf2af63d1c55180432b0156fe7a0800f1545482e28a8a8f1016482a79ac47d132a492c8e6895b143d482e28a8a8f0a22518c9a38a8d2aea4d6c253957724961e9c3dd55c795362cd4ae350a795362a241db8597069a50da8acca9b0d962a241db86d523924564853920b0b263cd4adf8aa114f63e6c9ca95db2be22a345508a1b2bee4feaaedcf9b272a1b2c36a915924163cd4adf90a72be22a345508a7b1536164c36a91c92bb64fec81792d89f371b2c36a915924163cd4adf8aa114f62a6c2c990a71f362a5cad48a9b15120edcae6896b08f6275492595f6ab5329ec545816915121da424395a9229a0844a4e81f31532020c9d94f9b95362a241db900aab7f144c36586d522b2482c54d8593151605a454483b72b7e1d849ca949d15323e6c54b95d5108652bc05d8a869f372a6c3658a89076e1b5480555bf8a261b2c36a915924163cd454d8593151605a454483b72b7e2a5caea94af01762a1c37b88431532527424282111f363e7c540914cabab2a240598f5b150e545c42191bc9f37518c1208a8cab7f1b2c36a920b15362a241db900a9e6b2a6c2c98a8b02d22a241db847b042a1124afc903d0986132c37b8ff9256a074c1a883411f062a1cae99517016602ec0218fbb1e8e46cc8678aa307964372905ca9b0d962a241db86d52bea482c54186cb1e6a2a5cadf92e89eb32a3c8db9554ab7f2a6c54483b70b2e11ec9254f359e6a482c5418a8b22b256fc853816915361b2c54483b70daa47247ac8f9b0ec220849ca95d5293a489c546935b2bbe11ec92555b5951605a487286e921a62a1c21c80572ab1577e54c93951542429c5458169233a287cafb93eb13da4f644e5937f2062556491d80572bbe2a1c80e85af1092434443e907b27053e6e5508a83151647247cd914d2b6a1ec4afe8239151957f65508a8b25ee27bc96c902f04725542adaca8b233a27bcada4f9b95062a2c54d8a89076e5774a31880b151a) (q (ReplayFast.packedGroup 6 0x38a47d5887b154947de9ec896b2c0247dc54b5605999e06046665603879e0cfca94560195de5562affc16902ca1edc3128a86abfb135c173926ca7df0c049f755df8c4a17343324f9f951a0384abb90d98cd64b3606780c9219d43869179330ab9b50bc7b190cea4873f8c869521f869a487a9d9c9711f3651d2801ca99010e4bb27b4ca8b12ba288485b952a9f53314c07f8c509f5738ac4438e289e5338041858dfea5db4bb454c52b5a14a4b62856d031205e5542819d03323b14d16a5891891d5e356c8b68d6b1cbe535ca6d94bd1c6243dc9a28e18a153406485455a3ab46455a95bc96b2539575681b9556a1bf2a6c544808b068650daa01c9ef27153cae8f29526a43f0d4c1a3921f1531570e9d089f727154d8e8188ffc9e7b562c54655eda23257b290fca970b9a210c859503d953654448878fb723653ff64ad896521a956c64ee8965108254b28dec47b23793ffe218843b21a54ed6545896f23a150964c790d49f633a7c9208ea0a69f3b8496a8edeabf3446404580832bf14b269648a86a9cb287c8558a24abf34f444218a98a37b2a6c3658a89076e46f492595f90daa484c3db51bd8b2e2a6aaf0c90b1352295a8acc8ed25d14e9e9d38a9a9f370d3454b55ef951a0f2c99d942ea59317349645241924a4902a51c4450872434a9ebcee1136a3b7a994ca8b21a64d6c21c9558a3fb25848fe54299536433c8d983cd263157e636586d5153657e454483b72852164c3768a87265202cc9eb8fbb017652bc5508a89076e11ec5449497294651b4af78a8f291a3e6aa14d5f90dda2a1c3658a8927ae3eec37593292b9643a436a8a9b076e020c37786e30de247242cb9437069a57d41a3847b273e0d4c54b8a99249609bc4b885db14464fac50f8a8f2166540c3d28827107e42d486890d50d1250a4ab355f9abf2456454595e1088613440b486d50d9646f437b86e7150e4f5ca728a9909023ebe178926ca9cb2a2454d83b71f76164c543878b15062a2c22184d121da47244d094e51f5e4c249a78a9712d6275496c8473154249b417b8fb1295d4d3e54d83b720153ebe54d8593076e143ca8851bda2b22a2c3658a89090646f45438083042a472a8ded159151605a4af0844309a2120c93695f915361b5436591bd26123ebc54c834305e62a5c4b588ed269d3ebeaf08faf2bf146f654d859315120edc9e1943727fe46f27d7ca9b0d962a241db86d520164ffaafcd1591516578422184d11536164c0b486cb15120edc36a91c908e649b4afc86f7150e4f5c17882f71532153c4d48a891f762a2c9258a7f14ae24444858faf151e3ec4a5790cf154243a4405942521a13ec65458a8901ee50141208a8c9f5f3eeca238a9b01f2098c07a9361236643a4898931921a20d041a88faf1f6250549da55f98daa2a6c3658a89076e484c8ac8473151605a410a81f301064464afc95e120162a5c54385cd23b21ba422194f91532164c8ef8353099613442a790ed0da61b1c8e495f514fe42cca828a1312b63ffc86a89912a6643149a995eb278e15842879318abc31b2c54495e12b623ff437b8a87010640f2a72ca9b076e145455092d929ca2a6c9cc921ea07b2a0c54d86cb15120edc36a9437097657d41a6924b25d22a5a7fec6d515361b2c54483b722b257845418ffd2b622a2c0b48483207a492c0f98f3d01062a1c374949d15324ffc22295f726c63edc2418fc11f7e4724afa834d2476133c9c485611f06455c0dd95ab0a514d8e36a8a9b0d962a241db95b12bc22a2c0b48ffd293a2a648ac848303e6020c54393ff2bee3edc374903d249643b48e4851504de097c550936325b24bdcae155f795364c64586910eab872a3454d8a89076e57d457795c2ab63165c54d55c791d64342ae4c8eb2b9156a62c1859d1f362a8290fc34d2a213cd6175926ca7af2a6c3658a89076e1b549eb93629ffb085454555e1a2b243b45458a9b0d962a241db86d508e6165c21f95f5249657847fe94f90986132c54c834d152e3cd490f95a92b8d3eb62ae85632aed571e54686f7150e2a3c7dd91591f823efc545816915361b2c54483b70daa47243ad903d26523d1c7c18f5b0176572c9f581bb0f4e0704adc91570aba158cae38fad15de55da90fca8f15362a2c8ac843f0b2e11cc261834d152e0d4c1a884cb1f761b2c54483b724961b54afa8fc11f7e43b40b491c903e657e40fd808300f63e0c54386e90b9a42cc4ad90d5243e57a40dd8a8d038206fcadc95b122ae15842ae8563263257dcaac80e700c23cac9f587a72aed3cd654d834d152e0d441a086cb15120edc2cb924b0daa57d454581690da61b1c8e4851504da03e413780ed04c6492455081fb144a3cd437b86e723aa27ac4f789ed150e4b5486a8a8d2806550c99d887d2ab255dc02180511546437c9a995d50c564ada7fec21515153e6e4058f9aabc32a6c3658a89076e165c8ac847324961b54afa8a8b087e3f047df8fbd21da05a436393632a2e448c88c8ab9150e1ba437b95f90102085481e91df00f6132c1a0834d06a63e0c54b85cd2bc2541485991d90cae41dc80d8ffd215a435490f92b5037657a40df8a8d2b6257dc7949558a56b3e0c28a825f249209ac5508a2525aa47544f7849d151a128cad895f72ab255dc7958060abef2bbc5455159a2b257dc37b9329150d49be93790d0a88f) (ReplayFast.packedGroup 6 0x52b6b0894aca21b58448865171ac2245c28bfd6af22fd46068839180ab3b5844ace54b7ae2e52da949d6af252552c6b8a94b0a8935c54a24516fae2e45ba8b6d71722d95136b8b944ca96b5844b5794b4aebf5abc662575dad5e331a88ad11519c15d6e88a8cdeaeb312f425b91caaeaf448c3325755a032420486857538f364a92b6cd6d909855d4623395dd0aad5d3e4ce847d03e55d368ea84f7144147be8f795d1151547869a38aa1101e202c54691e1151d490e7f99242ae97278452391c90aa95d2654689ef23555b8e54b88432dc55d1e8f780512a4d5d168ba92e12aa6498483c9458ae87187c3dd574195125164aaf573f915222b426155a3810e4c027dbc8e513ee4672888c34722213db67b68fb72b460acab9ec085077a4b9ab9dc7911079481655089ef2ac53fde7fb9204ae731bac8e557378c5a1bb43e057338c3a5ccab9aca8f2ace2d44ab457338b961992b98c79b0c3e1eeab97d3d914455cb688c85fb03e55cae247843509955ca69d090d113ee4a12b93c0432ab15c961768845152d50ce0d59432ae470594aef8a86ae4338ac4428e28ae3f5064543571d954255d4a9d8fdd2e3714448694f43aab6453c7a18aa29e6b10f479a51af8b9646bab8cc15f02ce434a8b9c83f29d93e3654487bb0f6e1e6caf68a8f2a3a145492d85529e5f3cbc7c68aa2a22f165423c8221222311242615639876e2a6ab20c2912c81596eb2d9638a2fb44548be8ce719ca44446668af1199d441eb08910718da31ac88b9172ad6338ecb588e3cae2f2a6c740958f1d055c5676c847d1dad445688a96af99764afc65e561197422e7cb0885dd1515444666f9110a2e756748b95653aca65abc54b5063a0c64342b4fd1192d3d5c4e2ed8664ad672a2ca4f965d257e5482b5ad6512d6a2a3aa45d48b2a4e5acc513571193da2882b7cc8f32df15c3e60f92cd18415c368e48556ae172a641de9703868a5c0c54c57099bde0bb46f85707952e17742e5962305c62a1aa4dd49b151d5c1606380cb219d5c0e04292ecae030d3454d4f3ba5ce3ceca8a56ff877a153aacfc505143d50eea1d8aa0ac7f1114b1f5171a2e24424acf56fd8bba172c54396fb85c65422b7cca9b06860ed4a8854df9536563ca6f56f7a9be2a6a9a4d3492b195a769f0969d098d3cb67968aa2a9bf0ed4a6f56f5a9c22a62b79c4472de30d3426156ef898e2c3c265501fa03e408c93056eda74219a29a2cd192d6a5824684934522015bae54792172aa95ba65138b5914495b9eb4d9566adcb0ef454c5175a68e45d2860d0c123c95b8e2e890b2adc34f642655343877a4d0ab6fc7a50f755b7623590d2adb74f84a7e56a395165a8ca9556d9a7c2131c21d969cadaf41848379458adab0bb496f56d38f36479ab44cd5b2d11597e54782272cbd5b469f7919aad9f2834aa856cda7de4f2ab65d25f251241843db52c1888e4b02b52ca8b0dd65a92b64ce5b23ae3962b47c9172d1e2a62b63ce191c595b160da93f8ad87072c68c56c19c022c2c6ff56bf9bde0bd46f856bd93b64ac2b5dcc530d023142b5ccd5b1ad55ade667912f19995ad668091b719fd48ae0fa922b035a434ab47d68f06862a6ab59d0b721a95a3eb479510ad6338ac5888e28ad5f37bc4238df0ad5b5594584923ead574dfc8589218ad5325644b190d4ad4f38041838dfead4b2a2ca7591e52d472d14a9256a19c0a3862b4fc6a925cd5a767fb90d2ad374b9c5738128ad332a2ca92952312c64792b4bd525169a5482b33ca311456599ab4ac29b15415a4e37786e321a95a36454968cad233f94ab256879ad65a1ab41c6832d053d7e54691e72c8e3d7ab47d25b12322a24b46ca9b076a2a62b45c9ef144d44be89790f121c15a266b58df52d0f535ca5e90f6ad0b1bdc5435683a4aa19e487490d0ad03255c4fa8a26acff1134960567da8b2559ab3dd255260559e64c989a521a959de8f289f52aa159d64b88a96a2eb45d455056718e2659c2819ca87108640cc9655673a03a41bc86850a9a10e42a2b38c70d21a959be42194f2acdb245c54c566ba2324c02b34c62d150d599e550829b151d525605a94950f6d5996248848b21a5598e341867921a15936b268a90a423186c9085661951654ac59c9526acbf06b49fc565d931a265c8f2565b88fe2a62b2cd557203a5542b2bd10128815956339867d1549594e6f782e51be1594668081b719fd593e56f9422ac9b08642c79422ac970b8c0439508ac9325c47cd56478f3a1b8c3de53db8e064f6ab22ca8d13ee41ccaab52d38e061c14969564395124d84a8a5213a426590630f8a88a253499c89492f6ac7f0b84936563d8e961d1c86a563b8b96176c5439639152d4f2e9e58a96a56b548ca4592b4ac732a641a29002ac6f1874a8e5635a232045c9078a8924b65472b19c215089a133ab18ca890bda546c33a867d21a158be06e85dd0cc958b635b908b27a958ae54b85f30bf62a1c54c912d80ae44b28fbc96d23ed58a655093472ae9589e9a38aa0ac4b21f4aa15623952e0d1496f56218a6214b4265561f889a2a5ab0ec2d92341586e544890d210e546ab0cca8928b24cbab0bca8928b24b72b0ac597089a0d348ef56138c724e843438fa4a41f187c312920f151158465cf95d11741583e6a894071aa5583623d960b8b2e0d349f056099dc244a476f56079c56))))) (q (q (q (ReplayFast.packedGroup 6 0x5d7c8c1861f254d5d7e54b884113ba54bc83a8a22a3072a2c64a829318d60a2454796bb2b3a45ec8c1975f0b1a49f487983d90a765c74a9a934723aa2c0c7ee97c52da543ce6cf960f1a3232548c0975d222a337467c8d1124fe357c6b98ce519e63434a258d5d1ade531ca27917d22c252ac6e794cd21e6504c6fc95952d922a2c5478ee9152238ec54c855922d647248698fe11fbe33346ff8cd71c1a33bc7108d09224a46246ad8d6b2992533ca658df71c12387471a91871cc245bcbf6971729b635f47178805280a57a47158e292ada19c481d88850f1e60d2c17ca9114f24ce2c18ca9b0b1a2a1c965862d30464ac454b9831254e0ee41a696ef2ae2156450b85612e660e2ca94581b852616340eb81e702ca5cacb8c92b3150e276c4f09823077245aac0fc58d303e606c545581f8b1a079c0eb96f3152e607c1448a8f257e4b2cb89816d02c6507c26384cb115a10c4869982f1082176ca8057c9951a2014be45501aa0241ac859582f8a2243c4548982f14f24ce2b69d6d3151960bec179347048660a454657138c3e4cfcb89583595165b24a098ee91c762a64a6794cb1bee382470e8e35230e3984bf6916f29b65c5c7178d7d2c0e47942e49520b0371124c0d5833a57e0a4c1448a8f30662a2c0b28a870c5a2a44c189571169e55b2c19ca9115066092c18d2dd0fd21efac17c4f92371600e1529802a5972a1c31685d1259560b654c890d20ae0a4c1448a8f0c3e5d02c15d53b160654d27a2cf4515455a268c496892b3160a68f297c98f365f22b79c59f2de56096c128a90b04f38247028e1d1c3238d48ca58258f224682c11c62d304317d4a8e581fa7b2075c0f392bf0996606ca0f8a8b150e2d1431692cab03b059454354f78b3e53daa09d6bf28262a62c0dc21502be059c0f392acb0331b2c30f951cb02f592454d4ff19fe23f440f954a78986529c1128a90b02b2a444029570b02725c450f581195424d1c8d6580f952260364079570b017021c0fc5809a72a08848d05537954246b45979536b00b60142615015af924054aa95807a72a529cc02cb2f09915a1689180b52d0a1edac01c4e723715ec6bd88a8aafbb5f745445801a3aa13ec51257ff9ffa28a2bfec9f321a15fee9ec9345143d5dbe7e0843f2edd5fe62448469249d5fde2e685df25314a3670a96c125194656718919523265fb2bfacaa107a20abc8d657f395361634262910f264b126424b9324afe30f3c551578daf1a2a6c9e9950d221e0f0c8d9541da0365072bf7ca8d2742553aa9ed53d16ae540a7a0ca87229e5424aad804f1e822a8a824ca9b1512022c82457edaf2e5b24bf5ce5f296d575654689ef2baa500a888c59f22215fa69ec93451441447e07b911ea02f1edc80b862b21a15f9e8ca94b71cbe464ea6d91932d6238b2bf2d3950f061314bf1c44d15155f861a68f36afbf4e84aa957ddaa262b9497357db94625e92a86ca9b2a1a2c94a8857d993da239451257d795f61daabead3a12aad5f4e1e697d2a807500c54657d3878a490487190ceafa3510c9fc51a78dee469a967ca83259d5f3e365861d0cc944b68968a96a3bb11fc8ee57cd87720edc1d98a89153217d485f52019532210c90057cb95360d341c59510af93554483c95529fd73fac7f391b8af8f2a6c1a99510af8b43c486957c398a63144b5d9255151d5f06a248ee2af7f2a1c79f801921f95ef68c1975eaf77368412b8d9eab07005cac157b9868e2a6abdbcda10fea367aa58cd010e8233faa5bce61296e45b4a5857afaf5e3802bc9d79315195ed631090d0af6708ecb238a8caf170114007955caf5715a479b57adaf5a2a6cbd592392f155eb6bd68a9aaf63549c5a59520af5f21646ff57ad87460f0c88757ab9536433c91c83ad2a21594e37b862d0f6d5afeb5f9653150d52c675794b0af53333cb388cccaf4b5e9486a560f9aa2354cb0787a7151d5e9e3ce87bcaf4b4734bd1c7a30f795e862b184c6af3f199c5a48668a04b18e4812866caf3b54843e487beaf371c0c382935323c95e661469496af2f3ba493d9100af2b380442b8dfeaa8f242c43e9546af1f2a343cd9552a08b4114ab05639a1c23332bc8ca9b2f2258e430f89db291a1edab1cd1d7052258e42cc813d2f1d5e4e90a8a8eaf231664b1c82912f22278423d854eaf2358e41488a9b291a04f490987b6a84318dca10578f9512176ca1b92132bf3020c54386ed2bf15ddebbb9310af1b2a6c1be978b87923cdabc4ca8f0f364702bc3c56909895e1634a8a4124c15e0e9b68f36af03131cbbfc5610aa55df68f29520aef7276cbb95779876a4b9abbbc3b126c15dd61418a8ea8431914a1092ccaee725c44768a1eaee320144058a8d09ce2a829f3c46f27cd5dbe26284c308ea499abb5d76b2a395db60438a86aed75d549975769a5ca07dc7b896d8aecf287c89a89e12dfd5d96910951eaec71f5c5104ff79eea3fdaa7cc47929f15d869ec8501143d4be697c8a8aa2432a6445493d529e6422c41f90d0a30b14442368558a5874b0c2ac516b8a2211bc2ac5611900a518c54782890aa94d163c1844915155c5654d83c326314c269849510ae2f5c5cb8a9344ab335c54b8b9598ad5f5abcb08916aa5235abcb089290a20f441c8c2517da2fa44828bcd17d22f14a068be9280a2275844889559bac22566a9e4d6112791) (ReplayFast.packedGroup 6 0x44cc54658e5853645d423d93e50aae5c347ac85630876132ac71ce0529b6387c717546b93ca51ac9d058e1851e6102c6fc515050a155ac6eca9114ea4ce294fc8f1253d636e3c5883ca417119c9058552acd71b2c2a198532cd6626ab94c29f2e522a32c14ca8d212a60a2976c34525d96366c3488ed15362a5c2ce83b33121635e8e4851524c1635600b90d2b1a704f454d58d188de14642a9520994ee4822c67c8e50cd641e48ce58cd8cd6288c83c9754a9030a5414d94811519632e88c85fb254154e654796832a716326544954d22e65162c63d22122e563160d890d2b1872a6c1bf988eb18314442338552b17f2a6c1a68aa126da54a41bd90cf0a2662e4254953ab17b2a8424b83cf2a7614c492758bb9536563ca94834d11da2a5ac5cc513074a154ac5bc29f2ad962d6b0b97172cb53f1e5508fc70a2250eac59ca8f100a1e6ca0290cba19655cac58c91328b162be4d395b0b15b4e7c5438f7b3157452455a955ab153608c54358a78b2e4ecac52ca2d2bc1628eb968a98b1434464997589f8a860f64263589d95360d341c58597076e5442c4dd25b076e6062c4cc44d069a11ec267589788f65bbabf2c34d2fc9625692d89170aa5589e51387d32a5558768fd93952c39622ec3f988b2c4d478e55091c9151a518c4f792f72e92289c4db91e2b127158c550589186865442c47ca9b0b060f2498c588d8b2e4e928f7c9ef14f228929a3c2a7268e2a3440d8aa0a1b353bc86c530780a24c1c8f7588b858e47ec53c933930fe2a3c40d82a71519622693095550d12422c84087530eaa4cd49ea5887aa6a154c253910eace359c49f451e1858a4e548f0914cb10b0b149ca9883a34255b45aa9626b10347ec163956cb0ff47ec1639570af5b2a6c2c697acb0fb4ce4547587b93ee2882c3cd53d152d61de3159172b0eb4f5454b58738b9e18943365871870a543ac37c5fb2a3961b6ac685a315354b9604592e4b0d71b2c41e5869ab1e2a6ac33c3890bb62a5aa22c5ed2889619610c92e4b0c72a8490c8b5f2ac142f685d90bd2ac1496e92d83c1151161869d0866aace343c4b38585fa6b64fa4aa8585da4425472c2dc54f30b34464c2a5857a72a08448d05855a4b6046ca8e5853a4b661468e783b72a39613ec1f8a98b09b385cb608e14b09711e4b7f5849951e4254c23ca312dd561161c48a9ab08711f4521970cb0831214c1fc3b30a9d60f6ba58b152e1951ae5478a3328d560ee8e090d0b0734b648425837909e2a1a9e6c515279960a64fa91e6a19b43349ea503f8a26146c81f50b3a1864862835d175284543068ba8a8d151e55548609744aa0311e492652f58b3a4bd2c1ad0f3152d59d62428a98a3df014402991ef2cea2a2a81dd1bd0d962a6c544859d076e15528f7c05123de548ab8bca8924b65d02a1fc8e50c8219aab8dd5752a7613acb8d56dda4ce1314b7784332db93e7e8fd8f9e9f4b18e47d2552d87ca54b2a24d449287d445688a8cf8aebb445467b575baeb633da883d1072eb946068c0975ca3f71b548fd8a909edb15947b64fef80ee3fbaaf7c3c72bdd57367dc95cca88f3d9ca2355b58dc656d2a74d4e91511600ec018aa0b047608c5445819b0322a22c03c78b300d5e2ebc58a86afcb1e2cbf252cfa59e2a42b9ed73d15115c1e2ed9706a6870a4c9a15603ac062a6aaa3ca2f2a8d5d864f09760ad9308e45485601ac022a2a935d2bf24d557b695f95eca7a32a1c30e93d0a2df18bc4ef94eca02f414c82892bf13be405a9dfd40727f1460e5488a99122660b495f8247047a09245458a8d0c5e460c54d93bf02da058c55d916f2d92277c47594ecaa5b2a5c09b814707ce5b32b64ca91048e2a2c2ed85dd257e18bc9df816302da08f4546945b151e1654833884b22865b2423d821926e15b2654b83891522070c0d981a9036a434c21b92df247e0d3c9f781370532508abf6ca8f053614549fc516f8c5e2a4454c916f107e419c82f8a970f7219a48a287c92d2d45be317945b151e2a2c54885951532244c829905522de17ecbf695252d2e4e548a2847b27222a5c474971329da50b44f4825f0aad5fb631787b720c219a43e487bea2df18bca2d8a8f15162a442ca8a99122645bc54b91452d2e1bfc383942529e622bcbf687b90f9219b436196c912c654b2bf6ca9915165a5c37f8707284a53cc457906113ce19a433290272d9145be3178a8b1532244c8299055152223a4b89913d29da1b2436189e913ce5b2410c847b2846155c9ba825f115a07dca798765132a5a92b64ca8b15325a5c37f87072d914efe54385f5277d4f462e593d0ad935e6ca129544ad2f5a5c54557eba9b65faa9e8ca870bea4f42be2c5190aad43ce9ec896d228150964cc9424a3074afc31789e50f6d4efe42493beb05b60b431792bf13be1edac16d2bf305a18643df87a505122a3ac16d82d051e1b2c548528d9c32386c9468e16b0633bfc4ed8f092881606ea0f84c6b03f507c26558338abe4c62b63ce052d8d60b6c168289151d60b6147982d305e2a82c16d82d21a20a3c54d81d703ce2a6454898330b1a607cc0d8a8b276660c44ed8a7f226a5d7e8368a26b0632a6c54c98330b1a465c7558289151e607cc0d8a8b305e50240eb81e727663bfc14981cd19fe358c0f492bf1e1260c40b68163283e5bbc26384cb152e385445691ff2882)) (q (ReplayFast.packedGroup 6 0x4584a5494c5289e52fc87d8df92b2a465c64994232f7a0a6c66b916919de5104684968922016426a2d8a8f08f6086454587bf25ae5e743e4984124d2155c9ec952515324ae441894df07ce50a69b8825f2845642e54586eb32161efcbce879d0f924f64a78952529f21e1454c9353244217ec91593d49f7309241238a8b291e2a2430f85db11da19a2a6fca8725971bb4965554b951e1e6ca2c9260a50b0a4409e83b72425642e54587030ef25492a47c291291e2a6c09e83b7242548ae4ca89a72ef941ee79f801b21f9515623f9646acbb1a24547577d951653c4bbe548f848e2a2ca468a190f6d641eb288d08ad83383c7108e231c2a5b047044f4f9ade4a3ab76d33f2dd941261da9048ab5707f412e95169f03097c5478f811ff22a342b391570a5256e4ad582b905663d3c0dd93892c7a27ec8f3506b905641aab23c2192f31640e99f98c721a163be38f98eead9f5b3c123824932062a2c4b785db047a2a3458291a9282a591c543990724b6523c147965d1512187cba187b70f364afc3778a8f28aa5e7cc8688e3267e1344910907f20f62a6404384852456154c0f990ef0a2a4e5486a8aa12a4e26ac3e587c32ac1515654586410f924884a938a99272a431e04384852e715976a3596cf048e2a2cc83828f24b6484ca4687b6a91f496c54591a9150e5054c81896f0bb64484544828d2f22020ca35948f2cba545c90992e727d61edc3cd92bf151e431c550945513aa08643c891c3321544864878915267e4e84bcf548f94e62a8492d91a9150e5054146946b218e1a8c4879712b20f5b3c1239907291d431e5448083218d4ed607e936d219e5ace27291acacbb5974545526f81ee49ba863d2e72a2e4fac7ad80bb0f3652bc07e8a8eacbb597486396b2a91f2a24545828d291a1edca479213076e2a6ac83d6cf048e2a2c12491a9150e08f4546990312de176c582861f2e861edc54d879b257e2a3c14088ed2f3e19943e287c90f9a1b2ca939395285a44fc5509455320e2a648b993a113a24212c83c087090a07cab7fca3721a9431e9ca9526ad9f091c1248a8b0bb65b3c86388ed2f3d431e86389e1160a2a2414696ff048e0924c8190c7047a2c14b678a8d13c62794c838a8b0bb62a24a47828d276a5a5ca3793950f224794a1191752cce448433487bf30d21f2c54d9285076a2a84c3192412631448654491232685641e544808b051a4afcc3250c7848e092411e8b052d9e431c4ed89e1051e2a6cc83847b0a9d641e14789e11516176c1db8a890c3e19b481d9907043250b2c83ca891516176c30f866d0d861b24bcf8a9912de2a348ba99070e061c1c37f8705284a448495f86ef2f36632c9ea512195121b0c47488e30c3e2a64454946f28b64a24547829b15424484a228877123a26c497588652a954486890954ca18f091c124823d160a5b3c863925b1516176c54694df0f6a19b433491fb30d254441a38a9aa9bf496c4f08a8b0bb651bcc868a89051a523c04594df223964362ed979f1536238cc86933ea18f2a2c2ed90c7151223b4bcf50c79532496c54585db151a0a34a4792132bf219b433486a330d24b9ca8b93191eb6431c7dc890b148a292c99f946f0dda2a1c05d9429295e2a84a2a9386a18f496c14689e108f6153ab67c9e1047a2a3458286412d9e1f5c3e487d1218e496c8329755274241fc83d986332122a6448598d725856426863925b048e2a2cc848a89051a5b3c4b785db047a2a34a3591d124261c7cbce50c7848e2a2cc848a892f220a34b6789e1047a2a3458289db218e5bfe24296fea18f2a2454587070dfe2a64a129903051a1f443e4863b0c722784a4693b5272a1e443ca990b218e5e6ca0c9392a18f2a6431c90a313ce54c49d0887f10ee4f6aa0cc7070dfe2a64a12870323ca5e6ca0c90c727a9506623d94192e1a550a863d0c725b226b48618aa1154a0a6c803956aa8d704f454d590984326422c87c6350c822784832990d274164261238a8b1536187cb67823d151a18e431a864113c2640c4b785db160a6424364990f28d66384c8892b5a4422a62a35c6cb0c3e1f443e487d715162794a35979d27420a0438f942d05362a8495a8a732109644654586ff0e0e25bcc70828f153222a4a12979b24024f5454391192f3a11ec8e5590f951625bc377979cb21b243c91098e1153164261238a8b0492187c99656cf847a2a34124863b0c7218d432089e1048e640c545896f0bb62c14a939521272a1e443bf92bf0dc61bbc3da96cf22ea642c5448a9b13b6638454c828f2442508ca16913d2a3a557cb8991192bda5114b6b908d211607f423e848332122a3ab67c2471516176c4b795210f6208f4b67590b851a523ca115909836e471487790d5135a550ac83d5210f62554a8e8c28f048e640c545896f28ba2a1c04391d1257e6192c82c61f0f964872c81ca8b12de1e1c37591d0b203473cc4d58ff9086579ac7ec5cd2f9d63ee233847321a561be544891730dd63e672d91d71cb163de54897712ad963d6476913cb1e72a8423d82192572131c9f0843d25aa4714ab091752afd5dfebbf84ccb1e3610454c58ef8f921ee2c76d6f3152d59663c8883caceb17d4b3a57d5951a27dc82b90512fa95916b22965921a148465449123242163ae11d89f7151962c6544951d31624b72c74d51d20ca5daac73c239048e) (q (ReplayFast.packedGroup 6 0x2a2a81dc9e111da639c5458a9b076e2a2489e861f284640ec996547788f6132c95c96cf153651dc4f09129048a2a2c4b888ed212d5826b6788e12c1e2a349ee89711ac635ec71d8a991dd23bfca0989ef144e29e4835942304c23684b0491072ade5c848ff879f23ce1bbc92f87b8ac135d6c8769608a3c72b7c8e4851504be478ca115129a57211ec2658a9b28ee2784b788e1506a23aac7c48a992e7e3ba47848d192d9e30e44769129151a4f8cacd909712e22a2c9799301151231ac88c920f22f6523c55091ef2cd6154c12f942d0cca46eca1f886932064884aa4908b2a3559ae1f383d91d3e59aaa47c47b09964ae44f091292de238541a88f891dd23c2428a927d0aa60f9cb355097a41a288c55091d50a2a0a6ca9b83d90aa559aeb6789e111da2a349fd8d7b1c762a640d481b32ca23bfca09960f1ac659aca11917505360a641308aa11546368490689ef12e225945458ce702ca010c92e818523e6333c9a790d52e42441ab35c61f0d9659ac9968a8aa2535b3c4768b0104722a2c4b898f52ee64834511942315424754932851507b254daa3bc1ad08f65b3ca50926925ea155cb8683e71512097ca1191e3207651dc54682391516187c996547791da2a8453c847b28ee4bdc4f79463225244cc0f989b724da25c47fe80212ab258048f951e3954229e4122823b15162a348f192f713de518c4ee89b7212e46ac86a522baf2e5102b67c28f048e0924582823d151a5b3c915948f15322a2ca2a88ed0bb651acc8487bf0cd21f24b5193952f396426891861f0c4a5cf4543548f848e48ac545948d047a2a34915948f151e1e6cc8487beaf2345d44029422b2131894543861f224651acc84808325cd64261db8a9aa0cb291cb86548fa45651aca4791230c3e1894543808325ce0edc54d548f848e092411e8b05291e48ac8328a8d3212278454585db2f2251aca3387bf28de41844f2906713ce19a4332984b2efa1f343e487c520765a8c9ca942305365bb4a98984321764f1ab76d0c9218a4f1aa37d22b28de0edc54d546fad9e0864124823d151a091c54585db28de5bb4a338b05291e48acc8489e12f2251ac93489e32efa264443e847b0ab6145455095472816537c890979d2d124bc2aa3d0eb28d603d407f954724822a6c8d990dca0cb2a34a37990913c22a2c2ed946b24b6419490987bf2dda1e6c4859269151d6426545946b3212484c1db8a9ab21352343db522ba91e5b3c1238a8b0492176c11e8a8d160a2a2430f9467153648aca7387b723521bbc5438a890c3e50543db821932122a64c87990324421eec3cd8a8f257e11ec95093e5319606b4b6c91d728fe5474c0c9087211a50b49c09175227e5aac86a90bb3215643e82890572dd948ae124824715162a2411e8a8d0c3e519cb678b05043248acc8792bf25424afc9f2847b0dda2a1c3d886ef043227845448a9b0c3e446481298432182153c2ab937b30aa626ca16917531ca097c5508f591f823e02812d11927ca11ec5448a9b0432642454c89e10c3e2a34812854f2e1a155c92d985531364f5436486c3285a5e6c8ba98e504be4dac5508a8f2aaa27ecb1e5025a2322a645448a9b0c3e176c54689e514aa51fca8e981927aa4094364942d21165e6c8ba97dea18327943768a870f621bbc4f08a890c3e2a3423e8a51308657b4b9c951d3032021ca168a9922ea43044c8829b23ce43544fd8aa0b21f091c1248b05047a2a34b67948f043248ac544990f1516176c30f946721425df485d89e1308611f4a2d8a8f0f7e2a6c529979d294249a42ab8a991542537c9b881ad04be5b641f394230d96203c33687cd278d643e1248b05048e2a2c11e8a8d15125b3ca4782192456187c2ed979d15120864545946f321e11ec30f94671532537cc8698cb2d135a249b85183843211ecb6d92b8b21b2a64a378a890c3e2a2c2ed990b2a3a55349ea91d711562294361900f27b654849ec92b8b21f278454d990f32195a2610c847b0c3e516c54781ad2db206dc5458a9929be278454d85db02da471421884cb092a5a248c189e3148e5894bbe5183a4d25c341f39476ad13086430f85db2d125bb4b89903b2305642e54c954d27aa53cc845883f2dd948ae4f08a8b15122a6c30f94670bb61bac890945b28de61045478a9924d217ec915925b30a655349ea86c321165bb499f90510cd218ecc85512195161baca37861f28ce176c4f189e522425df4b7689932f3a2a642fd8fb990fa4f52bceca9b29f24f64285979d29c247ec336548fad9e091c124823d160a523c7dc828f1512187c54585db151a0864c6496890c6a1e7c33691fb20d6554cc82938aad132a6c30f85db2dda4cfc82889e52286631c8d48a99150e64260439908b19308645458a8d1512187c54d890f1432450c3db87bb0f362a3cc64951d303247c4a1658c9a57e446495054678dc6519abadcee1269e296452e91aab21311fc1a397689f730a3c1238a8b291e2a2454d861f2d9e176c11e8a8d160a3ee432086350c7218ec10c990b08f6642495f86ed2bda4f940f98a87010e2a64910951d2a9a60648fd86552eb62a3ca2c89df31915d6e23d8b052846097c2838556b2132a2c2ed8a890c3e2a6c32086350c7218ec10c990b3211441ec7c910719b633cc686944b1aba35bc94794cf1ba2532c6fb975b1a2649fc6af8d732502) (ReplayFast.packedGroup 6 0x5e667b090ceae6f1e6cba1519f8432467ab25d64b150d467e9658a97233e2a2c879973705aa29e44198a8315425bbc28a834d0ac22a3c8878f37076e0e2cbcc5737a5962a5c8cf8a8b21e65cdca11942d15be04f454494e70c3e5d14bcc8a8f0a2a14645508a77228a4504b06834d241a10f4a7e91c72b1e23ac86991c522323dcca94957f24b60ebcb41951aaf332a2430f87bb25621edc3cd87a5150e57b4bcc8a8d2e72021c997823d153263349105745ae6e508c09e8a8915be187ca1692cb152e467c54590f3270a0f841ed854f0a0e5d1454792b10f6e2a1caf69799200662c499798cd92262394c665745a70a5cdca1183db0a9e04f4544861f25962a5c8cf8a8b0a2a2a8453b91412c1a10f4ba292a6ae6f4b2c54b919f151643cc8e482bf22ea2c04b9b8aa116c629dcba491452dde0d349068ff31f0a563ca7095111e6e0edc1d78f6d1512099c12f825904c6539c54b960d228210f4ba28a99069a2a848e4942903f62a1c80b97d331e621349e85745a57e1bac8e3573796022a348ba82bf23924b2c54b85150aca2a3cafb879b076e2a2489f97370c5e1ef4aaa8a872e8a1bac37793710e0e58f28cfcaf3047258545468a7715062a8428a8a8f2e622a248cf83b728461594afb5385a5962a5c29c9385149e29f410c96ef14fe29c492e8a9b1542158ca1697992c2a2a2abccd5ed257e1bacbcc81f3241e54729c2c2190a724b2c54b9385237e409c1238a8b23925b9c54494970f6e4a1454d56e7a63a539ca3992bf0dda07ccbb68a98a04f287c8ce896d151608e454689ef1542145454797310f362a243dd9285153546fe9658a97270a46fc50f93d922822a6a8dfd2cb152e451454d567dab965bf29f7c1b303524fbc8e2547b8f9a19aa92ed79304324972bc9cb0123e25e4a92ed25d263a2a2288ec79b0f7561960439864a64f2a2405a9326a5974b2c54796cf11da086488e947b151a2c0411c8a8b26ca5dcc4189423227a2a6aa3dc79b0f7944769658a8f223a2a2c11c8a8d2e622a243cd96cf11da4fec10c91c928f6448c31286170c562a1cb3e8a2313ee434454d813d076e5e448df9514acfb2a245478a8d0f362a2c8e4896525e65bacbc8813d153554fe433953ea8f74b2c547911d151608e4546879b0f75447610c91c92d9e23b49658a8f12e2176c9068aa10a264474a3d952704722a34b98948d151151eeb67977311da25c454d913d241a2a84418942316022a343cd947b0f764a14544511dad9e23b44b88a9b227a1bb45438a23241a1bbc37185db216e435485b8a8f223a2a2430f87bb0f361e94546823b0cca19a4361900120f2457c5018a052b8257143238235259a1c5487390430e8659f288ed0b7151e020c1db92850f761e6c3d28a8d047644743329027200241e48af8a03140a5704ae28647046a033c38a95cb20861d0cb73547b91da187c89f87bb28461e6c89e947aa4bb29fc54d917d827a508a8cace1d1c0a38d470c912723294b2e96596cf11da1454550920d27b208644b58971151608e45468a9b29f22a648f7931d151204f4a11826322f94c7630f87b6a2fb2a241db95172a2a44648918ab925914b2eb6792cb11da1454550920d043225ac4b88a8b04722a344f78a9b2dd229c48f792bf22fa50549ec896b29f22a644ad91cd132a1bdc54386e7257e14545508a8d13de259498e847b0eb6132c96a954310fa220c43c925d03fe097ca11942d027a2a2430f943f3205497654688ed0106483c544990320a21904c87943f0bae171c2ef886723f61b0c92e953f20d62a943889644a2fb45f49f252cb848a2a2cb6789710a2a2a84476920ca0670edc094503b8f3e1eeaa3bc9e113b6155a8bec47b1a325b3c8be947715322a6c81d89e12066091456f823b25962a2c6728a89313e4e948f184caa0672a1c23d88ed0b9a40cc544813d076e4e9412f826f284654548de9756a0672a1c2e696cf11da40ec4f088430bea1874be78665206650b414d825f1542154c9b3920d2e7e5f347fe503b950e155c97a825f15124b2c47685cd0c3a5f3ca168664a5972a1c12292cb151551de0d6847b28ee2a6c1a394f91f965a72a3bd841153545f68be808723060d1c54d517d9a3259448be847b1dd23c248cb96cf1dfe504c54c8e3b28ee4f6481d824515be08ec5458ce519262a346bd8d6323024f74b0791612eba336c6888cf324fe34346af944b1ae63574a548d6f298a4a3ca6094bf313e27844ee924b2942155cb86925b154245a412f826f04e2478c4f7944128462a6c6288da11dbe625c263910128c64bdc53c92f52b3a533c70a91d707b25d245108c6b1d5645ec87d8e9f11c25ef46fc8cd72b2a33bc68491891ab635aca6b94bd21f237dcb6091251fbe53f488c90bb23ce1ecc3d894e9105e53aa85dd0bb2dda4e0a7efd8f921de3f7c86a8dff2e4238247198e1d230e38bcbf5589f951a4f6423d96cf313e425c54d589fa942155c550825f13de508c53c8a26a12f2a349ec81ad2ca211ec78496cf1f964714b4e84331fb63f7484b8e151d56627c55089ef144e29e4a11825f04ba154cc468c5107b22a24635959d1d3e45ecb04589f8a2a0a6c2be989f0aa540ee9ec81ad08f65b3c476903b241a2a6c550909724f2528281dc8ed27b206b423d89e1294249a42ab8aa104be40ec53c8a9b28460f9cb4e843f227a)))) (q (q (ReplayFast.packedGroup 6 0x4966a8580ed31f1428689186250c3e5fbc149939329f64afc2c0990b0a2a2a44543847308ce57c45468a7f2d5652648fd988b021a603c981957d1ef24282a4cc07700fa145454583b70b025454a4c80ed01ea46cc7f7955909fa010c0108aa324b21264154936d0af95aae2c0990b0a2a0edc548934b2a164b9cb55980f01da03e409d988b154612649c054fb93b61ef29c9c293076e2a449c98a7f2db14e4e3d98293076e5fbc2c08625150e187c315861722462a2c9c98a8f0f362a3410a990b08f6132cc028083242605940ff849906a2542c09996012ad73d1c82057dfa55658029c9ca8b0b022a445438515272629fcbef956b29f61514b789805152e5ba404197eba3aa0edc548934b25ce55c41f08a6130215f7e54887ed01064d2cab854fb8a2a53ec1db85810ab62a4453f94072fbe2a34bf5911930ea622c0869302b0eb2a4453f89a9076e57d4a8a8a2513ee434448595e1274e4224c3a57eb88ce11cc54583b70b022a44543934b25ce603cab8988b27021f1c9fc92ab2dd25fac54b57df8a2a2a1c15293ed26063d1c076808308ce11cc54583b70b022a44543934b25ce55c409d97df2556582426284eb07c215f2befca8b26b6642c54395972ab22a5c02196e91546475453084992fbd4e4e2839392aad7078c9a59808a72714541db858108f6156ac7cd50b2d5603e45515191a32263e2c52d8a521a15e3e37c83b730924d5c8e695f529c95f2654887bd0df22a3c3158617151a2014c2491cd2f9228ccaaa87512ada193485bd38b216e5e3abe4d7c921a1506651995e0a45748aca045455a99e532ea659454a3bb0d1c8ee51799a0258f467f5071952e38548389178a32b2a5c70a9795232951feb00805128fd45e670e9178afe30f44bf851d1896254eac82c3d723595aae54596ab150d46268c49466abb32a3c40295d8aefb444c8bb57a38dc65e8abe4ca8d2f9248543cd902f2efa4352aa9d77d21a1538e24c94e2aefb2a34402977cb193307c3228c209e5b3cb4266590d8932139c15697dea88f03bca2350a1a876138c86957df9e5a1312812d369255947d68fa8389204a5bca9b5d0f72f393e069b893691ff23ffac72c4b130ab1584a9450c1a1124f52b55c0432d5540962b084a72a51607e0f6981ea73b11249a2939cb217125c1a084c49e5b0f84aba4f638932125c5438083043a507ca858f6101e63d8c7969148ad57574c7989148a70313141f0953aa8ff015cae88a97267e199aa85d50b26214bc68e292f102c64e7aa85cae92a155b6630f9123241e3e1497352f1a38a434c23581f69f533ea46285689a4524624a338d6b29ae530ca659455296e5e7487b9121a97a53446cf92952ca2502ea599450b15762ac543554782da07cac21d6ef09962a5c2189772afdf0a4cbf7577d951a4e844ff938aa0cf2a5c33390772a79464e87a8e1f251a38bc8c98e2d2cd646448b698f91d5e51347569448a0c3479439d546faa120ba49b65449a89249ecbe05161a1a24e84bde54afaa2a526407a94aead5f4e543c881fd02ca2a2abdec9fd2715565e5458a8700ae45247bd9328a827504cacb56b9a8265ae2946d41325196316c6297bcac1f583cc6296aea52363149485177b18a45daa5fd413297d43d6a0990f4a9b3504ca6c54b5b18a583ca5a5451ac1e5142940d2812c1e45828b3d60f2502459aa33d60f1ab55e76a098df4b1f363e472e5115a22a34428c0d18119b95a8e88a8d12b213583c6ae546bac1e357aa2ad4131bed5526a098df8acd763e472f548fb1f23982883d18119b549be4f087bcacbb2a3c7dd91c909a65974ab4868924dd44a61378a8ea75738747028e35275558260b0816b21a559764f085310f7a1bbc2a7946d09a246da7d4cc531f52597284bc4d108820bac241816d24d95fbebf78a91153604f41db9212a62f2a1c7b09316afdf2a6c94286252246483c543934b2fdd5fae5458a8700ae45247bd90d329463facaac57ef9506468423d92fea7d355649f497eea177010cae953b5954203d49da5777aeee4b9a87ccc1f22255f362699361151e4ce4ab8977123594c4e98990cea013402454557578aaa3f442a951e389a2155ac71d11922914cd61de9334ab334afc3de54b7b1f2383c7058e231c66461c89394b72b32397cc2698e2b13f16049235487a90e2a2ab73d08521a1409e56d9576aebb0ed454d5639ac72333a8bcce0527573864bf3d8f91c625f9a9e9ca8f01ea4c0a9d6d3ad27a64eaa9d6c3c927594eee9f1970f1519446e88d8a8cad5b5ab454b5281a22a4a049dd8a8f22f252c468c53bba22a59449405115a302445466d93bb151a5d74b028ce4a777460488a8cdb2eba5afe9ee8ce6a827504c54b96bf27762a62940cd11250146fe37c925d93ba1eda849ca9b0b064db4afb5099a132424c54591e52d2d63ce39795d12c013db6540879123453e1609e8a910f06468a7f9c583248d633619e834915455d160f981f71ee25a72bffc8ed2ffd602e95f980b010e2be48e55181a302631664a91fb1925565ec7c8e171c1e388454b960f1ac6565cacc8df51c6643dc8c394bd296e535c72f8d6b29b6356c71791891c3a34247048d0119fe3ca4c6257098dd6481ab5cd8f92c1e358c684918d1aba35bc94794cf299637dcacc8df521ee52f4a5994d723165ae28cfd19f15354eee9dd9709150d) (ReplayFast.packedGroup 6 0x5b642cb85532392492c9078625150e187c315861722462a5c2ed897111da54f451190b520ea434480293650f5e1bbca36963d010655a4344950aaa8f4e543c19546a00b41d485a97a315224e4c37587832e1255b439d8a8d22be57ac0c0900528671c54ae08a02b1ef433c9b6837b2a513d0614996d90b2e2a4453c83b71e8211ec2a9854f28c663dc546539381064bf2c7bca8b0c4a2a1c0b28aa131ee5fbc2cb939315160edc3128a870c3e448c0419213042a07fca85813b02665cacb0094332ad563debf7859727262a2c1db8625150e448c0b58fd50106484c10a81ff027604cc26584991e85410671190f4b13b04e4c4e57a7a1aa4734bd358af8df262ba7a0ca8b2fde165cb6c83b7152229e455082933182187c3128a87224611ec2a9854f272646f4ab693952e56132c261960909320d447a090d30106484ca8581ff026656fc7a3904122913d0654583b70c3e189454391231faa020c909950b02663d029c9c49706821332946ca8721fa3cfc0088015154543d687a8e1f251a3eee71a8fbaa0f741ec5435625a1a22654b1255c3951a570c868527b952e5b04774927b2202382ca5b919527253eee89397e6a1775fbc2cb83b72db22a443128a870c3e18ac30b91232176020c14993a508f6484c9a5950b0a9e4bf4901813b02663eec2688a8b31ee2a3cb2e879b0f4e2a347c1935116aa5dc45508f2d204a3dfc24b941f1f5a4e7a7c1ca8d0b2e0a4c9d28fbb076e11ec2a791c9010655b49ca939126d2482caa396211f063fdc7a392432cca455c55195b92e0a0ae415a9576b1ef2a4428a826f15424e44c21cb552ad942eebf78597076e5b645488625150e187c891829321761bac3c1920f2ada4d445aa984315422a3cc6098f7100a2a348fa84d124de1e9c04193a508f6484ca85903f027604ccc858f2d042a083c0ed81cb092e499cadf914b2af64384a92590b88f6134c2688a8d1542165cc85981f03fe5884c868fad9fee3d1c7d69705154547d62cb847b0a9d483e891920f2695610e2cb83b72db22a4430f912326a22d545508515241e1554a8584d3276942ee14983b7217647ec90950bb9516085489186250c2e18ac30f97ef2db20a4c85d9843152247d44f095f1151a1e6c40292072ada1d44aaa9573211a4e84508938aa3eb0edc2cb9843152215548e495f1151a2014af4956d0ea229e42aa8aa123ea2a5c54688050f362a1cc449553315e5baac21c597076e2a44c2193952ada202c4028aa1151a14547f984a93005610e5458597076e2a4454394f92416610c4f084d109a657c4546879b100a4854ab6875f0ea21d74b6a8aa10a2a63747f956d5a2c228ec401908b21025b52c6ecaa131ba04ec09998f907c2129c27a9534b0870edc2cb9268a1770a4cb6c8a9114f22a3c5508515311963e65458a8732161314955849931f2426c7f790bab1bb2a84b21837d09ca0f241fc84a72a695f8ea4d8f792af95b569ea93832a8a2a5c8eb96d4a2c345845465393aade4342b6ac38900ae5b52b6cca9b2db22a449c98aa114ea5fbc3128a870c3e448c1db85972fc6020c149847b24264d2ca8592fd2c3a63745459371151e09bca7e855b1fb62784c2156d995362a449c98aa114ea5fbc3128a870c3e448c1db859705265b64041847b24264d2ca8592fd027604ccb0e935731ba603c545937103e65bc426584c326a22a3c5468f471f0609a4137816d152e0d041f092f10ab63fdcbbd8aa32f9a13c40659576adb32a449c98aa114ea18ac30b96d913b65f64c5256d995220edc9c98aa114ea0a4cb6c8293076e2a449c98aa114ea187c3158617224657c4546980f101e47ec3269515278a2a3cbc4879b2f7a43429e2c3b7278a2a5c5468aa101fa03d48d990dd2482276c4f795d5240a486486197fe9eef43b4869539395364e4cbf78a910c4a2a1c89183b701060a4c909934b1eee29fcb0e4f7795221604bf18293010611ec97e8a8b076e07cc9b893691f9e507cb4e989707c22a5c53f977b2ae23e049a8855b09e615f2bf1d3d9273a44d453f934911da3e14bf18a96a7274e4c54d4f759eea3ddc9fc5393afde16045488625150e0edc9c9829308f6484caa38a7f2c39551e041954720494bf610a92fca7270edc5488293272629fcb6c5393951608545488625150e4e4cbe489db2b3229fca7d8a8f05265fbc2c0861f0c56185c891978f2de2601454b96e928fe020cbf5547f95162a448e491bd2bc260548688a8d20f251fabc7c58132162a4454589db2b3229fc54785392f1e47ec09d8133234a622cc6e981527022a3424c960100ae010c54b909b154623b4a8580fb0f7a539437c87512fb655a2bc7ca7f13b62a3c1db95f525ce3ceca8a8a2500fa5e3c546880513ee60eabc7ca7f13b60edcafa8a2523aa14e45459599151e1604b0080430f7a5e3c9a8880b28625fcabe4d4fb27260a4c54783b71522187c3158617224657c454688052f9260549ab864d2a2a4e2c8e089f721a15f26af88a4d2f9153ee54582150a2a0a4cbf785811522187c89194fb13b629fc23d96f1300a2a5cb74920f2fd553eebf7858132164e4c1498a910c4a2a1c30f912329f64afc92c847308ce4284af88a7f151a5aacc0a91fb293149662c0990b0a2a2a2c1db8a870ab6132cc0284d109a6122424c835124b252bc0998fef2e4e426aa57c3b7295d)) (q (ReplayFast.packedGroup 6 0x2394b885179951e367c8bc94bd21ed63167f69564ad3f496cb4f517bab3a45ecc628cd722fe33348bb823521f13d26b9094b6a73b444c9ce53a59322268c86a57a585ce5e929edd3db2a415cf614380f9036655faa89d515158e544abaec16d1e69502e8bb940aadf7014cb7d5293999e59c46665503a2f66312a97d52f1676540abbed77d25255d9e68491891ad54bfe04192fead8b1464b6256af81065abab81ca91101e55c2820c9ef2dd14dfe550937f2ac628b44fe90d0a0c30edc54d58ff9532186cc7f4fc7a80e1ef2ac1c22d2b054e768bb939c9f7f3efc7e353139faa135c989571595360e9cb8a50cda19a1daaa78d4f120c14e76a69940ba526502c94a4f81ad76444ab20d24f2cd715842ac54dba9b659aa9b9d17725254a163128a87250a2a64042861f22464dccb208f8115354dce3128a87250a2a64042861f22462a449b98aa114f24e74149848520824d0a9ced2851532448c312861f273a4dcc5508a9114f20ef4543808508f25c0c54b88ed05264b9cb0e8a9b08f2165ca7c93d92ecd4dce9ce8625150e4a1454c80850c3e448c9b982932eba46849ca83bd2e7a4e942c084792e06492c54b88ed143e4f64a7c8a9aa66b2a6404283b525dd4dce548939d0c4a2a1c9428a99010a187c8918a7f150629e454d83bd0b020d1c23c937325f64ccc178829324965d74b9e93353096154c7b3813902763d248aa95b704aa62f4c4297a0b17b09342c08a87249e62f424c926725562a8cadf920ea74b2a44541961d304a4b3c9d28a8aa73b4a1454c939d05261644283984aa8572a2c375942aa73b189454392851532021430f912305264e74bd18f8115354efe9df8a8eaf4729f454380852f465d74c1292cf274a2a2abaed1fb2eb94e761498625150e4a1454c80850c3e448c9ce8a9b1f0304f4bbc539d950e2a640428a9114fe5e8c543808515224e7454d57a395225874baed75d25cd484e6be87d91af561f69ca879128455ace55085152d65483e0219148af4b0e1ca8757698aa22ccc2a95703ae062a629cec59329f20d1c23c939d05265da29d2c29302ca5272820d2ff2349498e9318a90ab9b34040d88cfea6774cecae6526394ea498abced8672e0d4a169428a9aa1ef52cc87b94512f3a4a5470594d320813d8e7d09508afdf3f54a845687ad0e5e7285dd57d1ef24c0a942d2852176165c54d50bba1762a6ab6cd395234142ee85d96d9152218945439123076e5fbc55082931ec64e94041847b26964e4c2a79339151627847e58a8f2f4a63448698fff08665dcc54b53a59ec60a4c54893a515161e0c90791a0a74b2a4485d939d1ec60a4c1db93d9089a2a5c4768a1f08f6492a7b1d7ef154229e454857efadb22a443128a8722460a4cbf78f6301064e949a5851530f93d8ebf78a7915215fbe1498a91076e5fbc7b1921315161e0c90791a0a4272a4485d939d27b2113454b88ed143e11ec92557efadb25fbc1db829331822a4485d8625150e187c8918083274a11ec909934b2a1614549c9854f151e2a2c4f08fcb2f463e04b2e953d0866434c0b198acacbb5b6423d854f217618ac30b965d0f5e474a7c0c47b27262a2c28a8a8f026604ec09c8083076e4f649ca877d27223e049b491cb2e8a3d1c8699267242a0d341a083e121de3f845468a972e3a62ec15685db14462a8c833952121ae50cc8af4f63a32e5024b6c97ef076e0a4cc60927d152242ec9ec8f091b9e187c6368625150e448c9ce8eff28823aacbcb8f6326a2208c7f79625151e367ca5888051012201c88a8a8d1afa58245458ce52012193c32e85d50b8a176c6108c392c0e2a5c70b959b087a10cc8bd963921a66314883907b19ae33cc8868cef1a1a45dc684918f25264634a35990922ce35d4a5d94a929b2513ca6695492b2a5ae471d808302c65bf2b04d6d921760edc14998c10c4a2a1c8918af5086a10fcb0490d308f6020c0ff8f7b033e4522b12d3d91fe61454252962524653fbe9ec865b11da587c8044f6395220a4c1db96d91ec646f423d85529ec72a4485d939d2db20edc14998c127b2187c3128a870c56185c891956d272a1e0c545844d086a10fcb048a9721a623b47b18fef08f6154c8e480830eae484c0ff950b2ace04e47bd868922924344ae890669fdf0edcc60843f086a434cb0493d91fe61454252923323aa46e4a9a82ab04c20aa412d8265079e542c7f7909b001e55ea7b1c3b724ca2a3ab12d1d5237142ee85d8a9aaf4b058c0d6939ea25343dcbce8e0b21e9551ebce90f7297a535c6b598afa8ce462cb2894b2afc72a3c9b097e2a1775b6454897ef0c4a2a1c30f9123076e165c85d847b315e0a4c2a991bd23422a449ca87832a8e4dc45508083267244a4a8558af88f642ec2cb83b72db22a4430f8625150e448c54598af0526154c8de933930122a3c041816503fe09bca8558af951611ec85d97ef0b2e0edcb6c8a910c4a2a1c31586171542639454782933182154c2a79393239246f44f091a1302a6024546972b2de2132cb048a97093663ccb0080512be25ba447698af29ca199c90b97a520f25892c72c3b705163fca7a0ca8d0f36500a85dd7ef0b2e0edcb6c8a910c4a2a1c30f9123217629e455082931e82483c23d85532492551cab6935128c654f41a696f1099a5dfcc72855d2bee0e040998f63317d54f65478a91076e) (q (ReplayFast.packedGroup 6 0x4aac5479399280e590c98186cb26a247c4ab852ab93b64a143dd92110f361e9c5188a8d14ae4aaca4e960115325744485891132154aae546939504224784109922d255646e479d95132fea3e3c99d4f5f95366224a928a970a920d34a884fd1aec22894bc9d601321a2a329f5c79b302a1eec34e93eaa66b2a6cc449525152e276c23e934315164a148d487b70f762a1c8189335274a4d24a72534388fa276cadc899b131a2a6494296f90f6e1eec818923aae1711f44ed94e5274a2a64b8593432d7a2a1a908d2112dbd4c2ec2b949eb113276c53f8a7115222a8414682192c9a0a6cc44930b20d62c04bc98a8f15163f4454692bf0dda1bbc3cd8a871ebe020c5188f5903f95496149952523ea6224bbd8a8aa617622454589db0432591cbc99422b113276c1089423047247c45468a8f250a4472937c79b0f7547d68fa977b151547d64ed91f50a922a6cb74952524de2a64c44958f26165d8411c920131fd62269378a992a4a276c8fa85492dd208e4c449201951a245c942921d30ee4d8c52b8a2f321949bea92821113b649bc54d51f5a3ea5dec54551f588fa54944ed821115363dac54c899126c53daebbc808b256607caa92c9db2dd2152454d95251ed6563c98591f52ec2604c545926f15324804c7fca9913b64fac973911901062a1c42195cf29e6475c8ef55cf950e210cae74f6baa4a14d42a489db2dd23dac54598132a2241b48eb96f7153263fc973891714ae1514b8294970f6e1a94860925eae0b4754548939523c212c4b82914cb1ff020ca0d98fe9ed754942a48a9b13b65ba47b5910d31132a644ed93eb25ce44640418a872f8e210ca7995cf9222242c94285cd23b24fdcae7590d93ee607e3cf90d09ed70854937552595222a6ca92977b15154dde5458971272a083c9bb91a125ce04a4958869d1ed64a9c7a181f4a2a33f547d09150a6ef4e545458083038e2a1ca369376aa4b549454c899126c5549623e89db2ef2022c959821503e5480648b854527265cfc9008a86b217434483c8668b1ff446404195f931fe2a1a886c54527264434543526fa5ca4accbbc51f5ab1e604c10a8a8aa6c7276c94288ed243a1edc9b19134ae0b297c8dc55b9842a4042b37ca990bf259ba8abc8052ad9599653a8aa0a48724443139172a21b5f1c886523594ea48d2a43ca8b12de521a7d6c347248a15849275657acae45a27d5ca972d82449470a8e0b296e38747d58e3520e14da653c9040a297495c54c58c7a4ce493c233943cb20743443109902b0130edc5479217100a55cc88f86910d2e19dca2c9809318e53e454c52e995064ba2c7bd8f715354e7e2ed85cb152e2a1c041939f22963dec9339368af9f574402b97ce9eff3d6c0945689a99a5a229ded3bd151540969318aa09e5b46847c1d1bd0ab5465e8ea9771144148ae9159196a81350248cb5169a2d2465aab5d8ab1ef649faaddc95d2b754d96be98f36a8fb26ac4d7947ca467131491984c2a00b23b44b89132a9c7083c0d494e2a7df07cc0fe8fd327dd42d6a5193bda7e24ef2c5fc4cd15fa131284dc80528f148ce23b9266adfb0ed40458128a21b2a6448b9200a3fb275c8fe5609839e070cb4e562591da2a5ab68c4332da13dde7bb963caf9f5f3c5435401b0262a5a8cbd1970b3650027f7cd0d2d45457e66b9180a7573834a6794bd1c42532c9b591251c124eaaa19c3ab0a2615527b2cf65315559de54690952ced419e4ca89a723c93f86a1d8fa72fc54da686984330999474e8979576a8e311ecb8694a128e22a82c56d1ad1fc654ea93ac3ab24e964263c191a09e571e448d0522ba4562a82b54ca8b2d523caa93fd26724fe434aa35d6f3153549fe21984c4a31f47149cf56fbadf62a1ab51d6a3231d445688a927eaa935a8c93f5181a30233d28bfd18119e5441e8838cf2a2ef45dc8bf50fba1f655228c7d18f28d549fe93f946aa31b4634c84544ba896642288fca89223e5452a3ed47d1515467e2cd919eae375c6c5505223a4462a429d6d3ad1535626610a9898b18f4144c6357a3af462a42a3cd47915215de6bbc8a88ad5f1e2cb57553d868e2a6ac87d059321d61de4749876b1831604c6052118c324842c14d08f3051637e2c298deb11b0a4cc465849a1226122b17d1fb2c5d58d68fd9634a54f4afc9535317a3f6052a912c9e124494f0631393c0aebb11dcbae573dae7a2a3aa89d51315116276c4e8a9aaa17542c544506b8b3641aac79d39531e53d6e7ad9316b05760ac550587fa6a261fac1ec9e130795d362cd974ca6874d0c5445427a4b6509a8aac9e122a9597668081b919fd5e8e402914ca41f2a5c70b96a7275556de6b58cef2b6d56fe7f291c4a47f3ce491f52ab90164532aedce9f2fa63a829e0c8eb278151e63659570ab5f56bc26e57a1af424eeaa33ce212d82385a8c5d18b28cd42a6854908728f2553abbcc08b2ef1523e21e9804a1672a844f790b324093d269a790d51e9244028c3d187291d5336a669548aaaf2a2caab86692ce2576a7ddce0b1c0a38347118e1d1c323eeabd0d0e72d63307c61098c90c6e4342a56c80f10794be6545896d25f144269b994b2a7934f2488494aca24f1bac3db5125a24a449cb588e32b17b446499952b791da4ada91ad235152156de6849188a1f348d454855fb8c7a57ea87bc9db0f6d5a26aca9688ae23) (ReplayFast.packedGroup 6 0x2a0454d813d076e4694bee91fd25ce4c24c6d90b10ed61a94b4f87c10fd6295a858c7e70fe21f043538a56a6131a8434e86a30ed61f043f98a56a3fb1e2c4ce941d13b6611454d91a52b522a041db813d2232022c041876b15322a1c39f873d23fa48ec86a958f12ae4c2451390b113a95f764ed91230f6d46964ed931d15364694c228a8f13b60edc09e97dd0106469c54351a593b6448c3db58458f1626744ed8a8123424534c2291a50d421a743b587e70f814696540941d13b61e2c8d2984515360edc4ce914d1f8e0a4c97397792232020c54c876b150e5064a6e91fd0e7a1f9c3f8921724761f0452b895720ba186cbfe8a269f8f448c3db58459502276c54d83b70f160a4c8a69351308a2a3c8d291a1133a3f1cbe897dd22325f5c8de93f8afa31a8435197d72fa2295ac22d1230f6d5076a0e859f153550763c58a81283a0b548d2541da83a276c54586eb250a1edaa0ec78b15025074123958b04822a32a0ec2470f162a04916941d0dee2a1c547984515360edc98c829304822a3487c8aa12e2a0f24bbb541d93b64a143db5845b08a2a2c3759487153561161238a81308a1e2cac58241151940b68168a8f280e1f1480e881d22b656f6ade881ea90f2a2c1c49867290e2a5ab37d7772d1b0e9c07e9516aeef020cae59776a6231f145465845951e2a6cc2283892d9e2a5ac22ca810f16611454b88f1052626749168a9b071e0df41c193b726c24c44a8b925b2d1a0ed41d3966f2b962a1a9afd35f15193cf611f82451e7954169378a8ca3d347a454653b7952e4a1488c808b01062a64543899b1152173442193b70cd253cc8ec950520fa2444a0e53eda7424fb4c3052ab952e2a6c9428a8131124aac54587910bb657e4b67922d076e4b9a955d2ab0116020c54c93ff150d4aae54b8a9b255662244ed9334b21743e4bd1914d26a24ed4547533584822a349428a81076e1eec97386cb26b21f149e0c66b27db2d0c33652ab952e4a14540988925562a2c3c885db2bf209249168a9b076e4b9a955c24b31114b96c158a8caa5f54bc54b57f595161bb42e89486b1136224bfa8a91051a0864891911cafeb0a4cc4497f515360edcac6913527b24b94955847b2de14aaebfa8a7f13b62a6c1db958d226a4f6454b98131516477454c92ab1f1f2444c3b52ab952e622495597f514fe276c54d83b72b1a44d49ec8a2525ca604c54591dd23da2a647c7936322461eec9f68a5708f6242c9c993c1150e3f442e680d726694fb68ee91d5288628ac5188a2f15422a3cc868a8d27da0a940d691ad2466475cc854f8fa246276c3db52e5953629fc4ed9395042a086457e922d15165924a1b92e5038e51b2bfad88913b65fd454591ed042a3e3cac69512adf32a2c86a949121da2a1c02b96af2c0210e48e2551394fe276c8ac8a9731125fd454591ed255608547c79123226a28943db87bb206248eca898a992df2599c53f89db14ae242c4888f6aaccf2a6ca218a312cce0d345479435280e4cdab7cca992246276c3dd93d9139e5be2c85ca2b21922a841e483c32b962a1c524938eadf3276c54591ed14fe448c8a693510f8e5be454680d914ae580448589112dcb574499ac66920f24cd2a89c9db31125fd4545821523da5272bfaca7f13b6456454b97f52a255be63f596f92093501c54756f99536510c3f59337069a50d2972d1230f6d4aaec44912313b611f495592e515165be4a4b87b6adf329fc545912313b64e5410c922d23425be44ae904915324e9437187b6a093412454d56f994fe2a2cbbd8a9713b644d4b7c958d0cc22a64b7289a329154b9623e89db23da08549728a9913224d8cc858a96a55729fcc4489db22b2266c54b8a992df244d44b689c5151647b4955949f042248b486f570bac022a327c7c1190a9a07cac44d88915220a34942821922395fd61db8a9ab11362244ed8a7f2fea3e3cb85977b152e46a454380832cb60a4c898551394fe2a6c1a68f5eae1711ecb854f6b951629fc4ed9135144a4f64c868a8d2c022b04ae893f7a7ee19a499ad01d21a15c2e14998892fea3e3c545970b266a4a1454d901113b61eecaff8a7f2a4a07ec7b58a991216244448b95130ab63e0c1378a8f24221e6c8688a8d11ca573e8fb9134a66b4a144ed87bb31125fd47c78a8b14fe2a5cb74915911da44d454d93d923ba2a64149933522625a7c04195cea78357b49c993c0aa4b549452b53c1950e2a649e0928514fe276c54b96e911da210c2e6913523b24cd49ec890b2e7e541483a90d11f06406c337570b94fe4e541089857245a0a4c97381e11f053e3e53f8f8f15165dec54b97f5250a276c3db86e315360d34a8898692e153e3e53f8f8f152e4d0c54d4f8f94fe276c8ac88ed26c644d44c893d91532477454d57f5876e2a6ac85d5b915354aae1db8a9a9f6742249c756e593225b92898d2e7122e4cd652b847b2a4b47242ad5889b1122a4414692850432447654889db284647c45808a8f223a2a32c44d8892a4a2a5c4ed8a9b0a924a1495387b7266a2a2c1a691a9150e020cac691350e5257dca8891312f963e6433286cb1f66544c7ad90ce9ebf25b4a88958f143d4cd6c448a9b2a4a2a5cb0a89db250a1eec3db9031254e622499a85490a6a2a6ca928a972bee3d7c7cc958f226a5d84512923b12da0a4cac789db30020dec1c592850f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x460467795491a1e35cca2594a91ade513c94794cd299e532c7079591279234248c48d6b29ae52f49b58e0b1c4643d4a69929528a252cc9b99291199a08d460f550baa2e542c1d395caa67f092c54550238f621c7caa851d9950e2a5c42185cd23b2408c99f866924864e84af88a8cb0cf4a1481291fb30cd58b654c89a90d96245c2fd962d27d9527e54386f7293d59be14380832cdd527e2fc92c8a3d33a7c7508921124a47a2c33c083050e4a14ac7986706fa1994365966ea04b563cc338664ab9f28bc52b55f3a1de4712affc79d0dd21efa7b6c1f308ee463ab7bc16302da434ac22d2bf0f7d429e8538a8115366114b7b91fb02724d5c7b6880515164a14546961d13b657fcaf998cf2b9e23ac81287a50fd6527c8685025a50a276c3dd55f395365bdc7b68a8b308a4a144ed9504a93f0a4ca4e949f2be62a62b7bd0a72dee62242cb8a9aadef611494289db2a0a2a6c54089db076e5bdc812838f250a563c1c48a97308a2a2ca4397f5276e1e44c33896f0dde4afc543914d24c65e8ca93866926a25dc43dd87a71536619c1c18b1f0712563c2858503151a2a5c4b78a9b1f5e44bcabb92cd01920f0cbc684b32c513ebe54b84771f5e49b454c88452bc54ede54d9025071e563c9428a8b30ce1994365948707124edc58f828d286e12ecb2356f795364094ac78389071e4edc58f984515022a8440583b72dee56ac5458791229a61ac14694370976591aad5c9db250a6114a82c2412a095bde4ed92850f6d4096c2289db250a40943cd87baa04b40943c88a8b04822a32812ca9b308a40944ed83b72a225bdc54584bb250a1edc2608293292d5bde540984504822a3412397a2a04b16842c49024b08b2a6c5408a8f050e6114b7b961d1eda527c54589db2bfd5bde54d984513362a641da808b08fa2a3c1438a812dee563cad5913513b625b44b58a8b152e4e64b7e951723da1b2c98555abab1e0a1c1c7838906fa0e0c54b9361250a545c36598fd0cca2a1cc3392ff2b562a2ab7bd84513362a64b7b9845151e0a1c81692bf097e527a816d28513b61edac22c9db308943c63e8866cae7b14542ad55ab9502091c929581f9f6e607ac22d84515362a041db90a7151e0a1cad5988923f6468cb0e987f027204cc09d93571eda04f43c08a8b250a456490e95ff0f6e2a5c81894072e7a43c4550902d0a2a19ac33693bf2606563cae881b5035a06a40869603294607cc5518fd3277943c68188a8122b22a5c94298cf214e2a2caff8a8f050e44acb818a8d2df243c45158a57293a2a64488890b21a2407433698f308721114a5191c70a72597a7e9cfd3247e5562ad5c59715356116c228a8b15363db41db90a7151e0a1c8d48a870106167cad592ab274e04a2ad5ca81214e2a3c1438a9b076e61145458f6d0f224a143db92bf23522a1c04195ab0b3e1eeca0380b3283a472ca1a84c1207950d6547828726061304a1a541db08a2a2c8d48a871502429c547828715360edc7b68791250a1edc95f80832b56167c3dd94070a722a3c1439303097650d2ad5d35123c261acad55845b08a4a1454d941d28e61eec09e8f6d15024d5cc3f961d23f6429caff9285076e2a3c14394072d1a090457b8a8d2e061f14550866d0cd61454ae88b43277e4c0caac8a97036a06b408693b51fd63fc4bd290d2ad1b2a3c143968ca8e750748538a9b076e2a3c143947320164aaaa39ca8f250a1eeca03941d214e57fcc228a9b15020edc1439473272a1e44123824115ee2a34a0a922d154214548d281fd03e6470c0da81a903664c0c9e98111286a03b49da91b323ae439c05d8f87150e579c54b85cd321e43442428fb39532242c7d98a56abcf57fc54d834f09064ef28d2ca9b234a5f1c805808b1532020c5439119250a2a5c9db85cd1086643caf3522d84822a341238a8f050e2a04b8191bd250a1eec12390a7151e0904a399845151a2a04b8186cb101e50549ca9407245a40c4a0e95ff15360edc1438f7f286e12ec0f94f7f951a2a3c1438a9b0106043c54393030df64b648d293192a2215bc4e7900b243e2a5c474937fa4824dfa8d2c3892b1e4edaa39ca8f280e507485395ff15362a041db8287048e09048a68a8d26a243e45508515260650d40878215097607caad4d35105364532a0ec5931535470e143935123864d34a8b522da50a1edab46c10b02264c0c29c81f2a3670a1c54d93192bee46ccac793b72d19611654d8a81076e2a3c143813904962a2c3c898450dda2a1c04180b525ce09249165845a50a1eda853d0a7308a1bdc54386eb15164afca0e89db05261e2c5408a9b23460edcad49473234a4b9c8ac986b152e202c02b95f71efe51bc55051a5b08a1bdc0418a86a8e71e2ca0e89db1536429cad48a81076e468cc2286f7150e0a4c55c80b30176456454b90931542202cc35834d286d510e05980bb22b2424c54b50a7951e6114a0e89db05261e2c5408a9b23460edc853944328e604a42ce9159274e2a5aa39c6f701062a1aa21ca8f283a429c8f889db15022a6c1db878b2346611437b8a870526448c55c87bb22b2501c54b82d7274e545c98194430a7251cc97750a795022a6c1db878b2346611414990a7234a494c97351a58dee020c54350a795021e2ca0e89db1536468cc2286f7150e0a4c55c9159245a429c54b5845b08a276c149899d0f16) (ReplayFast.packedGroup 6 0x542c54d928526c60a4c2cb984b13c21edc9b1950b250a0a4c54d859701160edc23c8553237a0d1c95f86ed292e51b45438f7d043a5b6453c932d24ee2a8454b82e32cfa5444a94960302660f24ae58f42acfb4a14ac7837b2cfa1992b6cd50b26c60a4c54d859708f20edc2a991bd2db14d8ea858a9b076e4a142cb977b13c24d8c3db4f2fa5be3cbc8cd53639536542c149988d237a0edc9b18219272a50dc93291a0a86f2a6ca859437311a0a4c9b18afd28da3fe40e386ed0dc61bbc95f9285237a4b5c9968a97069a385c77f83b70b2e5dec6b182191b9e4fdc4f0821519ca4e547848a8f1b3e455cc1796d92ada1eec5468d7d154248ac93b87e71a024e7c21e84d71faa5dfcc7b90ff317658bc887539fa50252eca6c8d19222a35cca54944f299a565454d927d150e0d342cb8e3b15320edc7559639220e3434a258d6f251e533ca658e0f1c4244949cf952907925dfcae58fdf220662aa9cfc34d250a563c1bd86652b964e7a96bd50b15360edc2cb85072ef53d7e684937319e150de9b19437097e4e5454d8a832346542c14983b71ebe46f410c9824a86f542c54d8593076e4a14a1b92d72ef550de9b18a8305a21bb454380831536164c1499395076e468c92984c1286d4fde4f091429f0b471cb7b8a86a2bb4d4414d956caf2729eca5653b5a76a4c12af0d1bd28c620f27afd2c30aa6278425d8f5ea6c72a6c2cb83b7250a11ec149949724961eda7c7c22926055dee23d82930a9d5a86bd796a0a29b4afc3db55f9a77e1ef286dc04d21b552568919494a5e305b4978541b8106506cafc550baa16453454d859702726224c4e8a97285608548a690a71536165ca858139269244d49ec9889313a2a5ca158a7f2ef64a144ed96e929f22a647c7949f00a248743db9363257e5784bc9550ba29a29fc4ed8a9b214e4a14a85829322ba47ec7c291a32c3a61fc9ab87b7151629fc4ed8597257e1bdc543962527ee2a5c22690112fca5804aac8539151a3f9c4028f7531f54fdeb7488ed27821994bfd87d531e62a328aed50b250a45745458215250a276c3db950b214e2a6c8a68597269244d49ec94f9153226a41db92850526457454589db14fe539451292bf0dee473454395e127ee5bc47c18a971f1e4874b728fd0a7ef45344ed8a7f2a16429c54d8597269244d49ec94f9153253948e695e10dee2a1c37c92bf076e4a14149915d151614e423993f7152e0d34afb8057098a5804aac8a8d23de3f9c7fb9847154263ec9d393ad0ad208bc13f53f7a29a276c53f950b214e2a6c2cb9349226a4f64a7c8a9929ca4734af092bf250a45745128f8f243a2a2cc868a8d2c0257449fb55e1945e57828aec9db2285542e942914d14fe276c54d90a70b2e6224149847b23f64e4c54596d90f6d4e4e9c995b9150e2a5c47695dea29b29fc8a653b795360d1c0429436a29b453494289db0f6d45368a686eb267e45343758a8b276e542c9ca822121f20904546550b93b64a14a8584d30a8a4edc14990a7229a1bac54584490dee2a1c37c86e715360edc2cb94f92de2132c54c8a9725aa3e3c8ae97e3151a4c8440794152c5a4d5c9bf90dd06fa5452bf1c6eb04822a2a8aed0a7153645343758a8b0892276c2cb950b0a8a132c268853509a64edc9428293076e15b493395f1151a457440797e326ae0df4c47550ba29a1bac54582152a1554569b09514aa1745348538a9b076e1bac54584490526542c54c89a9276e4a1437b8a870df21b9c4ed92bf1f0611ccaf88a8d101e4d5c8058a971f1e23b44f797ff2aae28acaf093a09f072a2ca858a990b2e3e0ca9296f11216244454b93c127422a34b129600a76f4edc550515daa0a2a2a990ca8b2a0a2a3a9dbd2850526429c8a686eb15161bdc54389db257e2a6c2cb847b042a020cb9581ff276e13443dd95f1238a4c829dbca9b0dd62a2c1db8597276e4574796514da29a48d41258a8aa46b2a6c09c847b052652343769497150e4e549299326a29b429c23d829313b64afc54d83b70b2e4a148a68a8b089208548ee961523be4e4caf68a99152e475c54386e9246a13443dd92e523b243bc9d28fb2a46b165c7c188ed2bbd45368a6847b05264afc54d83b70b2e5234376949728da5b645439395043a083cb0e91e1038e3e0c365923524c6545c2689437151a2a3ca238f47068209a4c33966f231e2a8c86e818b285d45368a6990b04962a2a8a6caa1214e11ec14989db257e2a6c1db8597250a642c5458449042a58549c9972b09962a5c54392e509a2156c7c185613176577a972ca8b042a11ec8e39505151d642e550847b05262a6c1db8597291a1bb4a4b946d2db22a1c9ca961d038e3e0c8de86cb2696545c26994370166642c258936d25c93cb623d87611e59542e10a94f8aa2b545455c950aa76f2a6c1db8597052611ec3ad855b290f1454af456d988f60a4ca4696d9292d47be54691ef13de203c8f5509f93b644d4a72909f21a9502e7fb8714b08f2a3c402879b308d4426a6b94d51afa51449ee9108af532a349668646a97f04a4a8a808329bd51eea3d8a24ac4b46c402b9624a1f744546b994a9289e45fc686944b1ade4a3ca6790fb250252eca5f94cb1c1e56448bb8cef1a1246246b594d7297a4dac70594b71c4643d4b9094d32f52502a9f6c5d70da61992921d28129765364ace917b2a06)) (q (ReplayFast.packedGroup 6 0x4c9ea85981313c25deac2fc4670a22156279ec7831e7a2a2c37596490cc6548abfac29326c604e4bfa985f150e1a74993585f85262a2ca4b9226a76f090454553578b96016c54358b784722a2ac72c9e10f755b1eb639190a34709045455193aade464a7f2cfe527955b9e550879d0f3e4b64b735393ae32471a913c9e10f6d4d8e9b19285244e27843db52279536165ca858a9b076e5dea9b1d3631516542c54d83b7250a4afc14992270dee2a1c9c985972346639440798b7272a4d5c09e8831105e4edc4f7986d2c4a5fa4a07955924161ec4925847330bd4ede9ab9363048e2a2a9abd227316e1d743af91a331ca203c54d950b0b2e1bdc54386e705260edc9428a7913de55c49ab934d237a57d49db855515322784c6b94150f76503c3d085052016134c98c97c7152e623cbff90b32dda4ec4920588f95360edcc47856f293562dea858a9b311a468cc72829314f25782c72d2270ec22a349b18a8b0472468c54d950b0526610c8de988cb087610c8d051a395360a4c55091a308f663928d1d2270ec2468aa03cf991f3d468ea858a9b311a542c54d83b726c60a4c9c98aa1234614c4a0392bf244e1bdcc6091bd0a262a34c5b89e10a2a2a3c94287bb0f4e45827d6cfad153545869428a8b150e589454685970106585410a81ff152e5804b9593c111da4f6421f90d314464d6c7bd91d5229255dc05d92cca347542c54d83b70b2e5deaa03c29315362a84a038a8d08f66392a03d36304822a2a9c9d2270f160a4c9b18a8b2a162a6c1db939314f6501c8d18a8d22c25e4a8d1ca8b14f6468cb5054078f1629ec8d182472341468ea858a9b237a6232b50c78b2d414e4e913878b0dee2a1c14993631516542c54d83b7250a2a842c193931506468c11c8a8d31ca57840ea92c313c2635c3dd8a8f280e5fb28d1c78b15362a0c8d1950b0b06020c1db91a1237a4d2c96189e128854e4e913878b05262a0c54d950b1542160c1db928527262a34af092c331ae2a3cad493b4a7272a6ca85823d234246f4c46522785264d8c545950b1536489c2cb847b311a46f49c952279506489c54682932a162a6c1db977d21da120cae498e51542203c4f790ad25b24bdc84291c9246247bac72d50b076e4a142c198e50a9e635c547577da44e2a34149950b15360edcbbe974b22c257642ce9702abb3542c546880f2bb22a3c4f790ad29ea4b649e68a9b076e4d5cafb53cda3924f328b0ca8d101e27bc85694f525b22a6c8fd91bd2bee160c84291ef13c21ec48b09402abef2a344f794f525b24adc54b880f153657dc96194a513c247bcb4096feae974d8c5458247244e2a34bbe97030526542c54d91bd31195766546880f0526542c54d83b7250a1e6c9ab98d72bb24adc7a089ef152e53d485692d922c24ce42ce926f2bee5d2ca525161951a18d44f7880f237a19549618a250b06277c8429160abb3542c94298d715360edc2c9977aaefb542c54d8aa12efa2a3c28a988ca76b542c1db8aa10b062a3c28a92c309a6278494293b50f755df654d950b1542160c9138a8d076e4a14bbe92c331af2784937577da44e2a34550977d1536201441e87970f020a4c95f93631516615ca4e879b0b060edc94291c90a2a635c93789dd13be492caec847d03fa4464b09866b14164e2abbeca9b2a160a4c8de988ca44f2a6ca85922731195d660d981fca44f4d8c54582152a162a6c1db8293244e120cae4975914f643b48e4977d26c62a2c95f9285293a07cc0fd8a9901062a1c37492d91e924ffc22295fd2c0246c447595b526722a3c28a851b04d606dc12f92f70b2e2a6c0418a870dd24b64040807b076e492c89590d5236a550c43e90d121c6433caf798baab6b08e454555c98b2613442a75759aa16489c241977d26c62a2c14992bf15360edc9428aa10b06153c4f084d11f962a0cc2b91592c022a5c8d88a9b0b060edcc4c856131755a8611c91a0a44f4d8c5458215244e2a3c28a96a126c60a4cbbe91c90a324a1454592bf154229ec7a4935b2eb22a5cae495b52d5e2a1c37d92d908f64afcb578a870f2e1e04545935b2b6a527454c9285238e07cc0fd90ef1f8a46d40db96f92652550c8d8987310fa23ac86895fb0c624d4aae4d3632efa489c547851515422a2c53d823923415d6695f8a8b250a23b4aef91b1150e58040419758ad434d8c1208a8aa44f2a0c91358b7a6a262da913d77d26c62a2c9138515154208e499c5227a6c62a2cbbe922704724ce2913cd9f2a160a4c95f936315165df4c2b949d1c762a64913935b19ce2a6c1db92851e122a84a0495f11dfe51047a496a122b22a5cada87bb04721e6c3d295711afa57243f487e718a63404a098c6d24421adc88c85f503fa2a1cacb80b3022a02ec84954139c2e08e46e78d192c0a441caa48d631ae652a4a2794cd1a1a512c6b7928f299e532c7078e211c66461c8b394ab29b2565454b8513153649f42c18eab187245ec6778d09282646246b594d7297a4dac705919329a64a54a2894b326e6444c9dd8381313212ccc2a56a1aa162a6c5508583076e2784bbd4f4991ca19ac8fb907914415df6149950b153646f4c4654d59872535ca6a8d7d28a24f8cbbe94b2ad5f4e5454596af2477015c0d69328ab935c84ab795c924754f0e54d834327855b069a791012d82382c70e8e35224a3d24b5097e6a6c7) (q (ReplayFast.packedGroup 6 0x609e8fd81452ad95ebe54b8e152f5e609ab20d64126c951164fb88e114454d96a948ae1221d491654d834707665e0492280df2a5151c69c68a22af0710f48e25129b00a10f421991c6ad0f340467f94b10e8a3464b4357ad95360d1cbd654d1a9a653448945239953648e4bc158bf891e10ccc5f500395320d0c8015869953623acc34958d28e20d341d793649fdb202ca3c57cfa6c65f3c54458c5b18a5562b56c1b5035a4e84545866d30c24f04ae89869152e0d0ca5195592d5a4b7c7f682e123895956544965528895ed630a97b4b0674e54c194fe99fd24f2ac19c21924a562862c68a8924b6243c48b952921a22a64871861508fe4db4b1d82df20ba628499950e191da63f2b8dc3db2e355e662fd91cf153211e42a754ad94f252b2ba3c48908ce132a96dc3b325b54e762c1848f31315c7623d8aa10026005c006926724f262fcb8e821d041e5fc2bb2d765151151d650f9817b02e51d2b62d6c5151d400e54c83b32005483eacd950322fe3434a258d6f251e533ca658cd719de34248c48d6b29ae52f49b58e0b222a35cca54944f299a4a04a5594d91c1e5644a339125241e43d4be1939cb07360e4bb55765a8b25d92ab3d865150d47ae9ca87252bda19b4332983923d54c4eb418c50a0670ebc1d28aa126da5acc867569b8f224512baad363303146161d99184a0bb1a54336866520ba41bcbaa58219512245cc10541ba68a529aa36c8052ad9627688c85fb231d4b8e54c89172a3960e654489150c425472817d08d2a3d59eeb3d8a8ea3d741bcbb556e7828604d45515637951217d4b1b5445a88a547aa7aca8920aa416430a9740a45f05dc9178a8aa90b2454a425209950e014400b9298a22311fc8885341952e4d04a9752ad8b0e4ab2bd5ca9b24ea2a8c1a897ab098d541e3c785d9115617c4a835687a3125a1c7d552758682125c26354679c1e519a945c3a525155aa654586e30dde5aa2abcd30315f255e2853d0a72239503e5508a77281e49d49a48a88a4eb49d454892752846187c550920912da2a2c53b940f11d627bca7a8fb7047245d4b73955123d61ee48179838a4eb2a8453b940f11d627bca7a8fb7101e5b9cba15497a8662a42b44d4d92d11630e83490730cd555063d29540a8670a4ca19928508f629e4550950b15360edc2cd93632492153c547922731ae2a34c619395292e08fc54558c3aa162a6c1db854f151e635c5469363318608fc54558c3aa162a6c1db854f151e635c92587bb0aa64724953922726c604e4c61927525c6627454b98c10dda51b44b8941b0dde2a1cb4d9033262646dcab393512e8e54248a48fa12f315d1e54687a7153604e4ba390e1151a2b6c07198332aed50ce23d9363313a2a5c54d859728665dec5508293076e492ca1591bd0f064cfc9b4823f151946f654d950b0b2e0edc1498553237a4682a15d363313a2a5ca159433aef62a84149950b15360edca19940121f258542cb988d08f6085454b924b23924fac82092f7151e572422498d1099612549c950f988f65dec5509433101e27bc149950b15360edcb8190f9272a4bfc54391bd2ed215449189285144a44ac90492270f7645344e289bf13965244af6879f293a07cc90290852dda41a49cd90632a655006bbd8aa12866203c4f782932a162a6c1db936302722a2c2cb989d311a11ec9258a97239250048208971243243749018a2911ce5f4aa19c47b26c62a3411f8a9b0b2e2a6c9b18139076e50ccc0994952f962a5aa4ad50b15360edc14989e126c62a2ca4a81392802154ca708a99297e09bca369285244d604ea858a9b076e0a4c2a9977b15422a3c8de9338a803563c1c7838b280150ce23d82932a162a6c1db85970a9d5deebbd8a9b0b064d8c09c943326925d82bbdd50b15360edc2c1977aa86750cc149950b15360edcc098a8f1fe6539454593630272623c4f0968531862b044f083b703e207b497390332ca63d8c9b05813b02653945458a9b2a16160c9b18139076e600498c83d12a223e1cc47943313c25a141499215302a562cc6b92bf0dee1d4434e93950f162a1ca4392e71e76482c560807d0aa65d5c9f89286b02753945459363047e2a32a72d88f28664a149fb5801a6c6623ca1989e12d0a542c54d83b70272630c2c182932b1e0e3c1c2838b3002287ca728a25152e25944b5981315163cf488f940f13ee5d5cc4383dd30123f848f09786b0134d8c4f0968505262a6c1db8139302a1e6cc6b98090d3a590a79eca8b26c608fc5465433b11e542c54d83b70526160c2aa9363027250cca888515151e3cf4546958b0eae521a79ec23f15163cf4c845433aa162a6c1db82930b0615549b18139318650cc9718385223e2a341c58a97071e563c11f93271515623ea858a9b076e0a4cc4789e12f8e4fac547847b1fe54fae1498a9b076e4d8c09c93eaaf8f4d8c546823f26c611ec1219363153604e4a8583b70b065f1cc4798c32e2a4b8c98c82930aa61584a858a9b076e0a4c2a989e126c604e4a8893191f0e6274a708351152e5fd4b10937722a23e847ea95b309be4552bfad363313a2a5c5458a9b304a1304bfa588faa162a6c1db85832ef55f1e9b1950b15360edc09c98c30b06563c1c7838507162a5c993988d0a264b8c88f8a8d26c608fc545511fa6c62a6c1db813931860a4c8e48515280a2a3c88f86913029) (ReplayFast.packedGroup 6 0x46c4335976f151a63ec54c85fb25ba547480c922120f25fa4a0d89e1244a58049ec93451445506ebef8a8aafd31e0c545976f151a4d8c54498fb1532448430f85fb2a3a50f454d834d152e19ac96e9019244241e48d893952fd25c8cb0058fba87a0d1c54d576fa2424d8c544861f0cd650f4320863530ba2a641a38a9ab0bb2a242fd985ca87b50f4bb798fb26c62a24890878315161e2c9ca941b151a529cbfc8aa114f24da48d387b7150e4afcb125369a72a1e2c3c18a8b31f650f4a0d8a8d294e27844ed847926d210fc9ba855932022a6aa0dd43d2ede63ec9b191210f062a2c3c59395287e506c4f089db13be11e4b3f8a9727825dac3ae945b151e43e454d541baede4484a1f943d31f64d8c3c593950f6e1eec3ae94e90cd61f3454d847929f2506cb975625ac4a1d74b00951d265e1134bfd905d16862a5aa53c78b31f65dbca1e847928364da4a5387610f6d529e3c18a8b272a1e2c890936308f259fc54b88ed04724f6489a93c1151227844ef94a72ed61d743df87cf2fbe50ac7f68a9b21f22a3aa15c9e11e123bfc5509409245650acc1854a7a2421e0c545943f20f25fa4befca792fbd50f62cb8a9aaedf4d8c30f8a88aff35fe4bb7943cb1f74d8c54491210f062a2c54c98fb1536187c96e905d294e601caa7943f318a2a34a4f961f31e5529e3c18a8b0f162a6c2cb819523bd63ee9b18a89153217ecc0c58c58f062a2c9b18a892242187c96e85fb30324174ae8939502c2553c472943f0cd62a3483c82412c024f64bf48a2314f22784bef554f95162a2430f92dd20ba574448985fb272a5dac910866b2782408454b87bb089a282cc799559245e553ac03c78b26c64484544861f0b2e1e0c54592dd0bf6606482e95d112264e54c03976b244219ac9e090212b1e2a5c3df844d20224afcc6298fab00f601c55093631512187c890878315162394a1f89ed0cd62a34322823915de529ac03c78315161e2c9ca9807318d529e54693631512187c3c58783272a29e47f697e9269a2a3ca5384c52c024d44c7d92bf1fc64d54abb510f95360f0c1d2910eb00f1e0cc038a8aa6f34d8c9bc5807887e11ccc0354a185125282842c289313d478e23991e2a40b1454a438a8f240e277490b54038f0608fc545516b93da2384510508da10e423490c5313a626314a890c82f292e1b2c54456898b2e4042866ca99132a4332999d1c90a2a5014547868b28b541f64f08a8f31ae485497fc68b31665a4a99fc34d068e4cfc54c50ed9b3e52f49b58e0b21ea534c94a9451296633fc89298052d3a43b421e92fea1c750cc5485605a232525c54485f5167a17cc68c900195162a44a4b8a89302a2a3454c83432d7631ac6e7927d047e0904ab898571ac630e477f880b11ca23b4475900128125c5c70b9605090a5722b02cd7d2b3a540c673917f2a922a34545960519ae33bc687944b1aea52a46b7928f29825334bb394cb28ce459ca628e3d15323aacc7b970f21c6444c7c090d126e64624487907d1ad63c242428e2b29ae510499996891c6644848c3936b1c16387471794db22da3abca248ead289a46447168e191c0a37fc7948311061e5804953916b2e314006544861d11ca23acba0549dacea5272aa8d5512002500aa4ed1190be607ca895d3dd19ca483abb4cc532cc631429a0d1ff2681517e48a945ea5ff5ebc8bc550985de02e4a844f81ab36540c66b8cef1a1248a4b2893731f022a3abb3d4cf2986367ca6b96512ecd543e05c950eab932a641d6834305be4cca97bcaf903f1410670f8e1d309a38129f5d2dd15315e5614491c6ad8b0a24b6255dba4fa576c55057e7a8ce382c70e8e351c762a648928a892fce52dc70c956f1c0a5e5492f98b0a1f30eccc1f8b070ab150061448a8ea6d31e2ca5357dfa7fa2a82c7ec4851531550692d91c914921552a2fc90f21a1407e547901f28be5164aa0577bb03a5cb297ad2f5292d4ff610a8a8d047e08e4548936315124ff42cd977b15362a0c23d93631512187c2659011152e23b499698fd23625f7c543533f9512187cc5397baa37b2a6c266856126c960762fa981ca61b1bdc3df51638786458aa5ac51307521562bbdca8d2ef608e4548577b8b362a3421f8a7f14f22a0c784940915361124226843515ea3bfca20922b2ef608fca155641953611e41a383b32c815eee5448a9711da1b2c2ed92dd30f219bc33b907725754e4e1449392a5772a24b0b92212053277c8b9542b9ac64a0454d8e15152e49f47558a8d2c0a35f461c936311da2a2463598fd0d96187c543932d27824fb43328ce71ff6441c0b0907b22e208e4a818dcf19ae33bc68796a31ae652a4a6294d9285640a423c8347257660fc2ac924f2f7614542b0944f151e54a4a6696bb2b2a4f249b99229231a35bc94794cf2996519cb4394b12966462c6b581ef29ae52f49b58e0b21ea4654a699295296a4eec873961726195a1e6be8a8d1a3257349215029951a08e4b028c6b1afa2a2430f86cb153238ec96e902908f6373c6b1910722e2540c66b8cef1a1e5a8c6b9928129525314a6c8e150a9e1564bdd8515289e2a3ca6696bb2b2a4f249b99229231a35bc94794cf29965a1cb5c92432c0e34643bd88072ad950ae6be8a8d07666404c4d8a991a3211ecae6972d05122a3c6cf96bb24855dee93390d3318e617c28883d93055)))) (q (q (ReplayFast.packedGroup 6 0x2a6ab81d7031521458e8b18aa0aa1354245435025871e4092847d08f2ced58267b89608b133165cc4c57638b365d8abe7c05d2f9d541e3679506b1034d44c4056c5ad8a2a3aabcd579151d4176347905ca9c70aa4a715365a6ca2a6ac21d843152141964f09064a5eb4bd454d4fa9a0ae3ea291ed23d152142be85790ab25c162265468a8f0f364a1490e56bfa2fe5afc8af5465a50a5192bb4c2851fe53dde0dc8f76a0631edc81887ba9f93276c7e44fa99f525da454452858c3e4a127e4cfc9048e2a2c12494ad2d9e2a5c11e8a8d14fa25b4c4487af214e47ecba7866b0f9a28a2a56d31d250a1eda853cfc9047a2a34c44879b151e47c41238a8b0a0e13f48d48a872d9e2a5c3d78281270a4efc0d6987d04325d74853911d28762a2436594acb1134874ba19285a50a2a227e4ca7d1f926224544968f15162bcc11c8245151a4c74a0a97431f6e5a04818910928be2a24b9b8a8f0c3e5d0c142911d0d9651ec475930ea2132634884568fb1122a247e48a7d22b22a5c4b68a1f2b1e2a6cb4795cf151a08e4580931d2d7a187c3778a870f765dd4a45847d1336400aa45c8e511d62a24987828f0d961984a16939529155dd6544861f11ca23ac53e898d261e0a3c36582192859573e7e49889151229f48ac8a9712da287cac7968f11ca23acb408a7d263a5054b4990d1131a573ac44cfc9250a6224bba912715155dd65798239151a1eec853879b2ee943b6487930e9f9329f47e48a8b12da287c8ac8a972e9f634c544861f11d6239416482cf23f629f4b5e931d0f762a1c95f94e922325d3c987925b122e596a987d55f14ae40849874fc985922b7c15f91fb14fa08e454693851f6e634c544861f2e8651ec98288eb2cc6607c487955eb03f08e4c0f8a8caec7142450f958fab1e2a6a884c99721a93d7e94794c91afa35ac9ee8f5f231153fe0b694feab6f45dcadb9108a3272a6471d9192aa4f2a2c2ed88ed2a4e5d8cbcf53d1950e1bcc42693d0aeb301e4bac5233aba258bc54550719b3e52f49b58e0b208238d48928a8f154249f4a04922b288243d4a69929528a252cc6808cff2cba57343a2874920e20d3493f92331f9243b28b9c34d068e2a5c8b98a98afc30e24bf04f7783623ddaa01d1fb028a04f4b998a88a197432c9305611a232021cbb28a98b0b711ec147985b25414bfe90a92ff24dd57d6c149692a753452ca1e93a9048a55b29d4d14b048a4ea4a1e91a13086438c53f8aa115122a6cc2995f52c224ff2afad0e313c257d43db87bb0fd21d9c99755f5a87a46848718a891536614c9328a8ea2974d8c54486cb2752187c54d99012296277cafa82cb2806540482d905730ba2a62afad14b13b627849b18a890c3e1b2ca1e925330864b3c50b97df2bea2a828a5ca9b32024d8c544861f0d9650f43db87bb229655b4a2998b90ece4cbc3f48289151d514e54488e511da53a454b847b28a562e6a1e936315121b2c8a5956d26a2610c55092cf24a6187c3dd8a9b32024ea433587c5151a2bbcc5c8a9925ba1fa49328a8eb1735f7c53f8a9b08f20d1c924924f3172154c5478fad0ac215743d394072a51452e9b18a890c3e1eec54d99010d964ea4a1e824704720b2c16a8a8d2b1a52b4b98943f237651ec5508a8f30ba29fc28a914ab17b4cbc96e98bcabeb2a6c4f0936315121b2c9d4943d0cd650fcc29863531d26174bcc847b15321564a318fad059a55b2a01d36315121b2c11c82d5151a563430f9860a3f319948fc8666a753165c54d543da87a2a6a976d2ed153150f6a1e93a928062a329d4d3a91062438c544861f2be94fee54c85fb0c324feca2297a724be48844ca8fb8a68b1584c0655f5abea4d149ec93a914f22a8453f883121c62a242cd929f287a44843c18a8b0f164e54c2991bf15320d1cb2097f926ca2784912922731ca594c511875d150e5474997940d21024824c8690e726d946fe9d4883121c62a2489085fb2a3a244c96e90810f062a2ca1e8823047e5dac82c91bf0f36570a8dfd121275220c48718a8930a6499454755f5a75220c48718a89104650f4890878315161e2c9ca94f9153217ec11f95f52ed646fcbea576b951254744898a8d24425dac3cf87bb140e4e2a8dfd3a91062438c5449395224257d4c298783151650f411f8a8d158246fcaac92bf28b6499454751bfa75220c48718a89224257d4c2991bf0f062a2ca1e823f151a29e4550859b2ce21c4c23990dd240a54fa86ed3950f161e0c54593a908e65a2454b943d047e2a344fb883121c62a24a7c8a99224217ecafa985314f2092c550859b253e1d44a43980d21ba5112afad3a91062438c30f8a88a8670a44a1953a9a87a1e0c54593a915120914a4b53a9a87a1e0c545824b275154fe3db980d93c2276c2ac53a9a53e50f48908783151608fc1228a8d286655c49d4980d13c228943e387610f794ea64ed93a913ee1f1c3dd87bd24be1d743af890f205d6036a1e87831516091411f8a8d22426054c068aa129422a3a86ed89b0c3e190407080e90cde5f2c86e8a9707a654fa81dc8e123fe497c81d570394f25c0a817d02f14ad58ae23385190ab14a7e94f88ed152d4a7e54d943d0cbe4a7c89087831516113447680e1048a525c544962b2a3a496cafa543da87a5dbcbf4c8ed1f362a6ac7dc9e114455dbe9b18a8922421e0c54593950c3e) (ReplayFast.packedGroup 6 0x58748fd97070cda41bc80e94e922322a6cb1f87b10dd607cc9508289304a2a3cb798fed0fd22a5c550955f25ba5c4c92d890f290b4d3454c563f943642bab83c59126c611ecac792852c3a47ec5a18a97088e5c1c54c92dd0fd22a3cb1f8a1b215d58fe2e58a87051258fabb0ca8b04824c449ac523388f64a14b0e9363151247ec80386650cd648ccbb09485265a5ccc8438a97150e51d4bae924b2e026164ba282d53049521623d928515122a2cc7890af256657b40f9951d30b2153ca429839151a41e48d18a24b1e32a24a1389db24965474c2c81f315366074c785087a3f65874942847b265a2a5ca3582d5304958fe9428a892e7257b4c2c951d0a9e245cb1d5761a50a11ec4f092a725de5d84283970ba8ea51ecb85500788f64a149b188e5230657b4913847b26c64a1447291832bda42bca3b89db284e446454d88ed152e5fa480391a1308258fc54c8a8b2c6e1e44543975d2e89460ea8e94e9284e1eea803ca9b11d623949428a89223257b40f990af0f7e509c83289db1416557cba098e1200e40845478a9921a2460cc6f85f1303a421c339948915424e5c54585c520694dbe94293631512452cb3b8a8b059a0b6c9b793f721562a6a7f5d35d26d9472e9b18a89256242bca73847b250a2a1c8e587bb223253a27bad35b151a4d44a31880f1eea3faab1fd2852c7d61168a58a90ac7f2a449bc963f152255c45419615153558fe548936315124de48e49463151a58fcc22925331fa1e44ae48aa130ae630c4f69397137e4edcb88585795224d8c544963f2cee5774a318a8d308a494cc7e87912b922a847f68a8f30ae0594543914d13b64a9c144905d303a59d454c8a9b0b2e60fa82ed36326f253a4c74866ab0af0a249bc985726c62a2491d9819265e408482e98f327b21144c469711090a4ad291dc289223252740fe923b03e563f6b0a8a9aac7f2a445419615153561165489363151259dc929984528c62a34aee91c92c7e1134c79563f8f7e1c9c3dd984526f2615c9b18a890cca19b447298e9223258fc144949d2bda07f491dca87090648eab1fca9b2c2a1eec9bc86651436277c977985726c62a3cb1f984931f94bbe4f087baab9314545478a91100a4d8c9bc92850fd2557c96e925b153257249fe8a7f13c24d32ae4ca9b15224d8c5448515151e494c9ca9379250a1fa496e8a99166a1214b3f87912abe496c99791192092201454693510a22144cae492ef06862a1cc5e82e126b64364a889605100a2a349a892851f3e13ac8cb971923ed43665468315062e563cb0090d92e3213acabb563f95124a1454798450f7627744ef963f2ad23d24a2c51b7a0f219aab1fc7ef265e4b7488c8a9903f258fc8db534d890a42145479363250a42bc544926f257e2a349a6828f2f721bac9589566af7308e4545534d8b024a149a697b930654d366e790af257e4d8c6358a89250a4de461c8d63090a3c249a68a9711da4cb487086651516339c54385df2752602c5478d9f2d765cdc546960127b2112477f92e9143e48349158a9b1d565f7c550834724fa49e483d9686a69b373c9a68a7915364b04550534d868a42bc95f92850f764d8c5449379090a46849a6967726a234649798a8b089a59fc4e7968f05122a3cb9b93390fd22a3455098bd265e4b74b00931505c64464be78a9b22c64004543568fa57e4d8c544928526f2154caf6946330324cbc54698f320b94bce94287bb151242bc24292b1150e602c9798a8ea5830d1c75590af26c631ac5448c391ac61214784927d14f22a0c93294f9258259fc2638a8f1b3e10f477f8a8b19ca499cb5d973724561bac958907b2d0d60ce3dd936315124de42429395042a60ccab68a8b24ca4ac49968a8f150e2a5c3f482e3317941868fd81450cc956f654585db2011614692d9850ab3f2784acf50498f4e4122af2d1c92bc95a66b4c95bd22b542aec80847b0a9d639623c983eb1232a6c1c59890a15f4a143db4feba6b6434c54694631fd561269b1937911ca585a979c7e925ba400c54d4f6581624eba7aecf5d1ec9567eac7959ea12b0a7c14d90e2a6932a44a1e9236ae9f5d3ca4b513793ba44daa48d0d529224972c46c445087206540cd91c6ae9f168c54d52f593c21ee28f3c2451521438e94290e2a9d727745458a8d29d628248f350a7a5962a5a871d0e3214e489c23d92f4b1134a14a2d50e3a14e2a34547879b13b61ef2853d0a7291a438a853d4970522429cc44974f13c211ec8cf988d15355d3ec44847b25e9429e546949705222a2c11090a7151e5d3c9a4909525e627d4c249423048e42bc5105849827a2a6a84aca8b214e525c5468291257e2a3c3cd9091212a612494293e508f658f4c728a8f2156555483287baa693634c9a45849a92e429cc2458e5827a2a6ac24ca8d05222a2c1108a8f30925e4409e8a9ab09342548488a8d151e1e6cc2496eb31ca472414890610aa95d3ea4b8a8b048a4d8a979d1cd29224bcc54350a78b32525ac72d28531c942ae5799790a45f33349178ccea083382c820501f8c32407a9d7d3af15353fb67f68a90a137426c5485677a87a494a7d4d0531f513db611f823926f22a42b4cca8f268e20728adca8d151e08ac8ad581f848e607ab08c0832c21407e82a901ea067164c81953af8b064ebab54d6a92d314bc69788f6ca3070a148c157e1afc2)) (q (ReplayFast.packedGroup 6 0x4264b54952321222724af2916f0cd1473eb678a9715360d3423d84470b2a45147e4828f0712091c54585cb26ae5e4c54392df1342539c17691cea2df2a6cb678a97228a438c2ca8447043211ec1a684cf136a2a2411e8a8d214a2a3cb4d8fc9051e0924942824715165a5c84c96a90e0642444c795e50e0a19b48fd86c30d9250b48b797e120164d4c8ba83af25d6417c3df97d30f96558aaf2c7c90fa21f5c97a95e50aad5e4eb678a9715360d342238389048e2a2c2ca85cb26ae2a1cab290972b7d5a6e54d90e3048e2a2cb678a97047a2a34124969b2f25428e54c90a3213a4a6c55285ef201e5512af9c29b0a2a4c128e7c9e1284e153c8e794f2ab7f0a1410c847b26e256fc267542588fa5094af99370a1c72a6c550859521c62a3c142829b206648cc8be50339542438c547851505360a14b678a970b2a45147e492330aaa637c8198483238a4d728becaa1151e145426884d309ea47147f5cfeb2359438e11e8a8d0f362a841249285048e2a2cb678a970b2a4bbc3df9417257e1bb4543828f228a425c7e4821921c60a6c28a923322fa15548e28a8924b607f488c9859303250b2871d6cf047a2a341238a8b049216549428aa10f364bbca0b87bf152e45147e490e32eaa2a22801ca99090a400a884c6eb257e1e6cb9c81fb2c6a5e447ac5755851e4afc94285950432616c23d8447069a133c8fd93790aae158ca1150a58b2a091c545824931121bac8a28fc9051e1e6c9528a87212e4afcc6990a5250a4bbc40a821908f64f94b86854f2eaa3d628b7c58b228a3f2428398deaf274de4bc95055a0a24154910883f11ce45ba7dbca91051e5932bb6d2bf0dd61bb4bb692a0b1a74a143cd87baaa17276ca8598d315215a06667818d1999488e3948664a95b2a6471d956f296e4daca5e94d71ad64624b288d08b20f641c8c6523b8b96548ab3bd6771521633ea25918d1a3252c468453418cee19fc9a09458a1a35b7c8685673a0c259cc336535995024d6492985991f91456697b81f2a6b31e4454592b3287a4e543658a812a164a143dd904926b208e4120957122b24d4454b98cf3032557c3f48a8f2d8a48eac67c6cb0f222a2c94287bb26b208fc12098cf121e245448b90d115321e94a0094aca6b31e4454592850f7640c43658a812a162a34a0a9359048a092c91196811f6e23ac88490ed21a14d665469415250a1eec81886cb1502542c9ac98cf2d0251ec47595c7221243b29acc79115164a14546926f151e1eec95993950d962a049ac8af70f8a203c9e0866d15422a5cae8955905121e445458a8126b24d4494287bb20921b2ca8594ad1532245cb1b857f2d8a3dd484b8a86a95b1e4454592850f7652b4959943d272a1b2c540950b27be40144878915303e2a6cab896ad265e1214af656ad95164a1481087e921a22a3cb568a8d048208fcc6756ad95164a14b56824b1f6d4016a5693952a16606424295eca8f34a14365955f05120a3c54787e928f144cea508aa122664014c348a96aeab155c92d81fb03e6097c88c96352eaa508a9cec3db235944ae8958a8ab1ab33bc6788ce727ba4dca7e6ca87010e5bdc87f91491f9a6352aefc219312d468e28a848f0af948ce55084e30b163f12a1dd2850f7545f69b1917c9f8b2a847e28fbd05361454a1d54d1a22a5674a81911322ee4604686944b1aea4a446788d09231235c4a63944f299a459ca5594d9296651446b694c9299e532c707959128ce56dca68960fa52252cca2892952c1e3dce9ee8d7ca23b08e4b988a8cb1a7634c88e82211ee62a2a88ed50b0b320a44942911c9ee75234857575faebe287aae3d43f2b8d3dbe7b78f732aed62a65448a99305a4dc4a1398a8aa7b276c89c87c70f7953de545950b151218b495298210f862a6454d8a8b2de62a5ca7b85d127b254828f5c16302da2a842c392ad09f23ffc28f943aa90b52148f5936f2a7a4d8c5449233051e0a24547909b23462a32a42ca9b250a47eca9e91eb15164dbc919828f05122a3cc24866526c62a2484d8a8d1fda2a848d09485150e577c54b844d31324e74c7984892e3152168fd92852a7a47acb0e8a8b26de5214919828f05122a3cc24866b0cca4d8c544909b151a3fb455091a12ae211ecc3f816531e64f6421f84351442287c89a919720f2277cc7492731f7e585cb8b911926b6434c54c81f91ef20d1c97d8f9eb0934d8c5448fed154211ecac788eb3092239447697e915362a64b0c8a9720064cf4b028a86a90b47eca9e9485246547aea9e91fb23d6521454d85972465521694292ef13c24d8c54485470a960a3c1449571151e3fb43f48aa125ba5212a9ed28522962a2c9fb91eaa6df165c54d51eba3d6165c54d51eba3f64a148f5932d152e4dbc9b18a8908f65874919828f051255c48d09825151e625c7f68aa12a7a563cbf488e511d62a6cba09717314261542ac553da50a4d8c332866b28ea1c9439689df0f7e28843f4907925ba5c5cb1d51eba6de4a148f587bf215e16449b1847b2c3a47ec9198591250a2a2414782892ae260945478fed0fd22a84aaf92dd24b6295454c963b0ab254f433284c72b1e61528f5c591250a47ec95f91eb20de0a3c8d087250cca5c1c50d87baa0df1bac91951eba6c62a2423d928523f620f4ab8943d059a4a84c2d911923d65474a1390aeae0f4d8c544847b250a) (q (ReplayFast.packedGroup 6 0x6382871ca9b21c62a64af0847b2fde0a3c7b883b3249a5d7a8e5c14529095d7e9ec8a1f2ebe20a416881a32396589ca3050e3abc220a4bf793d9051e0b448718f71227244d44ed953d20da2a3411d91ca9ee35d3c8a250e39536438c2cc95e122ea11ecbf793d9051e3dc45469463100a203c2ab8a8f13c23f2c3de87c7277e48cc5134f71a91a166441482d104764a14913932d0a9e42ac54b9859069a4252871d48d0b32578423d97ef27b20a3c16890e322325cb42fd81f71f9e06647b895232ed64f0caee90d30866176c54b53c38aae2784857576b8b323f22c4ad8952919438eba7948d15364a14c0c989b244e438aaf0c47b2fde4f6414782d1257e1bb437595ed150e07cc0438a992e9e5234414928530324b74c2c891715361674a13854f0aa64bbcaf09021151a488411e975ea18f5d3ca4692dd0cfe4412bf7ca9b2fde431a871c9170a9d431e86390e3151a5dac11d9285265a2a5c8a0973b13b64f0cba7948d152e167414789e130822a64168847b069a5d44a1384cf3032608cc658a871fca5bdabb5d76b2c92438cbaf8a1f151a0a3c168823b2395431ebb590e3218e2a5c8a09659291a518c2ce828f08f651dcc1a87c72e85431ea46976b2c921674871828f08f6431c83089e120ca492c4ef947713b6518cb2c954b25720f9c8995061ac925dac4768a1ea18f2384c3d576ba91a5d3cb24859d21c60a3c168882b14f22a0cb4b8aa122822a6423d8a970996537ca0f972d250a4cb4a8e823b284e2a34a22976aa787438c9e190c720c22a6c5419141152e425e942932ca0c308ec54650c7a7862a3411d974f291a431cac7906115322a6c2ce90e32786425c4b68a21143e567c3c8883d151a0a3c1689733250a2a1c99692dd0cd6199454b902b20f263a47fd9019161a0e0488c85fb13be5084323847b0c9251a4af69371260251dc267975d2b8240dc7b4952b2bd6502a830d58f218e425c4b68a1f051e121454d859d0766492a84bd74f2289431eba792b9228a166423d958f051e0b44a3a8a9b07c6492ab4bca8329f22a6a9e1c28f2786166c5418a7f25722a6c23d834d07c62a5c2a9924b25954f0e54d958f2c9211ec9e197ef143d4f0e2ce90e3051e51dc925946307c6596495c50e38d965232b24c96d2c9160d6b749835144d5926b2492b8a5c352345468a8f20fa1c1c97057efae9e4512b9dca832e7552b62c8847b0995429e144926f151d542e7b69570a14b29e4a508aa0a7e714542c185569fd73fac550536394f62a04550851505124b6a9d5ca9b0b2e5382a4bc2471521633654d81b303526334bf89364a8675d3c635548d95125d3eba7948d28662a6ca4b83b727564d8c9f9847b249a42929d5d48d048a525a8b3d1072a923434a258d751ae2531ca2794cd22ce52aca6c95931ad65324a6a93aaa14b523411c8a8d15e64294a859433153604f41db940f0aa640448535455aa92459c6b994a92976513ca6c94cd289656546b7928f28aa52b2a46d48d292d50e6a1c8a8aa91b2a2c54d859d076e523281bca8b0dc640da84ac43d2e8942968529095292d42968528a912fde04f454d57efa14a3eda7ebcfd72fdd42969b18581292e09148528a8aa60f50f498350a5a91a0edc54d4fbba9fe5d12a46d48d28670a44a198a909ea344548b3959d2a0645fc686944b1aea52aca6c911322ee33bc68491891ae2531ca2794cd2b2a5344adb8f5f251a52f4a678f5126d6532c9dc8fbaa4bb1bbc92e548d88f6523281bd0372a555236a4b950b0a9e52349429226a46748cc8e251a993c246a2805d6cf152e2a6c8a2813d076e402a8a2c59515365b3c54b91451f920a3c1238a8b049208f454690a521c62a648018485307e4f0c54389e123f61bb42e59696a1c742949ca828f048e2a2c87186ed150e431c1238a8b21c65b3c54b86ed150e425c54d9145047a2a348528787151216541c490612d36278427f9737151e0d34adf506195365b3c54b9145047a2a341238a8b04922a24852878721c61bb454390970e4a1b8c95f87950efe4e54147928523f641843369109151e5094c65863515121904910863b0c72546cb188aa51f4a229c82f94f2ac63546cb18900f20be5512884ca89250a5cdcb6b92dcad37091c54590e32d9e2a5c3768a87212e429454d91452d3608f45468787272a16547e4828f08f61bb454386ef0a9e155cb86942922122a3a9e1ca9b07664f0ac77c1b526e15a5e9428a8b2d2e63bc33650e38b2a2a6c14796cf152e45147e4847b047a2a345448249250a516c5478247151642943c38b4d272a5a6c871850713de29dcc6f85572e1a4f448fd89c32f264f1c8789696a7a329dc545942928462a1c9e893cf0b9651f2901c3af24054296b678a9715122a6c11e8a8d21c642945478389048e2a2c2ca8447069a5e7437586ed150e425cadfd5bf27955e7623d96cf152e111c5448a9b047a2a3487190a5151e16548a28fc90712091c124979d239e2a62bceca9b250a2a2ca70979d21f247ecb4b92f50f9219b28e7d6cf152e2a6c1a6847b088e2a2411e8a8d21c642945479145051e0e249428247151616548e78b5b139a229c457945d2a4654ac54385c526ae5e4c96f94e70bf60bb4a13951d2a9a551436190a32f35473e23d96cf152e2a2454d823d151a438c8528a8f0b2a45147e4828f04924a1412391cf2d2e) (ReplayFast.packedGroup 6 0x2a34a31880f302a2a8454794a10512156c92d9859303207ccaf6819723d653daa35d48d0d964dbca3a98532306609423d932b250a090c33285db28d62a5a988d28525de489c39286650cde090c98854f7a9ee2a1ac29d48d28ea4dbc23d932b0d9623b454b8a9b2de6438cc125475a91a5bd49b7847b26564a14365947511d623b447297e9152e614c8c19825098610f4a00958d01c25212a00d48d2e9e6164b8b94012e89614ea46947515364a14365967730a661ecc365475a91a5bd49b7847b26564a143659475302e2884b9980e901c2592c33790792e9e52349b78fed1542277c4ed89e12dea4a1436594a1151e585ca708a98ac975234ba7973301b203949b7847b26565bd4a3a8fed1542276c4f092850d96176c2e58a97150e460ca5092532ae260945478725312e1efca0f87e92c964faab99d48d2e9e4cac9b7847b2dea605c51094751fda2a844ef89db13c24a143659733265a19ac5438a9720f25284c748a8f22325c5cb0b92ecadeb165c54d536fa91a1b2c9428a8b230655c423d932b26de08fc07480e1151a518c407981515422a3c2c0828928ee5844c4a96f4a6df523454592850d9611ec995936f301e4acc3dd90070cd646c4bb0921b2e15401ea46974f250a1eec36593a926564dbca4290072b1a496ca3c580fa91a603c545932b0d964dbc942918322d66124547580fb01e165c54d580fae9e5234365932b15164a149d4847b13c2603c547828931e1603ea4686cb26562a2c94291832ae2277c4ed935108f62784402880b151a2a84c0798f327b210d421f919714423efcb8c90d326b65234ba7844d152e2a3436593a9033e08fc332866b21c241e4b0c97172c2e44649518a9903f23de47bd95772fee55747d192ccb1e7523436592851516460cab8880b154220145469253047e1994c79972302be059c54b926731322a6ac07c805151a0904545516b851211ec4f089db1536165c87c924b15325decc4d4feda65611ec7f6532ba91a4e5416892529fdb52348c18fed151e4cac8b5980f314e2a6a8b5d48d0512460cb3b86cb0cb22a6c2cb9006b01f523436591832cee603cc128fed151e55c49a8932b22d62a5ca43960d1535521ea46928513c21b2c8c19677301e60947f68a8f2ae24d44995916b290e199454b8289151a494cb62904926aa4a9495f8a871e6a471ab62d48d15ba2a3c14492852d8a3f648e291c721a64e447b798592e9a492a7ecd74f291a2a5c4f0843d2eba2a1ca35971131d217d4a4e80e901ca2a647ec9622a2d752344ee8289151a4a144b8932d11da176c56e916b03e64afc9aa91d325e253f4a6f8a9929f22a6a8e9ca8d1f7a090c11f8a212a4247548e9516ba91a5d3c88c985931d2492c2c8916aa657523494286cb265652348c18fed151e0a2436598252cee2a5c54d960b0b2e5bc4a13843d2cd1521ea468a9723063fb454782890d966094b3b85cb150e4dc4bae91c52c1a2a6a8c1d0e315160914ba7847b051e5184942937911ca2a6c2ce9183290e438c5458a9b2c2a167423d828f05a25decaf693591531521ea3088ed152d628eba7948d24b60eccc51954caef75deca465145a50a51eca1d5461ae9e52348718a8b051e11ec2cc946124b6509c8a28239048a44745469379151e4924942947b2e855186ba794610b3211ec8718a8b051e0b44122937922964a14c789610a8c311ec8718a8b051e0b444f0824526f24a14b085261ae9e5234547974128b21ecc9305669ae9e5234a7e91c722322aecb34951ca1c75234ba790e30b3211ec147946120ca509ca438aa12bea1e44418882f287a5fbc9ec82d1228a492ca498a2113de2a3411d9733250a2a1cc2c932d153653fc7cd9744a9275234ba782d5154220c43c7877d105e50f42cc82d12b1e524c5059007278e486411d904f151a408cb65908d123e557ca7087b315325544b2a5461ae9e521c55095f5106220bca1e85992fde4f6414782d1228a287c513900713de5182a43d74f2bea20c4bf793d9290e27848db9145143d46deafa8831105e50f42cc828f05a2401ca46847b2bea50f4168828f290e27849588a8726e25fbc7e58831105e438c2cc93d904762a348db8a2713de3f14547973924dd3f167e291c4a36f5d3c8a2587b828a5212a43d74f2bea20c441790e30b3211ecbf793d9051e4514a438a1f144244d4a13906513be637c547987b151a08ec94291b72e8161eea46987b2a95521ea46974f228a0b0ca4395f5106220bca1e90e30b3211ecbf793d9051e0b44803823b151a44e4c7589f513de282c95897b3150e4a0c9c2855b2372496ca0f961103e6619492f911915324e948175283951a0b442a798df24b65ce4b085139a91a2a344188a272272419481198df280a2a3c941945aa90f5d3ca4695f5106220bca1e90e30b3211ecbf793d9051e0b448ea9145144e44dc510913928ee401cc6f823b151e2a34ba996d32e3e521ab08d74f2a3a57b43db55f5ae9e5234afa8a9b21c6166423d97ef27b20a3c1689611107a5cec53f854f31c2429454c8a8f250a640499f97bb30b24252b08c6cb291957d6a4686cb13c22a6c871859908f60a3c168883d14fe42bcaf6989b233e154a7e2cfdd1f895ce6a46862f0c324ac45438a8f242a1e6cb9c95f52c2262cc4fb92831445438e415882521c54d66a46828f0766492c9429359244e))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c1e183c920f65efc87e8f3f2f5a433c008801505de5b9cc38820f24f159ae23d8cff2b9a071426392792cd55246adc92b0a173460c54390032c964a14ab687ef25b957fe9bc9285265a2a5c8c1956d0fde1f9c96e92a520062a1aa1cd1832b093fb67f688092ad954be23d85970a9d5adeb5b8a8cacaf3ba4915934f0ad6595a8ebd4a1151d46f612592cd25622a2aadcc9df13b62784c0b859b150629e48528a07142a285c54d8aa1151e11ecadc91bd23ae0d34a978a9728722a2c9fe823f100a1e6caff935f271642e483b949128b2432a8dec59b1506285c54d847b2b7246f4b2591feab734de487091af152e56e454551bd8b3629e455089db13c22a0c23d980d214a2a3c50a89dd26ca5b8c8de85650abe493c2638a8b272a4a94a1c97532cc2412454b8a8d087a44bc8135439a6b62784b5e90a5151e5d4cbef92a50f4a2a0c23d8a7915422a6c50a859b13be605c8709439272a1df43c7882d23fe6034b3293412dc6131a8ffd25b0766608c54c56e3a68a4d929a0d1d7068e4d0454c94792dc65534c7991fea45348a4a585029a00e40a27ecd2851fb15996c4b834d0ac24d927ecc59b08f63f6454791c72cca49a27ecc47b0b36460c402879b24de516cab689db0e3e50148f58a0713be4e843f251c785125cf279ac5150b064b0aa02c54f0ab247245839404ad8b1bdcc0b87b6a7531bac3da93a915154ccea3193332ad9521e77f92cd94324dba822c19d03466012825d25f206144b68968a86ac9f593c5484f85ac2a2a6aa56d80f2bda489ab8fd43d272a0a24b8f9611295a5d1cc0b848f1f0940969429024a09b0a049785047a08e4e0c826904b2ac1411e82390449fcb401cb4152ad8fd255b2b59ca8f15424b748ae96b32cf53ffe7ff92ac9fb73f6c7f24fa3a4425532b8fc431087659a2b8dd6f727ce4562a46c7e9265d41fe53f936ea9eb4de494294f52abe47acb895143a752450c54556b39542164c1e496b2b16f2a3c1689395100a55b4547940529ee49ba8e8d1d11e6d5b4e96a84c6a3434e5416891a0a4c308644ed89df13ba27849308a771506281c5508a9b2da662dc942907f27fa199414f8a8b0bb6172ca118a97150e5234550829f13b62784c2d847b2eba058ca0f971b24955b4e547824504762a2c54692bd2da61e6cba9971f2aa9557696e9002b16f4a14a1f954aa0ff4a145478a8d0f3641fa930d00b13be49844b68a8b316e416482b8239151e2a343cd95c2b16f277caa598b7151949864ef8a212fee498480f94272442121454c57f793ee41e4546823b2e534a14335554193c260f4aa08a9931e25472a35d1eb28d65164b9489ed154155de54793a10c8228ecaa5507f951e2a349c593a10c82552c83f97409ef3167454d548d8b362a6c23d98a9b0a2153a8b3d1eb2b8550cea1991669ea350cc7a8574fae9e62a29a0d34129194ac6958948ca23b4474a465677acee5232a68d43329a1583ea19960ea0ab4154a46512ba91a50cc89558d5a8666352c2ed74f30b956dea1995b6a93b5274a465313a6265232870d0e129194cce999948ca5ff4bfca46507da0fa5232a93d52729194fee9fd948c9ebf50cc7af52a3ae9e6172c2dd85b291940ee81d948cacc7598ca465687a8665a1abdad7b52919541ea83948cb13b6274a46581db03a5232a7ad74f29e94c7698e948cb0435d3cc105799af32523280fd01f29195d96ba79764acf759eca464f81a91a50cc7c052bbae9e4aeabddd74f2f75483ea469433241d5f9eba797e6a9ab50cca6a5243a866490a87dd43321f5426e84d948ca6e750cc9b95177a86645daa81d4332a0545eea19917aa9bf537ca465737ae6e5232c37d74f30dd552eaa5948cb207640ca4658cbb1965232c74d74f31d162c6ba798b0aa7354e4a4656bdad7a5232c2cd85929196066ba79818b05b60b4a465717ae9e5c5ac11d74f30455c4eb89948caf3f5e7ca4657c3af865232bc2d78529195cb6b96948caea75d4ca465731ae625232ba0d74f2e815d0eba1948c9f1b5d3c7c656d7adae5232b5dd6bb29195a0eb41948cac375d3cb0d5617ae9e585a969d2d329194a46a199290a9d35d3ca7454e7a9ce5232959d2b329195866958948ca8d351a4a465459a8b2523292ad25529194d6e958948ca54b4a94a4652ddae9e4b72968d74f25a14a26944948ca4bf497ca464fbf8d9652328cbc9132919557eba7955ea4434884a46554dae9e5532c79c90d291963c62fd948cb093243ca46516b922e5232a3cc5f529195c2e364948ca4371b0ca4657618c425232803c62f2919603e34c948ca5db1a6ca4653eb8d9e52327f6c6c52919592e365948cae672d24a4658178c5a523298bd74f262d561eba79586b0db1a04a46587b8ce25232ac6c6932919500634a948ca9ef1a2ca4651eb8cfe5232a35c67729194cbeba7932eaa3f5d3ca8f551dae9e5472a8dd74f2a354c469d0866ca657523488c85fb03f9568e14784852b455bd693e8a9aa96346248c58d19296252caa3aceff20e1614e88c956baad607e29cec5332739494eba787bb0f6e53a43b392f6a5c75d3ca469119010e4b8a97bd119257e4bdcaf658b5ae9e62d29b7d48d26de494c8719676acdb5d3ca4692bf2bda07cca8e9859010e59b42a75253a91a5d3c36591832ae24d449b7982524a6614ca3a96f508f64cac942931128d6) (ReplayFast.packedGroup 6 0x44a6144847b22513e1654d8f85150e45c453c936e9f0b160c7c28a8f0a2a0a248c191af15323d5c7a98f4d1e963d54c0b982123fe3cd4c6892652eae278495392ef2ae24684b0c9351228d45c654d858322e20e2c7c280492c3a61fc7b29609275e543400691ff31c65a72c3fc34d153558761a685831f0a2a3c28a8289235e2a647ab8f531e9a3d2c7aa96092c3a605cc1091ff24ca3cd4bab98d1234261fc4f092ef2c32451e8a390b5151558767c285832c1245c406880d3151e0a248c180491eae3d4c7a68f4b1eaa58745418f2b259e55c48d08a8b311a120c2378f75277a528c0079297061e5602c46ca8b1eae3d4c7a68f4b1eaa4dc4c4681b52ab24ef479882eb252d58767c285832c122a3c28a82892c2a11ec54594772c3a625cb789129087a50f4375926722ba451c3de561d9f0a2a3c1448583235e2a6428a847b312a62fcb04917101a60e2c024961d310a49941d783db2a7612b4c4e82eb252e3ccc192589d951e499cc4e90bb2a3e3f94a8e5609951e14541449183257e05940b68a8b1e56582423d941f28ee6304c4295f89f0b460c8b88f85151660bc55092a513c25864543918f24a24afc857518f95360d3400680e1275d49468b891831f0a2a2cc178aa1254a2784b0c8a8715360d347b2838b0092452488c80e12d3b2a6cc4d950c9ecb034c7b252a5a50a460c8b88f85151660bc5508f2b0b0246bc54c92dd254a1fa43cd956d2ae22a3454d939514fe524456d838b312e2a1ca0f969d060a4942952d1711f0a4a945454f85a30608fc546981515063e12952d1af15324b743dd89df28b243a44ed87bf257e460cc1792a515422a6cb4eca8722e20e2c1a692c5263e2a1c02480e1275e5434006969ca2e346bc54c8f4d1e963d4c7aa93b91eae30e49bc936f250a166c53c8a7f15064b746b18aa128122a6c7558f092502585493e918308f62a2c6728dcf29224cb4543928d2172385c02291712a0645fc6868fef1ae6463cb5d90c723d64f242ea92ad22ee42949628cef1b3e5e84c6794ab252235bca6c9229298e564c6b5944f29925334a678e0d29963884c18987bb0f6373c3f4879b2ada35f49ca943d29ae5bcca3a518fa6de29fc5418a9b2c2a2a2ca48859b14f22a841a698bf08f6460c9429379151e5284144851524ca141c95392ef27ee0ebcc2c824d225241248c78251310a55e47eb95a1020a561ac18d43b282e2864c188d191ea25e5aa3acd1928e94ab691392ef0e4a4ab2a9bc47b154241243f48a8f0512145484293032a6e0ebc082936cad3b61648a4548f93c2276ca5050b995360d342cd9651151e573467f8d0121724e54a47969cadeb5bd47d88aa0a35f46bc10a9485151546be8d7847f26de166cb3f8a8b290b4dbc53f8a9b076652128d7ca8326dd46161449668b123598cabe5485a6de165ca42834d312252445418a79150e2a841718045010e4ebcc5f934d21fe27848c296f6a90b165c8fd847f069a521454382e3010e0cc48d7961d239660949f096ef2de23fd421e978b21a546be543965b08fe0d3404382e306622c448d78f571ea63d347a58a7f14f254a45508fb523065e0498b934d029a2784ad6918522a55216a48935b13c247ec23f834d290a58748e598252dde5af4b7190f9154260bc547578badee5e2a8d7d1fb08fe0d347ab8f531e9a3d2cac7838b07d646bca428a8714fe29e4b2d82e3010e2a841989183269a2c4498b89e1029a4614a5a95ad22a563062c096ee9e572a0c79557819f2629fc23d83b32f024e548428a8f23066304402964b2ad9630653f9491150e2a0c23d83b3068e166c9b283cf07a25e04107821d010e50341e183c9219e63040eb955b05e2460c6e790851b3e41146728a8f2d765674a81917f21fa4f248bb8cef1a1e5a8cc678d751ac635bca63944f299a59ac0ef8d191ebe56dca6194cb28ce52f49b58e0b250252aca6c96fb1c2a56547558f0914f249f45468d7d2efe617cb1c96b528a24a54a6990f52456090c77f555b8662556c8a78f44aeff0ecc2cd8a83068e4d94a488a87281a021cbc083c30792433cc6081d72df6411423d977f1f861224266850122aa56bcac4577f9afa2a3453f91831b9e2a0c23d83b3210a367c1a3904519ca2a3cb5d959d2a0645fc2cd949121fa4f248bb8cef1a1e5a8cc678d751ac635bca63944f299a4d941e183c9219e6304b35978103be34647af95b72986532ca3394bd26d6382c94094ab29b22a1ca06808703ae5bec70a95951d563c2453c927d2c725ad4a28929529a643d491582431dfd630653f91831b9e2a0c23d83b3210a367c1a3904519ca2a3cb5d959d2a0645fc2cd949121fa4f248bb8cef1a1e5a8cc678d751ac635bca63944f299a4a04a5594d926ca2a1ca0697811d563c2453c927d25b6610492598c12efe47242b28501316e3f2c77f8a8d1afa5c74b1c922b251e4dcca679229299635aca338e0f29ae5644a5e936b1c1643d4a6992952d6a514468c930703b64a62b5ad3c926e652cc942925d2d693e4e7c980e12f595e0653f83b30b362a0c1a3936507860f24822847b2d2e131c9f097810ac24b0ca4892791f9614045438163010e5034b7d8fcd2b1207e422b8f7b2216556c7d091549f9b2a1c0438a8308f6166c98381df03d25a5c26393e12a1212247e690cea08b2a0c23d9044a1fb2a1c1a39365281a)) (q (ReplayFast.packedGroup 6 0x141c50c90a5151e4bfc3cd9828a2b72a64bc0934ca04341fc548502ba50a30e46be8a8d24b63e74aaf970f205640843f497b722b65a6454787ad2026410cb2895c5199e483cb8993c120ae5ea2812c38f26f2409281fca91272a40fcb259842a07f2a6c1d29395152240fc7ca8f9115424db488791a1310a55b453f953b258627849b2928525de4994547934d0fd24b7454c536595360e947ca8f9126da12c49b2510f95363e547c88aa126da0e949ca8a91207e47ec88791e114fe4994961821509622a2ca9d982b2a6a475497051e195224784258953aa07f2a44289903f154229e4ac2522f999e333491793309f0b45d4a40829522355ade9ee96b6a2e34a148b8579f94fe4dbabb0d76127425e7cbda4f41a62223ac332579f91ca5e7a84dd09b16c25cda84dd09b2e6a5ccc8b85735a50a45c42cc973713be2784a1f97352e820a1423d9426aaef2054abb8f40a2e31e6c90e5735b1a64a14c4489df287e4afca2c9717265e446423d92a10ab21d648e49734a2232a6cb25936f222229e45505111a6de29e48888a8d22e23e141a394092e3e4dbc53f8f09047e090c6728eff245651047ab92af24c944469b791111ea64a1423d8a7f210a2a3cc6b8fd89ea74a149b791ff1f0a0f9c1ec83e3075e0e9492d971f0b363d4c23d926f214e584454798850a2a47427c2d4092e3e4dbc53f8f0922e211ec8888f852d66496c1d983a5075e47fc54c98051dfe4114915944119ca4abc9428f5324de429cb088a8f310a1454c3b4f53b0b22a1c02089df291e2a3cb8b945b21d24afc867931f001a4522957c3b315320ebc92d91111f0a2a347ab82890a2a0a94a479877952e25c4942943b30ee4b74bdd90492d064c0ac02d71f300a090c546540da81a035479b5805a2e24dbc2cd8a7f300a4a14901580588f6460c402956d272a1434c0256b3a2225acc81292aead675acc8b8847b26de29fc8428a8f0b365c7ca048f092306444477f9045245651046728f57100a55b49ca84c72dc6634a7abcf851c2a460c6e78d9f26de358c9408a8f2d765674a81917f1eae3d4c7aa8f4b2222524494693c922ee33bc68796a3319e35d4a5594d91ade531ca2794cd2b2a38ec54c927d1d5645c454b8a8d1afa5a049479373299e48a4a658d6b28ce383ca6b9125297a4dacbf394b72f5e63c471597211a322224b4995b122f14abea8680e12e3d5ace9b7971f2f024442b8fd1111f0a2a5c9bc92852659480e23d8a8f0512480c8c193f3210a14544f084d125de496c1d9971f20922a64c2196b2ad4b2a64b5286eb31e24332888d17115160854755936f230629fc23d8dcf1e12444477f8a79154248ac93e92af26f24a14b918289291e4994870d25b2c215c8e7c28a9726f24dbc9428a8b11da5c8c8d88f571ea63d547a590e1251a45c48a58d191872166c10a8a7915425cac6738d63151e367cb5d969731a62a346be9601087e5a1c921965d21a55a5e94293790b3627844ef97df30c250fc8f5971728094abe9b7859b151645c410a847b222229e4550972b24fa3bfc53f8f092456460c6e78ce71d56358c7ab8f531e963d5411f92af151a35ecb4b843f24ce131c1a38a991c7659045478d9f2ece5aec869959d2cba1444a81989b13ba56e4c06928d279243ecc808d18ac834dbc23d926532025e52933ca8b22224dbcb4b8191087e45c423d859b14f22a849578047042a5cac53f8f850912499cb208289214a523c93291c5272649141d796c522aa2a1c26e800f2b4a55ec8a89049252e448c9775641a6de444453c8aa115165a5c21f917124ce12ac9ec823f151a11ec2cd92af008e49f453f8ce71d563e1454b8a8f2ece0eccb2093652dc6635c1e4944524bd5d9e5469767151e5aecace950319ae33bc7c28e152306373c9b78d63220e57347f78d73250235eca5494c529b2367ca2794cd2b2a201468690e51dfe29fc784917114f248ac86b8f571ea63d2c7aa8a991c76626c50389dd2b724d7c94693c926e643ecb5c8d192e4250f486a956d1fda1c3c9f59606b137634c5475697a6de29e45508a8b047e2a348b8847b0b364abc02382152d2e55640c2989b151e4d7c50398d2b1372a6423d8a8b042a0a24932977b313544468b88a8b042a3e1454b911115325d1c5478289049611ec54582152ef64de494298192782465cc7993a12be22a32ba3d36f2e8e29e4550574799ce5aecace950322fe45c454582150892444454c936f14fe3c248c18dcf08f63aac6b192810b363e1470a8a972e565d1cb8c824b048230e49bc914b151a35ec94298d327c6444c68c976727824b74c6b948722ee4dccc6a8f812a9218e4b6b94a12452532c6b993ed2362367c6b594ab2952574ca6b94d9289e3ce40c294cd1bfe4d7caca8e0d28ce296c8385767999e33349ee818515153e06acd950319ae3e046778d0f2ece46347a7525fa246605c92f9299150e43ac00680872a12433ac24d16b3092276cb7489f714ae5cb49ea90892096427ab96d183223263c4b969159214e2a3cc079814a13f276c84490c92076427ac24c9db2dd227dc4fa90f7242a1ef4c0b925f151e1e743e38a87309250e4a1e91592232021c54c93a52182295a8b8ca8326dd3e3e94293c0a4ab2a3c144851524aa3e3a7c2cfbf1f0948c68e49065164648c27c2cf85154229e49b7578388f6165cb0697832de1) (q (ReplayFast.packedGroup 6 0x277cc70928b20ee45a4a20847b0aae48c4a13924b0a320f941f183d71f2e3aac74f821926262a8471d8a992ca2563c81296cf24ba438c6e89423268e520414b82952e922884546975b14ee4f7477484c327c2131c88081a325aa5584a5d94df28521bacc7896a50f0a1d949ea9083a1064a24b2289232f3552ee6b192811af652eca6c959d2a062a34b5f8fef1ae652a4a2794cd2b22335c6728cef1a1a2a5c70b838b1872093c9dd82532226569c9b9849d2d723e2c7145077a4ba2a3c81296cf21c6523cc3cca8f051e1674ac7920d14462a848ea94810a2a46b41eb83df2ed23cd4a1181c91f323faa92ed28524b94aee95d9221151e0a24b08525d95225b3cac7936f2c96166c53c903f154211ec92e8a970bb64cb43379781153261e4bdd92dd20ee2a3c80c92210512523cb08525dad9e4094ac78a91226a4dbc541847b14f22a8493e9491150e3aac77f8f092456166c81f964b24ba358c9408dcf25520d341bd838b07025854c4b90b920065bc470b86652f86339424492dd087a0c4c2ea959d2d6e49fc6ff950322be335c83d8d0d1fde33bc9e48d731a124dcc8c694b31ade462ca638d6b298a5324a6c94c12b2653347068e212f6e523c5478d9f2866533c68c94cb30f6505abdbcd6329ce1eec68c97b728655b3eac78971152e0e2c94296cf15224dbc9bc8a1524455b3e9ec9648a04b0e248128a972d9e2a42b3cc6ff0e0e11f4833967921f22a628acd159305a4bc2abcc1032af15eae2c682ab2f55606e043834730364562991c07f26454be654586ed25f15646ac89595309a38328fcc23b1521621610c9884af63176cbd85311a62247e483497b4b06f400c54b5765b1e25d92b92d725306d40fe10a903eb10b085481fca91207e592cc42503fa07e2a448d08a8b272a2a6c91b8a8d287247eca1d956cacf74bbc3f492dca87747ec53c8aa114fe2784942943b209259ec9328a8f0fd24b748ad567ba3f62a8492d8f9d0a8e14cc9ce955f09da1fa4b3d503f9522468457e8a79154229fc9ca8a9b246e2a3481f943913c24eac54c964b250a50ecab692dd20921fa4a9b8a8f09da0a2428a8ff31f3a59ea8d0d36f152148de548964b15224e5454d9237154240fca1c89e122224684c42956d100a2a3c57e821d041e518c144926524b649acbf8953b23a2125cba18aa31ece4c12911d223215d49ae54781b3277e55f43de810724d6547a81fca912c962a4481f9021287227847cc92c3272a2a6c541821515163394a7795ff14fe563cadd907d320a35ec53c8aa10a2a0a2496d8e3b153211ec92483d72ca249f477f8f0924563aac6b18dcf310a55b47d3938d100a433cbe18a231b424d74bdf959d12ce5b0c9e4950321f5641653f8a791542145414492db153211ec92483e32b1e0a94c828fa723aa433c511937d152e0e2c9bc92852e6e495496e507d95222a3c83e946cabff2a4454d8a79154249f453f8a8308f63bfc784922b1d56358c7cc958f13c2373c5468d7d2e1e57fc61c9379250a539c857943b2ada4cb481886651a321c8454b902b199e42e49328d9f241d57fe5468a791542563cbc0838b15322a5c4b88a2323aa641454791c9a50a5eeac82c47b14f22a841448515054a64149245029a32e40a2961d36f152150e6548979f272a2a44a1c8aa12c96610aa1cd4a1272a2a44547943925862a0c9b7543994f2202ca1c52c39522408410a8a8b29de2a1c672820f043a2a3cb5d8d9f153649f47848eab1ac63bfc6e7922b2586472428895ff21ce0ebca9781df038a346467f92ff18724de4942932d152e385c1c0834d316a54a4c6483d11ea14bfe6e78d9f25fe35f45488d63151e5aecace950319ca45fcaa48d732952513ca66928129765364686944b1ade4a3ca6794cb1c1e5644a33939520422a6c1d790e71dfe3c24a04944124562a2ca778a871fda49f45468eab070a3e4ca878a991c760ba417b8a97245e541c66b8cef1a1246246b594d7297a4dac7058fab24f64654403901ea9df592ca4891a0abff40fc97f8a8d272a40846be8a91042a2a2c6728eff1e1248acb8795ff29de4b0c2888a8f15362a1c9b7964b250a5e04ab68a9925ba1fa4c36943b142a277cbdd961707160d34bae90e9317e5034867958321a557fe6cf8a8f15222a6c93e8eab1ac6373c61c93792bfe4dbc942956d1a025244996925d150e2a5c801975d25ba5adc3f4920f282e3462961ca91042a3394545847b1b3e2a3c54d927d25fe35f45468eab1ac640fc6e792c30aae496c1d781df038a5c3c68c8cff247a2a1c91c8c3929ea4a1454b920f24ba5d74b5b523995224e5454d92c3247a2a1c97f847b0aae0ecc54c8a8d207e0ebc0ee81d7041e087488892393102609c09a83db302254ec2768497263e433c551801301ba452291ed64b23fd48e6548855703ba075c961925b042a2a2c107821d151e4e5454d903f22222a1c9b7964b250a6214ab6955f0fd250ec50a97bb0716014c1a691d124725034bf8801322914bfe9ca8a91246e2a8497f923d214a2a3c402964b2ad948f691e91d6a5ff5e7c548533395224fcc9998556abd3419c3b55333a6661d6caf4502189fa2a44810936f272a4bfcc4298432ada141c50c90a515362a3c10a880515162a34a488243150e4a14a1d932d2a6e557454b52ffa0422a449bc8243151a092c545936f104e) (ReplayFast.packedGroup 6 0x2a3c142851520ae416c910848526a251dc545976d215d5c2614f82a515222a3c8f59076a6a34d44108903ea6a34d4411c8a90a6a30a24c0c936f2f3e5dec93285432149484e90991fb26a22a8482b905b24425c24942957f2e822a3ab84c583153555fe9428515051255fc23d94772c2155fe10c903ea427484cabf91eb20ed55feabf93512426460c5508581207e11ec82b905b24422a3ca4792f6a4274d445508a91051e0a7cb2653519ac64a049a88e3b1f525674a819213152237441479709187245ec11c918115163394aa48cef1ae63de4687944b1ade531ca6294d9296e47ec10c959ea96f4a14ab7905720b6488482996f51f525d047558a8f1b425944a278d09299a4624ac88d6b2992533ca6594b726d652f47b9d4d71ee65352ba0d05320ae5d02b84d21304762a42c0bd05720b648848f59816a427484c53d936ea427484cb848a8b0472423a909cc390476423e5488a7926dd5c26abf9709151e0a24b288da108f6358c9a88fa92b3a540c82d90532dea45ec8c08d0d211e2a446e882190b32567c11d823923f633949428a9b19de4cb4c538a971c2e5e0c9f29371257e2a1c2e5866d2a423aac9099454a11f29e49b75709a0ae416c91091eb20ee414c82b8a91051e08642cc959f23f64d569429740b02f51e4c0b954ca0ef592c83b52f7b0324bdc857557faafe4d54548557faafe47acbb291fb31e2415c82d9221250a5472bb2d183151e0a142cc82192b3d5506c78905720b6488482995412ec955fec78905720b64884942954ca6a3415c82d92211a3263c4c0c9350a6ab415cc78905b244260629a8cd1931e2415c82d922120a62a441479351151e0a5411c8a8b250a1bacc2e954d26aa55fa9a8d8f120ae416c91091eb250a5532abfd663153655fc2ce81cb28595506b99954cad9b10ccb66547ba8f655049a88b01048a45d45468a8b0f365c2484789dd242e53acab996951f0953aea75824515161e145809175151a1e6cb8489dd13b6277c4f086eb0f7e47acac6940128b24054c7591e525a64e2c83992bd08f65c3295ed175257a099c14d92c7217a411aa75cb0122ea09145458a8d0f36423cb8489dd242e277c4ed89e10dd61efca75969523d6563480a876b20ce2a6ab4ad175100655cc51c9694a6a35504a3d8a91287a4d44ac29333151a08fc54586eb21564a143db5333952250f4a3d93512b0a29e45508a9b150629fc23d92752ada44443cd9333261a2784c6b8a87240e53dc95f875b2ae6098415582a9264607fac6cd8d926cd5506aa0964b28f62a445808a8d21363e8c54691752e6e62244f089df307a190496382672a953e8eaa0964b152251ec58097331f462a62af4ca8b31e257a4a954fa3b1e22a34b9b89df3112190431a8fa2b1132a34b9b89df0f3662248ba90b727164734a40946b21955506a3d9541152250f4c415541a8f62c04aa08a8ca6cf0ecc1a3847929f2153c92b84c726ce624aa3dd47b1522508c8fd984f151a08e454594e715364a14c28847b2495613ea3d942323f6593caa08a90ac934f64b24506788fa419cc275541b1121e6c94286eb151644744f089db2a8250fc4ef94592e2e4cbc2aa8759100655a440a95d6a8f750f49b78a7f14f22a0c5508a9b230611eca3d88050f364ea4999956d248a278428398d7295a53dc97692072e121d6c3b486e70df22a2c4019615152e4f5484490c920763ff49fd547b951a51ec3758a8b047e452aa3dd36f215e42ae54d8a7f13c242aa9d4d28526f249bc9d4945aa91b52343df530db02e4c329edd5bd048a2a42adec9e1287a460c4ed936f142a429454795bd2fbe2014b25956cab7b50f4ade548395165c349d9904729064f6aa74d43f29d251ea91dca8b0dda48ea840d081265d5b3eb67925d21c663844ed97632aea47e410c9403242a2a3c8f882852c9d500eac796cf24ba438cc7089db2ec655d48fc838b152e5db454c9403051e40a4add8a8ea3f347e45465575a04a563cb6798e113b6287c527976324ba438ca019285151e426c5468b0104320a3c23d942d2c21500e812925d31c247c4ac796cf13b6288c8ea920d15425d8c871821905025934a1683df07ca44f4a019575152e2a1c942848f2cb64b8cc37904c9f4751647d1559f9602508ac70d25d0432446e92e828f0b3a5b3c88d8a99090a638496d89e1233e567a88dd11b30f24974147859d2b1e4094b6790e32c7a414487389df200e40a48cb94ed241a288c54b88492e4a475480b913f161a563ca11942d22c60f94b1798b131ee446487f563dac7a446c92e828f0b3a563c81296cf21c64a2c14d851528460f7c1f291ad1e6a4754c7d563da23661e492e828f0b3a563c81296cf21c658f451195bb151a0a7ca1696eb1f2d56ee812958f2d9e288c92e90e30f3656ec4fb94590f7a5a4c86591750faa50b4b279728ac7b61e492e828f0b3a438c4ee847b2462492c1f29423160245d4546954b0f365d4c4fb98292aaa2a1c95e963d26e15baebfb9458a23761e492e828f0b3a563c81296cf21c62a8490689dd251611ec918924b07ca0864a11917516022a343cd89ef2ea660a488d96eb2aaa2a1c9c493709f2f50b483bd28525b94a2e23d925d0b3a4094ac796cf241a2784c3c828f21c6155c925826707ca0864a115879a4ba0a3c2ce8f09204a5b3c8718eff151e3684c3c89e113ba)))) (q (q (ReplayFast.packedGroup 6 0x2a3a8f1c47b05121454c77937123c606b47ff56c5a3f611ec2cf9285310a402c548936f259a5e7c5418a792de62a8454b920324de2a340708241212e2a2a8e3d5a3151964068058a9126de59dc547990124c94fd66e791831ba140fe168903ea2972bcc9385697ad2e5b3c5455697ad2e452c9fa958f238e5a5c8a58215071e2784b628a872cee2a3c28a82890b0611ec1c58a9725d249d4b9592b328c244447cc93491f96477c8ee83e3153249242a989a930913f2e547821513c24f647e5819114464714a7191d503fe3fac03f807905562a8ab4bd1c713c25a5c2c18a91044249c489a8a8f31a62a328e3d6972d9e471ca3d513584722a42a3dc58315162a44147947aa38f5b3c54585832b1e452c23d838f07162a5cb3b8a8f2942471c89a83e326f951ee8c1822124e251ec547569795c25a5cb678a8aad2f452c54882392d2e4a148a58a9107ca47ec2c1958f151a46ec335864125462a6423c919913c25cf482d8a8eae7b0a14b9e5199ae861f348cc919cad2f4a148a58a9104420fa41f283df23f6160cac79697151a46ec335864125462a64a7c8479222e4f64b3b8a8f050a0a6c28a924b28e15a5e8a58239152149c6548828524e1434647290d0acef59dcb4b8a9b2ee62a44a1e859720122a2cc229615152e56f49ed875b2c762a34402879b24de55b4a3d94f7051255cab1dc23f30894f6e5459215047e2a32804d77315365a5c3759009308a585411f8a97151a4f6c90a5009aee62a44375967708f62a6c2cb93b3287a4024b259285320258ecab698f1291962a62d189e116c211ec14798a8aee72a6c2d19677051e51eab4bca9b0b2e5a5c9b7967715220a3ca3d5697acee166c5418a91051e51eab3bc219207e166cb3b50d1a50a23ac86855a3ab465a5c9b7823d1521568eb4b95a326de2a42b6dc289090a53e41a385972db5568e54d95a304722a2aad1c59d2b462a64242828f0766492cb4b9773152e515cb0c8a86ad2f5a5c54d55cdab9a41eca685697ad2e568c54c83b3090a29e45388a91051e54048cf9256ad2f568c54c83b32d2e2a4414795012d922a2cbb6931cad2f2a84ad18a9907661214abf8a7f24ca4de49a68a8f250a285cb4b86652c762a2a82dc2cf05920b4ca3d5081a1025472ad1d5a315354616219843d2309568ead18a9120ae416c910956f31e24a147d4985d23f65d927d4d1eb2a99568e82b905b244255bcc789818aadf55bcad18a911f5229e4c0d8a7f1e1248ac77f847b0b2e6214a438a1d2de62a5c121905720b64de494292ba9f53568c9b78a90aadf568c5488a8326dd568e8c18dd1051e606c2ce95a31c763464ab7905720b648847d4959d2a06414cb7a90eb1ac64d445478da1052a594411d9115187235cc942954923f604dc0a38219047a08e48bd8eff151633948c08cef265a5b3c68699071a122a5c70b8d6f2312531c6b5944f29923dcca6694cf297a532c9b594671c1641047198e2f230e536c8b6960d1f923c248798a771d562a84a048eaf0a2a5104b2f91932892534c756944d232238b470c8e052d4e3ca49f393f32ed23e741ed83e7273a5c3c867982b0466583cb8d93031ec24592879d351151e086482b905b24420a3c11d95a32a9247ec11c8a8b250a4cb454b960d2d9e051c09b938f21e55c6e9f38a9731de5c6c869807926e20bac7e581a91e5d63be23798eea71f2a5c82b905b244211ec1a689d3138e4e3c5439371035206cca98908b2a364464b669158aa632a5ca9893832e4a4464b689158a71f415c82d922128f24e3c845951eac1b2a3c147960d228211ec21e9668a1e74d44547821904722a2caa491fb051e08ec942932d152e43cc91d8a8726365e0ca08531ba6a22a3cc0d859d043208f411c8a8b1f5255bc68c95a31c7655248fd828f04764a149968a9721e648ec543905b20a65bd48c18dd11b42358cb2891151ae65674a818c3922f646046868ce519de641c6b794c7289e533468491891ad65324a6794cb28ce38cc8c38f73297a4dac8208e2f29b645b470b8eff028e04dc7e48f0926362a848b493d7288211ec75594b926e23abcbe081a903663ab49dc96c728994c6e54782950b3a3f2411e8239151647ec147823b250a4cb454b90f324762a1cb678147026e145423d834d291e4dc42a9931b035206cc1ed91a30afa471425782eb1e5d55268c1859d051e0864acf5351851e460c2ce905720b648849aa82192b3d4d56829905723f64d52ad1c5972b462a449a89549151e0a949b18aa0aa93568c54891eb20ed4d46ad18a9126a247ac83b55a3ab462a1c580981726a13eee10c8fbaab47568caa48a8f052a4d42aa4ca8b250a5b3c82b905b24425d048fd94e0b037606caa49709053e2a8453b981b2e120a545479817150e2a6caa4859b242611e41a39541051e086495c808730ca3f3cba25541b0365c2414a9541151d5c26548981b2e124d8c5505549aa924dbc54855499602606aabfca7915425e0411f8a8aaa8347acaa0581ba0ae416c9109285303647acba0907723f62a4454d859d152208641479422b037484c9a8d35115424d8c548859926a22a849b18a9104322a3c82b905b24424d44550936315220a04942942323f62a6c24283b3249658429b1ca7926dd4d46547905720b648849a8981926de63c4a3c859b150e2a6c9b1847f310a606a9a8ca910b0a) (q (ReplayFast.packedGroup 6 0x2a84b6783472afe54a62639529268a4d328b5d25b25d22a1c9b78b4f2f3e50f42cd903f22222a6454d96cf08f629e49d9926515422a3c8b59371305a07e403c807f250a5eec1a696ef264a54a28b5d36f1532465c8b5925b3202499454796bb1dfe3c2453c8aa11b3e2d3c91598f32d6254349428a9b26de4994547979f08f6166c81f93b3243954369b78b4f08f6166c81f8a9b24ea49f4bcf96cf1d564ba44188dcf287a34646b19111069a5bbcb7896152dba543424c8ce5035e5b9c61c95cca43b5eecbcf52e9a6de5244bcf56dd887a5b72a2cd45925b945a6545979f15220914bcf8a910b3245a49748a8b04424a1490e974328b64afcc4f828f08f65b24546985b13c23e32c4fc47b2e862a2cbcf92e922d248749429677151e0a24c4f98511535516eba18a8b2f3e4ba48b4921d250a5b24546945b151e489ca505743ae8642bcba192e915165e7c8b4921d15225cd41478aa1152255dc4ef89e1250a16641108239151a50fc944847b02ce059483297c527262a1c21a981d30c24e84ac788ed2fd261ccb4884ceb03b059423d8aa11536639454c981d2c364b2454b834d2c2a58cc53b89b5270d4a264ef89e1250a4a22b9ad2e913be2784ba18a8b2f3e45a490e928515221664b9a8239151a50fcc659289a5124204bcc8a9ab1975e7c94292e915162a442cc916913c24874c2d5735af3e0a3c5485743af3e2a44545974304722a32ba1d2bf15422a2cbcf92e922d24874548859913de5d0c4f087b12e6a2a3c14498cb1532639454d58cba5d245a4bcf8a912e6a2a3c14489df13c24a14a1f8a8b243a166411098cb25ba4204a8e98e9220a496ca138f8f2ba258ac2398a97047211349f4574395424ba4bcf8a9122d22a2cb9b8a8f05122a6c942943f04425d0ca0a914514ee5a2490693d929f22a64c6592212a395a264768a9708f65a2290ed2851522276c90e90f7257e57cc5508a7104722a348b8914505122a3a8a2d285044227bc8a294e9144e5ba454d958f319652749ec912d153157ce94290f7257e48744ed8a910b320884b648a8d22e250fc54782892be63f24aaf914511da11ec54d9011152d557e2cc8a4f15365474aaf91192cc6041495090e711d645cc9b6969730a254a28b4d79f22d22a2c548828f1522163c8fd82212d925934546917505362a3cb9997370f36516c54d89df08f657b491894272a9a407c8b35169af3e2a445458aa12aee5e7c54885992f3e2a441409169154247ec9748eff15160884acf9423151a45d48f894812e663c2454d8eab08f651048f3940f13ba48c49e790ad31322a5c47692b72dc2639a856ca8d25aa42b43ce87bea81f503cb7493e3ac2a2a5a8f3d2e908f62a2cbcf8a9104420a04acf8a8d23ce4f8c61c959b2a06508c14b8299290247c48ba8d631af659446e88ce714ee3ba4b0a98d9152e385454c8e3b11da5dec82a91e92fbe5cc4965920d1b42155c2a9989527b24df47ce84cb2e7e3e241a89313222645dcc6a917f215a51928bfcd632b36540c8bf8fef1ae64a04a5494c529b2513ca66959112ca38ec54c8d0d269e3ff48809721217e5ae4421928d25215f7ebcf8a91290245d48f48a8b14ee585470a8a971dd23744b288ce7151a4f8cacd950322fe3fbc6b992811af652a4a6294d91a1a11ec14b829923e20a0411089e113ba51dc50a97c52fbe097c13391131b4245dcc6a944f1a12641ca668d6f2b224a3ca6794cb25264ae42658f89243e0d44543928d02ca4a440ff98af00f235ac55194d7008652f4aac936b23e65b02949d79f1ba2339c5458435087e434c94990e526e6551cb6057df851231449898263075e1552abbca8f0472447454689df2aed4ba6545979f048e2a42be2c2892f895e7ebcf8a8f25d22a8453c936ea5d3523c974579fa5d2278454589df23065e7cbef879b2566416482b95c3047e3db4942943eafbf2a34bef950aa5674ba44ef945913c24acc4ed847b153650141d99077153141fe14481fb04e2155a80fd059203d5e7e97489e115162014bef936ea567166c9b752e99536640497492850f764dbc2cd8a8b25664de410a979f14f22a0c8c1847b20fe2a84b448a8d152e568c9e088ed203a46c4b0093d9144641e4c818a9907664d32974ca8b250a4ba4937823f15194ba6974928508f65c0c545936f151e0a243dd904908f64acc2cb8215222229e454192cd29c22a84b4483af31462a6428a8a9720525a0ca9c9303035206ccbd5502991ce40a2974d285320211ec54592b30b2e0854ac7838b152e4ba47e08a8f26de4b34bca83e327c13f06545926f047e2a32bcaca7915425a5c53f8a8324ca5e5485283e31f815c0e94297029f833f0493c5703828a47ec2cb8a8b042a5c0c5438165228641fc11f8a8ca28747ec8a18a8b25c64bf48539504ae07050c09a814523f62a2c10a91110b2e450c8ff92b32a0a5c0c93790a720fe2a8454781fb3042633454c5505951608fc546507fae06429c7c68aa0a59b499411f8a8f24de2a3286dc35100fe436ac80d9011535525e4ef90aea4c31fa493059018b3e6404545949726de4b3483f824b26f22a0c53c8aa1250a5414901590188f6167cc42990120164dbc9bc8a83212e63b2805d00b15216406c80900b15216406c80847b0b3e6214c5390252d8a4dbc83f91bd150629e454396f329c22a8454c91e32392) (ReplayFast.packedGroup 6 0xa3c2cc89e108f660fc54c947722d25e649ca9285265a4dbcb2598812e1a276c54d847b051e49341d789e10b324dec9dd92851872277ca47983f15325e649ca906528ee509c8ed8d191b422a84be296512bb645a488d93b31d563c244ee8d63152e0d349b88a8728f21bb42e595192a4240e4b06959f28463cdc5468d7b22ea097ca4097d322564e449f298632cae4e8ab06d88122d2276c2cc9799272a11ec54d89e1051e4934a3b97c526e22a1cc1f8a99284e172c9429479152e446c8fd8147026e547c882938f2c194dc69b79881152e4dc4bae9428af334dbcc4089db13be2784bcc828f15361674c20916915325d4c547847b04324934a479477284e4194be293b323b65dec14a823b2b3e50b484b923b21a62a5abbdd36f31025d4cbcc8a8f13b6640454d859d22d2277c147847b249a2784c208a990432523ca3b942720ca476c55093b32f8a2a34bbd8a77310a549c89b8a97284648ec869ca8726e25d76bae81ad035206cc86984332a595deebbd945d150d5dee9b79881153616748b4828f26e250a4bc191fb028a425c54b51dbb1024dbc23d8a9b0b3a45a414791db04724a14bbd9615152e4cb6a6f932d23f650a2bbdd36f15422a344f799011536476c942977b276629dc94e92b72e2244dcbf48a97285a58cca8f89b5272e42a4b0d872326216386c408a8f153645a4c7098df1e6a4dbcc40828f15361674108964f24b614dc9b7988104224a145478a9b0b3a45a41479423285a065c0d181a1028e04dc1f39097287e4b7cab28a9727de44640e898912a355d4ec408a9b051e5d4c23d9230aea74dbcc409799153616741479753151a605c23d8219249a567c1f391fb23fe2a1cb1a8fbab02f4dbcc409753151a605cbcc89db1536167414789e130822a648b489df08f608649269477284e567c8fd91ff25a22a1c47292852c6a4dc496e946904e24982ba9d79928b362049b789df1536276c2ce828f13c2610454c945922d25d4c543879b13ba11ec10c947726e25e44acf94291eb260a4aaa8fbd1eed5166c4091fb028a4a14a1f9458b02f6204bcc89db1536167414789e130822a64ad198f3302e2a349aa8a8723d64464a7f988115360a3c23d9230a9ff62049b7879b1536167414789dd08f60864a7f947726e25e44a148f58a3d762044ed8a9b0b3a0a3c4f09841153263cc8f592852a995e66b3b988113b6278454782892f321614c6f829b0a2a15540f2985115355e66c408a8f05125e64c80921b31ca45a423d924b153608649d9985129022882c72d8812436276c4f08a8f1536282c55082892f322774c80916908f6639410c924b284e4194c289175279e0a5489b8a8d23564b5426596ef03465a9454b5851a6de50b49429850a4371664c405799af321bac8b45799a6de62042cd89db13c259dc5478a9b0512281c50a89dd22d26394bcc821908f6637c9259427154229dc94298512a9a47ec90d970b2b3e41ac54697492a56404454b90cd0bb653c2a95d88108f6637c14498e515325e648b4952b253657a4b3c900d29055a2ec80968aae1b640477f514ba6de452cc405137a26e6202c42d36f31021664c42970d2c9e44de8ba829529024f3c8d5913725b1592e9b78dd0b1032a449b7ca9b26de620453c8aa0b1034dbcc40964b14fe5282b25d64b2dbe5e7c9b7859b207e11ec9d99491150e460cc21967731025b3cabf956d27ea30e4bc0928515324b748e487e9312e0d34bae87bb0912507ca0696e330b255aa9fad36f1b3e4fd46b19843230655fcab688052d765b7cbcf96771a3262049fe8ce526f229fc96297a10b3640fc23d93b332023bfc53c8f0924565244755927d2b9a5b7454b90972f02472454c56dda6de166c81f834d2dba5bc2bd0d5a32f414de6c21957f151a20148c1964b2ad96206c21988126f24dbcbcf96cf13c211ec2cd903f27665384be5925b0a8e4a147df9610a9c34dbc2cd94e115324724bcf537993c25e7c9bc9737151a568c958588193c25e7cc2191fb31025cdc54695a325616206abf936f31025e7cc21859b304e2014a1d8a8cadbf2a0c9b752b1a30655fcab689e125622a1c94296df2cf65c4cc1b5843a50a4dbc541984326f247ec547936f0b3640fc888979f2d9e29e453f9491214a49949538aa1051211ec54392ef27ee14cc0fd9759314649d486d904903522a8cbd59578b0872a3cc218aa126de166c81f8a7f051211eca508ff313c24382c21d57f2306610a93ed36f153649f453c8aa0aaff2a6c9b78b4f2afe11ec784916b25d22a1cbcf88311b9e50f468c882d1ac6166c81f96db18724a14c808eff14f2425c7558aa124562a5c93e834d2de2400cb0a96dd230a33945478d9f2d765d0486395cd2d621c94a4b56dba6de11ec2cd903f2db62a848b5943d2a522a3ca4792f6aa534dbc5a796db15425e7cb67847b22d64ba4543943d0b3640fca94834d2dde5bc4244941f087a6064a069852aa534dbcb6d8aa12f3e5e0454c847b0b3640fc9d991c92f3d5b6e53c936eaaff29fc9b7516ba5d22a1c9b78b4f287a166c81f916b010e55fc54796db153555fe9b7916b08fe4ba45438823287a166c81f957f0f3654a4525921524de602cbc25529a6de2d3c8b5847f24b65e7c2cd903f14f22a6c55096cf068e5e04a94557fa2d64dbc5a7925b151a11fcbcf936f0b3640fc53c8a7f1536))) (q (ReplayFast.packedGroup 5 0x46a68b493e313c211ecb9b91a929ce4a145468a870f7642bcad192bf2c2a4b7cc3298812bda2a648fd961131622a6c8cb98e12ce61ca48e397f71e814d6ebcc935b215e59b454351c7ae6e471c868536f950e2a5c9b798ef227649c4a1f9769315a4f8c28a83e507b60f9c7ee96f722523f249f393e49fbb3f747ed857c9fbb3f747f453e7835a5a2c54598ad0a2a44ec9f398df13c25c6c4b6953b0afa29dc8ea9900a6df5a2cc7a8a8ab10362049b7959ea4e34dbc9385481a9026202bfbd7f73101593e9b7964eace759ccc404fb7a6de3eda7e4cfc931016196c329880b1bf637cc40564da6de5932a16d36f28594f969f29880b15b0a6cc4052df84326202bb4c147310150fe09b9880a27b44f4c40513fa27e6202c70c1453101508e9b79422a2771614c4056158b3262029f1c28f310163d6bcc94e6ad175e64b45824531015a2ec40968b15365924c7a829b29022a847a08a7711da4f8ac7ad36f31022a6c2ce916929ce084411c8a8d2e6e5b3cb4596490512508ca1681a3032e0684c7a8a972c2a3f2453b8aa10a2a4b6c54c913b1e8223acc70943f08f65da41f383db25be62b47ea91c4a87f4a14a1f97372afa4efc99596630f72547c39598f32ec144eec4092850b3a4754507913b0cca19ac39587cd25e95a2ec408a9b2c9216748b4821104722a3414497992d1664049268aa123aa5204ac78515229646b488e81a3032e06844768137028e0f6c1f08a9723be4b7cab294e71f924fbc89d855303a23e847f55649b10259248b45247b10216141449246b2036404513524db202287a7a0d90114455c6e144971aa73b15049ce5761aec23d02c77c28931dd4e562cc9880af334dbcc4089db0b3245a4bcc939513be64044f0828f08f62a6c926942720ca60fc9d98a9928ee2a3cb3b9459151a568cacf91fb07ce608c9688a8711ca58d4bfb8a2113a23eeaa3bd88126de2a6c4ed828f0b32278423d983f28ee5e649ca948f265a41fc1338271285a5d3aa47d881291e2a8454d89db051e16644f0847b307e2a649269799272a45a49d99065284e277c4ee98510f0e1bac3c287630eca45d414a948123562a3488d8a9727aa420cab092d5218a132c8f281a32f61420e8418a8cb1eb63d4c40511bb10245a44ed9799272a0a3c2cc8a9b08f64934c289481052a45d48d58787291e2a841d7911b20ca277c4ee834d2bbe4b549e795612fa63cdc8fd928531514cb69b79881291e2a8454d89db051e16644f0847b307e2a6492683af2f324e548b4911b20ca51dc4ef89dd265a0514b279429047645d4a4094df23562a5c1a68f372fa65584c3196d2a65b62049b78a9b13b6) (q (ReplayFast.packedGroup 3 0x63d4bcc828925be5924bc193e5257e4c72b24d615151e4b7cbcc9649250a0a2423d924d11ca5b3c5508a7732025204a169252ad9f5854547968b151663d496f96cf22d25e64942828908f644fc28a8fb7285a593c7e4943f2ed2491c96d925b26de2a642e5947925f2547c9c79104a49b5854547968b151659248b48a972f320a2423d924d1e822d8c53e91d529022a84c6f92470a2a3e749ce91ad1fd64db4a11987d0386071c97c8f5d1eb64c0a8b4d615151e5a2c5459799051223b48b4924d1e822d8ca408a9b154244f4b26516992e245a2b0ad61522d246a423d93e32cee4b7cbcc92852e6e4d6c54691fb3101) (ReplayFast.packedGroup 0 0x4e5454d9169152e5854547968b1516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000100000000112000000200000020020000000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000100000000112000000200000020020000000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000100000000112000000200000020020000000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 113, 125, 153, 181, 184, 188, 224, 249] 0x200000100000000112000000200000020020000000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
