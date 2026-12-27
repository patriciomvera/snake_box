import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x104a07) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb4d62234)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11de34270)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd45a1246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139e6c280)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5a034)) (.fork (leaf 0x19a2b44688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfb5ef3dc)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11f80e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12d653278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12c8a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbdd742e6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125643484)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee19c2b847)) (.fork (leaf 0x1722844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1338b6)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13f677282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12222408809)) (.fork (leaf 0x1a224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x121892)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668cb)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1368bc)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x149e8c516)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2022043c861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10960b414)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13be704de)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2402803004003004)) (.fork (leaf 0x11518d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13165b27a)) (leaf 0x10f1e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x113e2043e)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x147e88288)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023c460881)) (.fork (leaf 0x15623445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf75e725a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11e80c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12964b276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10e615266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12681c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14267d284)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd0d9a244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13766727e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb0d5a2b2)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe7dc838e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2022043f87d) (leaf 0x1478de))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeddd4254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb6d66234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11fe38270)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x132834)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd5da4346)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xc758723e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12f65727a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2844e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12789e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023fc78881)) (.fork (leaf 0x19226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf55e3258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13b846)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10d613266)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16228448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd3f8)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xced96242)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13f84e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe6dc638a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14be9051e)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18622c41803) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf15db256)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbbd702de)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a844)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b22644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13de74282)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11620c05803)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xff5f73ec)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcad8e240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f27c)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1722dc5a8b3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x114e22442)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xe45c124e)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x148e8a512)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 14 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x87)) (.fork (leaf 0x15a2444688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf95eb25a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f2fc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10fe18268)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd259d338)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13866927e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb2d5e2ba)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11be3026e)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1468dc)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5d64234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd55a3246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfbdf03de)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc658523e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d84a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744d895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe0dba372)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x110a1f)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf45e1258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x126645274)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10ce12266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x142854)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x15222414809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xcdd94242)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8d3)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14b68f28a)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x12622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c416)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1418d2)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2444788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13e8cc)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac568ab)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114621440)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe3dc024e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x108175) (leaf 0x148689510)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xf85e925a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc2d7e23c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12a64d276)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134838)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x109151) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd1d9c244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x137e6827e)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb1d5c2b6)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1298a2)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d693524)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2022043f861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb7d68236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1398c2)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x108e0a264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x124818)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13b66f4dc)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2102202402803004)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f82e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc7d8830e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13065927a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x144858)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f460881)) (.fork (leaf 0x11e23445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12d82a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc0d7a2f2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x128649276)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x102dfe3fa)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122814)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x107169) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x118e2a26c)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe75c738c)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x14c691520)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf25dd256)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124e42274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x20230440841)) (.fork (leaf 0x1722644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ae0e41a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12589a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13e675282)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14620c11803)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x115623444)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x128820)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x4f01e)) (.fork (leaf 0x15a2744688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfadee25c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc4581300)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12c651278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619430)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x144e82286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x105e04262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140850)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11a804)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x138840)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xeadce252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12a8a4)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb5563234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11e635270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd4da2246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13a66d280)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11f88e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12de54278)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf3de0258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x125e44274)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10c611266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13f6774ec)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1322240c809)) (.fork (leaf 0x14224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcd593242)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63ac6d8cb)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x116e2626c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14585a)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x20220438861) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb956b236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19422825) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13225c4a889) (leaf 0x152874))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x109e0c264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd85a9248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x141852)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e84c)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c5b8a7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11462126a)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x148689288)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11e88c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x129e4c276)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12689c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14267d4f8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x107151) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd159b244)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1376674cc)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a62d26e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x129822)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14d69328a)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x112a23)) (.fork (leaf 0x2022043f879) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x139842)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1328b4)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd65a5348)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b66f280)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc758730c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12fe5827a)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685508)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023f478881)) (.fork (leaf 0x1922a444809) (leaf 0x159eac556))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf5de4258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13b8c6)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdcdb2362)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14167b4f4)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xba1340e80d)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x102dfe260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcf597242)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x104169) (leaf 0x13666527e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11862926c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe75c7250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc758db)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf1ddc256)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a8c4)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644a889) (leaf 0x153876))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e264)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12581a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13de744e6)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcb58f240)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13365f4bc)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354668c5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11562326a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe45c1380)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14968b288)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x4e01c)) (.fork (leaf 0x19a2444688b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12e8ac)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12be50278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110619268)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x144681286)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd2d9e33a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1386694d0)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb355f2bc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11c63126e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xea5cd252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14ee9628c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14785e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6565234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11f637270)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10760740c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13ae6e280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc6d8623e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13d8ca)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1422744d88d) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12781e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 6 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15226444809) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf4de2258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x126e46274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ce12422)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x140e7a284)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19222424809)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xce595242)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6a8d3)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11762744c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xe6dc6250)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba56d236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12363f272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xd95ab248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d673282)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xff5f725e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xca58d240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132e5e27c)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63ac5d8ab)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7)) (.fork (leaf 0x13a2444688b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf8dea25a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc357f23c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13c848)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1348b8)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd1d9c336)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x137e684ce)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11b62f26e)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xe95cb252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14685c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8569236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10960b264)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124898)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13be70280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x610a212422843084)) (.fork (leaf 0x11218d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12f8ae)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x3c43c8730e41c630851062)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da394568a5)) (.fork (leaf 0x1422744681d) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2026a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1448d8)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e478881)) (.fork (leaf 0x13623445883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12d8aa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc157b2f4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x128e4a276)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10de14426)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x141e7c4f6)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xda1341680d)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122894)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f63cc758e3)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe7dc8250)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12c828)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643274)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x133836)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13ee76282)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18620c21803)) (.fork (leaf 0x14224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x121812)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678c7)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x10915f) (leaf 0x13683c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1288a0)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c288)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfb5ef25c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4d82302)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1b627c4d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b924c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105e04406)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb4561234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1388c0)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x14f69752c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 45 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1e26d883a9d0b08646ea4e8388fa211a740c84307d2019c0c64e7f8ffa1fbc1e44e7d87d20f0273dc5ff0f161d8273cc69b0d3e375a73bc3c11ceb09fc13e8dd49ce7211c3618db90d8d39c612d82611bb139be6608cd09c4b389458b4e6d9c4a2c52735ce25162539a67128b109ccf38945874e0b9c1628aa732ce0b1451398e7058a269cc3382c5124e5f9c16288a6fdcdfb143939766fd8a1a9cb737ec50c4e599bf6285a72bcdfb142937e66fc89fe9cab37e44fe4e539bf227ea728cdf913f1393e6fc89f69c9b387c4f74e4b9c0e265a724ce071329391e70389929c8b381c4c84e439c2625d2706ce0d12c9390670689629c1f383c4ab4e039c1e255270cc9471c32380c49c4e3f9c3224d271ec8390c3138ee41c85469c7320d429e4e37906a113271ac83301d138ce41b804a9c6307bc30288489c5f0b540594e2d84f63752715c50d0a1e215a714cddf08ee1a942384e27816e20f2712cb0b1bc62c32711c157107d388641e80b319de02e26ffc49100da210a6fcc9f31bc227d26fdca111426382607f883e9c0b28044448a029c0328b45178dfd824e20fa705ca1f1bd2288270ec9df13ba26c444189b29c2f271c05689c89c3f387c4ec89c71392384470f8e151c0e276470b8987132e26a470f8e071c26276470b89db137e27044d889b3134a265470e89849c23266c440899c9c2f27244e3897d10ee25fa70fce1f1c2e381c4cc8e15131638444bd8e0d12d6382c6fe8e011c0a38246fd8df9199e333447d4df99bf224226fdcdfb122d382670489209c0b38144974e019c0224fa6fecdfd129d382e705895c9c2f381c70a8e131c1a383c4d689af133626744cb8987131225f44bf897712ca255c70b8e031bfe24dc49c8933124e359c4924e17928e25044a180af1c2d387e7038e151c26270c4e289b11366386c4d48997131238764ba896d10e625ba70dc9b31362266c43e899c9c3338644918ddd124938666ff89269c2f13a441e4e07931a379c4c74e159c2638444bc4e139c2638547038e031bfe25244a58943126e24e449989271aca249270ace0f12b1384e70689669c2338447078e0b12b5384670689689c1f25446f289529c1b257c6ef89609c1737f4703894c9bfb38046fe893c9c033814700892c9c0b3824702891e9c1338247058ccd199623e2705cdf9120d38266fd89149c0f37f4701893a9bfb38046fe892a9c033814700891c9c0b38147038ccb199223da703cdf9120938166fd89129c0737f46ff89289bfb38046fe891a9c0338047018cc9198e23d2701cdf9120538066fd89109bff37f448c8dff1c02331466188f09c0337e447f4dff9bf624326fecdfd1bfe331c66288f29bff37e44804dfd921e37ee41b890a9bf320cc47e4df7801222d40054df5801222cc0054df3801222c40054df1801222bc0054def801222a40054ded801222740054deb800a219c0034de9800a21940034de7800a218c0034de5800a21840034de38002217c0014de1800221740014ddf8002216c0014ddd800221640014ddb907220d44294dd9906e20cc4284dd7906a20e44274dd5906620dc4264dd3801620c40044dd1801620bc0044dcf801620b40044dcd801620ac0044dcb801620a40044dc9904e002a6e3c80d001537163ed800a9b871cd40054dc18e66002a6dfc631000d36f631780069b7718b40034db98c56001a6dbc629000d36d631380069b6718940034db18c46001a6d7c621000d36b62f780029b5717b40014da98bd6000a6d3c5e7001536962a980069b4715440034da18a9e001a6cfc54d000d36762a580069b37149c0014d998a4a000a6cbc5230005365629080029b27147c0014d91894a001a6c7c4a3000d363625080069b17127c0034d89893a001a6c3c49b000d361624c80069b07125c0034d81892a001a6bfc493000d35f623680069af711ac0034d7988d2001a6bbc467000d35d623280069ae7118c0034d7188c2001a6b7c45f000d35b622e80069ad710cc0014d698862000a6b3c42f0005359621680029ac7001c21580049ac3001c21480049abf001c21380049abb001c21280049ab7001c21180049ab3001c21080049aaf000c20f80009aab000c20e80009aa7000c20d80009aa3000c20c80009a9f000c20b80009a9b000c20a80009a970024209800a9a930024208800a9a8f0024207800a9a8b0024206800a9a870024205800a9a830024204800a9a7f10140044d3d87e6002269dc3f1001134e61f780089a6f0b9c0044d3585ca0022699c2e3001134c610680049a5f082c0024d2d84120012695c207000934a610280049a4f080c0024d2583c60002691c1e1000134860ef80009a3f07740004d1d83b6002268dc1d9001134660eb80089a2f042c0024d1582120012689c1070009344608280049a1f040c0024d0d82020012685c0db0001342606c80009a0f01ec0024d0580f20012681c0770009340603a800499ff01cc0024cfd80e2001267dc06f000933e602d800499ef01640024cf580ae0012679c055000933c6029800499df01440024ced809e0012675c025000133a60028023000d339e0028021000d3396002801f000d338e002801d000d3386002801b000d337e0028019000d337600080170005336e00080150005336600080130005335e000801100053356000800f0005334e000800d0005) (ReplayFast.packedGroup 6 0x37527f0c2f51ba93f7e05c883c9fbb1ba437888569f433e844a24e0d9c1a2742786cf0d19313f6e7868c969fb338344e94f939f2625c27c5cf8b13013f5e0b6883e9fab210c03481cd1f1d3f4e42386010e3a1b0a7e8c84108fa3f327e7c65f10893f3642085b70b3d3f2e1ce839310a93f265be826316fd3f1e55a85bb156d3f1642085b50a66168a7e1cbcd0dc22f3a7e0cdeb1bb13efe5788e1915dd3ef65618ac5156a2adc554889b15413eee5be868516fd3ee637588569f6f169c4214fb5849221127d9c1ff06993ec607e834a9e6f3cdc22d883c9f033a547c08dda9f5f057c41f4fad8dba1b6442b4e919d22212a7d5c47f090220ec054886b014d3ea61cd811506f53e9e2ab85591bad38660e281cb1086179441e4e4d835e068270bc1af0342386e0c481871ba9381e2ad855d1bad38561d08f489c27377421a4e1f908a18e43e186649c9321042d188d10b3d392e42087ed1bf314c42cd4dfb9086150c2da85aa9c171a943508dd69c0b20f4713887501793e8e7d18e051c1637ec72a8a0f1bf2392c7248e1f1c26385470389ef13ba27c44cd8e1b1c2e26744cd89df13ba25b44b7809b098a20ea70bc9751312385c4ce899b13be27744be897f0156137441e4e17932e26144ca89ab137e385c4ea4e499c9226947268e1d1375392e7268e1d1c9626fc4eb8e1f13e138167008a389f47292c5248fa31c0a28ea7d1ce55141639747328e0f9c0228da72ace551c1e38344eb8fa31c962702707c9ed1c1a27444e389c913d6277c44289dc9c1b3e8c4de89bb1c363e9672389a09f47391c72489a69c8f391c7d18fa51c1a383c7d08e189f4b3e4c4b94fa39f16260a7d0cfa1107a250422d89429f43250479b89429f3f2bf46f68afe9f3b2cdc6f58b389f372d1432a8b469f2f3e5c41e8c0905b2301a7cbcc070e5e30227cccf991f2e212463a87d118e53e664228c73072231d27cbcc731e3e31d2786cf0d192a3d046494f0d9e1a212a721ccb11bea32ca7caccb91bee32ea725ce491356392c7c58e15130d39267248f951f26390a7cacf8b13093e4e4b688411d5225ba7c8cb2b04022ca27c7c18d10853e3641f8169007a3a727c5c97d1bfe25fa7c4c9dd13be147428b8dda9f0f2ddc5c58b8d16fa2dfc5b888a516d13e1642286430e2e10fc32e4d0d907e055c686815a9f07376c6d7cde71bb136d64248db51b5e1d727c0c5fb0cc93dfe2db85b51d293dce6f182171ee53df634888569ef719bc33c84571ede376c34488569ef336fc6ed4f778cf219cc6da84571bb53dbe3438f6e9eeb1f543df87b89ee707ac0f24f718b4221027b7c68d1bb53db63e287b89ed721246df8db70ec13da6255843d08693d9e25484ab1bad3d9631c8f638f861ee27b0c26d0d0a21127afc2eb06b20d1a7aec8410fde16727adcc5906ba316a6cfc8411b3e36742ce4f5990921d8c46e87649b0b20f46c28d8f09e53d4e7a985bf1d793d5e36088469eab16644204f538b82171474a4f5184de099c6ec4f4f979a2f3c37988469c5b09dc7164f4d8322210a7a0c3d11e8221227a5c3c710953d260ff83429e8f04741c0813c9e8b1d043a18dd69e8721246f587a106d13d063fd88409e7f20f427a8d811e7b13fc6ed4f3b89b220ea79cc6490c9e375a79bc049107d3cd61aa83571bb13cce04080831ba93cc63f58f2c9e5f211c36388dd0d91360641e84f51b0213c2796c6c3108d3cae3af88489e53146428d88569e4f1e343c487870f16376c289851510ad3c9662c878f18b53c8e37786f51bb53c8646587089e3f0e343e688449e3b21241ab80e5063d3c6e424835701ca0c8278cc1c71e2f044474f4f1583ee0d54789c34d111a0d1a788c71f0e52215a787c63d1bad3c366498c950fe2211a785c6e50dc6376a784c88b02b93c1e3a487471bad3c161408279095a3bb2781ca6714f93c0624185ac9dff22f427d4efd817620f2761cec3108536e636588469d6f20ec75b8db909a13bde77b883a9df720fc75f888d1d393be675e865e9def138427484d49deb35fc6c384f69de7320c6f88c849de3225c0d04eef83823b02776c6370e113bae62c8c5b0f261e546ed4ee99bb617ec3654ee7895a20f26ffc06b1bfe20f2772cba117693b8e60a8def182d3b7664f8edc9dc30bec1e04edf8b62210a763cec719513b767638ca69db71e243c388569db312b426a4ed78c82197276ac84303162104769c5b50b613ade6c58eb71bb53b4625484709d9f14d46ed4eb7908a3adc6de865a9d6f362c75b4ecd91de1ee2765cc5906b2316a764c8450cba238432d4ec7994637cc6524ec5907a13c446484f29d773aec41d4ec39b2e364c2d84ec182fe067a75fc161107d36366c68da11bb53af633f868110ad3abe75788449d77134c46484d09d73363c6ed4db9908a363c74a8ddb1b72196a75bcdb91bb53ad633888e10cdd3a2e74588469d670d24450834a9d6337cc1fa4eaf8c6a3ab62fb865c9d5708541078dd49d5312044234ea790920c6c1918d1306aa3762742c21f1d093a9607e83429d47378429785570a513a866f0817f0316210c2a285289d3f06a444c81a29d3b056c41f4e9b8b7a3a5274cc5cd0ba6215a74bc67311be19da74ac6830cfa376a749c4d710753a461f383c09d131b6c7444e8f8e221c2c42b4e8d85060a146ea4e8b9ce61b1c744c6df1bb5)) (q (ReplayFast.packedGroup 6 0x2f52849d08f21262efa847d08f21222eaa847cfbf211e2e6a7dfcf911f7e2e127c8cf9b1f222dba7cdcf9b1cd2398c7338b209f373e6c5ad4e69a11639a48468ae6a11742248458ad0a113421c8448abca10f3e848438aa69f433e848428a909f43393c7d08a7e9c9f395c7278a689caf380472b8a549c03397c7008a40a1d333546698ddd00863aac01350e7a0fe0b727c1c26f0d161a541338f82a1cb1cc422850e39016187a870c8250c39437e4128548a1bb208c2ed50db83aa074a86cc1d50099435e17082dea1ab0b8413a4f0d87520db2721c3a904e53e661d480ec9c8f10041b54e5d9cba391a7c5ce5d139a3e2c7cc89e49cbf397472f8e43139d3bce7798f0ca1473bcc85150a1a142428a869cc5718cd434662a8c66a19f315c63250cd98aa3192865cc31188d43266188c44a18f2fcc70150c597962f82861cbc917c143065e58bdea17f2f245ef50bd97422eda85dcba3176942e65bc8b8ea16f2dec5c750b596f62e42859ce5116c9389656d8e24a1632b7471250af95662b1a856cab1158d42ae5598ac8a1532a1454d4e55950e2a727d1cfa314e9394e7d18a729c8f273472f4e5d9cba391c4d14e5d933e26e2737ccab1cdd39966558caea14f429c52e4e0fa14e296a7d1d0a71f46297a730ce611485429e8538e0f1cca39747298e551419429e7308a46a14b39845224e6f995a39ba763cca11d8d3c366488f0ca147323c7864fdb991a3f6a779cc711de542866378ef29c7f31b471f509f98d638fa84ecc371f2f426c6134e03980a380a720cc031c813b8e6008ee31f2e303a771cee31839426e84c909b17f63e5c605509b9dc6306284ccbe5212f2f4484acbbb21272e9c848cb97211f2e047dfcb6b1f233e6c5ab4e51964e394272ccb251cb1396e5918e5a9f3b2c7c7314f9b9cce3e6c7ce8b1d1f222cb27cecf9d16753e6e7cd8b489c4b2bb47124e6d95d639b2735cae91cd53e7e5728e689ccf42347338f9f15c63efc5794f9f9f3e2c02846cacd21172ae4844caa3210f2a34842ca7b1f432994727ca511caf380451e4e5f93c63e2a700cf991c02397c72b8a0513c2393a700ce0114613e664e58e43933e26d2722c9331c893e564988e449cdf39bc7ca8e43196d3e567ca8cbe9cdf39bc7cc8e4319693e667ca8cbc9de73bcc6408f9918f13bce7798c889c7f38fc63f8f9918ed38fe7798c869c07380c7cb8c129c073b8c6104e419c823e5c6084e419dc6307a7c9cf931f2e30327c9cee3183539467288f931f222cd27c9cf9d168539467cd8b509cb339647288f91166539467ce8b409cb33e6c5a74e5b9cb639647c88b309cb33e7459f4e5b9f362d32731ce631cb63e445974e5b9f3a2cf2731cf9b169538967128e631f7e2bea731cf9f161139b67368e631f7e2be2731cf9f160d39ae7358e631f7e2bda731cf9f160939a67348e631f7e2bd2731cf9f160539867308e631ca6282472d4e619c0228d27c5cf8b1cc239647288a069f1738045194e459c8a3e2c7c98e411c0638fc7d050838a762102840cbf917ee1c54423507f8e5e0b6441e4f7d8b6616dc2dc85b51ef618346ed84570ce63dbc7be4e7790960f9473b507d90960fa473b4fb99bc2048407b80dc9e9f2f345e78f4f1f7141ee6f186470c2617c27d9c3e51f653c9e6f082ef01c603727b4cddd1ed13ca63c387891e523c9a83ccde303d60bb40f24ed19bc2047c07c80dc9bbf377c7684ed582fe3b5283bce1903a141d642582811cf933ee1c98df106b609941d64d059a0a33ec14b507399fa341c14b5071853621d414b4e87907613544608e86a0df068444981a4a0db21042d188c30b4141ae6f4835701ea0594072810ca0d3212c1e5889907893bd677a883ca0cf0f2442550658782212a831c3cb109541862d78842a0bf16ac421505d8b3e210282dc59d108141662d18840a0af16b442150558b52210a829cded0bd141466f185f0a09f37c43ee504d8ec221226f9cdf3101d412e6f58632a09337d4201504789a620ea822c4d11075410e6f384a6a0831b24423503f8d8a211a71dce091c7540f66f181e4a0771b1c42350399bca11ba81bcdef0e6d40d63328844a067198c422503186362122817cde101b940b66f48554a057377c02e5029814220ea813c0a910754096051883aa047029441d5021848a211280fcddd004d40760ae883ea037090c42250198646212280bc3191091405618f8848a0270c74424501186422122807cdf1075940360ac883ea01737842945009831e210a803c24d108940161258844a007091c42250018eca21227ffc76710913ff632e88449ff719844224ff98fd2212a7fbc59b10813fd63ae88489fe702d441e4ff1816620f27f7c3c310953fb627b883c9fd3377c2384feb89e220f27d2c4f910793846279883c9fb313d441e4df79bee101a71cc84901ce36746c98e389ca7394c7ec89e713d2277c4ee8e1d1c223f644f38e1d13ba277c4f48505107a27244e689b71f4a266c04a899c9c2320ec05f883d138e27344db8fa51c1b266c261899c9fb33f6470689c9138e384470689c71fd63f647f48fa51372267c7228f8b1f2639047018fa11c7e24c443689329fd738344e38fd9107626cc4db8fe91f4938464d889b71c223e927f4c99b00fe2672785cbcd1e162f3a7f3c223044e37527f2c3eb01fa38527f1c091011a) (ReplayFast.packedGroup 6 0x464c41f525ba4b639148fc883b08963e5292dc8451f2a00e472251c9a392211a8b3d167108d496625f84891fd1495e03e81c72399492609181af24924732922c11b2489495637a8f56a4a71e8c3d08ddaa233059488c507385820ac28c6c07d231934166829073204d453e8a78848a4a3277c05f89dca49f0104395883ca49b07fc165829aa49712fc2608dd6a4934914015814d2295491e6eb8f070a8a3a8a922c02b203d359e6b38d651fd5490e7f68d6f1fd544ce42488451bb644cc2fe8dbf20693fe642588051ff1490641d84ff1aee3cea8b4d169107548fe4238e31247b11fc796523b918236e291cd22b117e44b279fc83d1bb6115c79f5237907a13f42418feca46b00a401d901ea4670e641bd523182aa054c1a5522f908a40cc81a844b244e04ea916c4891bbd44b642085b5225948ae42085b50a6e3dc2914c6170f09489e3e892259e3e21227b5c84908ae11646ed8dd70a623daa77bc5cf0baa3af28bbc83b09c213a48bb8ef6a44720fc022883f074203f40918e22a443175c08881a29b433fdc6d0905ca2f721042e8917aa43f07ec81e521d907a115c90b521b805e407a90ccd7b1aee411290bc83d091e3b12815c061205546ee284850710ad361e6c391baa42b115c41f9213838e20f2908c343069607dc68b8dd8a383211474a91c0a3372e745d98bc52335483e4228e951bb617f481a51bfa37e40d28cfc1c1233d483662990d32322482e7658c609aff17cc8284d879b0e35fc7085209989a3172903ca6102e6298a902c0f506ae3aca901c14f2295480642085b708fa38728ffc8410b9a16cc8364f8b9d46375a70ec84120b6233482e4f0190863a547bf8f009cbb397470e8f8aa3fb0c3c1a551fb8a16408a8fccf95006e39128fbcb5d16e147d6530858114c547ce08891eaa3e331643d18c5aa3df29840b68a62a3db2f341538bcea3d737648868031229547a68c79018a3cf0d1c44f834aa3cb30f462651e395162a4a8c0c683230147860e381a2a38b3e9c8e251df8e96476a6c4c8a1069146f64238e951bb646f433c4f23979a3c8c5e74d919b22362481d51dd908214cc2e68f709b1736e46c58f2ca1bf07f41a14e3b9c76437c29f51db8bee41428ecc3a3107d475e1ee8353068d475611282211ba9474e0df81a2a3a3115c33951cf8a5e375a8e6c1af0222068a8e5cc491d9643346288c612321472658c8e311635463e1a9918ea38f18043b451c58a56402a7fcc8ef1ff1470e83f82cd1d2e115c41e519ba18a43ec8638bef219239048cd51a58b6646928e0cddb1f0217ec8dfc8bb206546f62fd8db31b7146ee6c2903aa37314dc3c68ff4a29b210c2da914c9c3f21143008e1ea36f3aa423f9024a36b277c4ee80d101ae37628d9c1fd1e25469e8d3883ca36307248d7c39f1bed46b60b8900ea3573d147b251a99bb63a2430586d6a34f071c7f851a58b72215a8d1cbc517b540ae02f902aa3432f6c5f7519f824a067a760c1c31d8146762988dd6a33743346179191233331048cbcc5118c1465630b87d70cf1464e63d83a318f94646850909f1d8e3f6c7328edd1cdd463e1a88854a31b06bc78c518b8b6e376a8c4c5b72085461e0e48854a30b08941108e1aa3072a4c5545181908a111c8bfc7cb22fb3f3c46d8ffaa2f714cc7fb517986a20e541a55177917e3cea8bacf2b1b463ffa8b9c19f112206928b8c43b1c2545be42287c322db18048b5cffd1aee40d2774c8471d163a2423e8ee8a2d3111427f8f3aa2cf3a246ed85fb2081459642487c30e7245428b1c37f1f51458642386010ff23cb28afc83b0e3611248aec83b08fe1744823515b835a06f474f515990860fac07e8fd4a2af1ff442351558d261a3c42b5153907613f423c8e92a2a321248909132a24f449c4214fd3908e1fe47e9514f8a6e1e8c7fa514d8a8641828a5c13d110e050a8a4c5ff1fe9451e21f8e12a28b20ec794912108863a1a8a1c5f50c0e41428a0cd8f1b22414a89fc4411c2544f617782ed1ba944ee3a68301109544e642384770ff244de423860121ed3b4e42185431da544d66ed8e950c1a19e2899c8491ffe40042fe91318a6e376a6ddd0011b763caa897cf7f1d2a44b629b905aa2571cec39e8dd69f033e044225129908e11f482e8d912075449e24185b7224b3b7c4699056a24717dc83d511f8e76447a7dcc17d1f7144863c5878d1bb53d36421900910f23d32784c83f1e123a7288fc5f920f53f861798fe0a23b00ac0428113203d446e0fe903ca23303940a04d099a1634248325117830a060c6ea511583d6375407182f90306444e07b902ea2230bfc17e8dd4a21f04e4447813aa21b05940b48dd8a217024c16682b0a21300cc0b4813ea20f00b4094901ea20b12f47f45103845208ac6ea51018e8a43fe3089050a1fb1c544234e319c62180c42250fb97ba43e65e08ba5175943de423870f1e5943d661c8c4e9f2730a45fe8f92a1e72f4c5f3508fa11e2f0a878cba9178543be5d48bbca1db2e0c5cc50eb9f362db2842cb5916d93e765ac8b729cd339a47ce4f9f9f3e3e72846cabb159d399e55d8ad49cc72a3c5525091951e2aaa727ce4f14f938067008a58a13328fc52c509b9c02294a84bca3f14a542767cb909d18953e5e7cb9097213630aa7cbcf971875425e84b8f9321322ffa84bd095212e2fa284ad093212a))) (q (q (ReplayFast.packedGroup 6 0x226c54f4e5b907a271c7068e5ca51b35ec6b88fa4a25f44bc4204e039c064a32864ce03219139ae7358e5a9c1f383c53750a7a14e29c2946d28d21954d469468c429ca33b8c5e98bec9cb339648e48e5116cd4d3e72c8b62a51f39645b04ee39dc64a3a720cbf11c814cae04b932aa69b0254257883ca6970254261883ca69321042eb81b910754ca66ad9328a65f336c99753099aaa4c22894d12910814ce638d9338a6474c8c420525da4ba210a8edc63523b548e691c88409b13054c0aa8d89246148862e59220a68f172c2eb811b0345477e31f91dea3870b2c8e151018d5a4402882c59108ee4412891c6a12245441e10f91069f630f9c7d84e7b9cf621229a2d15707a5491e6ab9246a5ab1a2c7a8869523f13d6e62c8c5b1eb64b5293dd27b108d49160419244a2fb45f4422534385da09dc0fe8f72a23f1a8488f4f4187fe3d043ef8f4aa683497c6fe85c9033d42668529098a67f38642f08e9ea5bb162496e5261a4c2210a99ec6530ca2375a99dc6010f863ff299cc47f0c021fe43664f218e123c840d184bb011220ea99bcbef1c814ca69948848a66b048c999c045203d4cc61c79048a65f444490f4ff99ff2212a996c8450f9611247fe4ff98d3a1fbc2c58ff8a65702646ea5329a24214dc82653278a62402a6efc4751bbd4c96424904923d14c8e29685b520b14c869238dd6a63f0bdc17c8dd4a5df21049778ff6a5e34bc4424531d886e384a96ec47725b9491e6a98d4f0b0e491a98dc08b011e375277ec83d1fbe21c477e50c7a18e432298cc037204d4c5e5aa8b5c9ec34c1c7b08854a62b395c7278f0323de2932989cbd726234a3c5f58ee2a61f1e6c62d530d90763a4c45b8f3aa617339c67289df13ba46d4061883b24ea20f28d0cbc5234239027b0cb7d1ec22dfa984cf450bf24142983cb7f16fa09a4982cfbb10894c0e5be88a516fd43ce8798f92a6030a3c5dc52ff8d4e211a787c6431e1d4bf661a8c3ca5f7212c7f788a720cd4be641e872b1fd54bde0a1886f0281466e05f85171075455e8ab8840a54f4a9c25d899d1cba27244e3927500fa26c472f52a7907626cc953899d23354bd625984730b124b72979c11902363752978c5390f8a3caa977c8d91ea94bb68c780cf01aa3cd2696cd2d1bb14bae4218a9f1f8e2aa455f52e9907626cc8cd52e7a13e46669469198a5cb1cac41e523da47a211a971c8410ba23f12970c8410b6a387296fc6a90d56375a96ec6ab091a3fa296dc12b19a6087c01692d69f7b2b147de8a9f15514b660d3887b033d4b5e6ea8f33203d4b561af8854a5a72ad493e8ab6a5a306bc09e52cf82f205ec42a52cd857a2152965cbdb18c22fbc6288e4125934a3462052c788f6376a962c3990685420e42490831fe94af695e8848a58714cc6ed52c187024ae295fd2531bca376295ed04d119e3ffa95dcde50546376295cc03502754ade07c8342a56b1bbc6ed52b38c2a4142958c83f203a21c47d74ced99da3812957ce1920c1412e3cb904aa55b073471152aba55204fa713ce2719fa3fc2954c0e721062122953c07f098620f2952cb69170e2e247dd8b5521094a8e4228035070e408294fd03522d64a7a950c8450c021f0c81a916f253f36f46ed525fa4be06044214d03a04a340c8114e7d909605fc73e4f3d89fa3cf2688c13b1a2204f294ec83d1fb223147d2529b9a62376294cc83b095e3a4a94bc02f023604ea8cdce5d1cbe49444e3513f88b244fa8fccde91bb5464622284cb098e48368c48ddaa327211c3f7923ea477211c91d903ea4df49bc8c9920ca4df21248c98c5321a649bc8c85081a32642048fc8b8d173e2e1c8cd4e619c8a293c41f8a3b23de398452b8a6aa397464c8e55295a326464284ed08123f2496c8e48e452139431e84090c69f2747e48408f929f2f39148fc908124b647247cb8c4e9dc7420477150a59c8a42927cfd1c91f3d3e6e72291c924b63e6c5b94e5ba392396a844ce4524b6422456a4e59a3923962859d1c92165383e7228e0ea52739147304e01a4b6391470050a79c8a429a7c8ce452392496c7c84e69a4b647247228e68a1d7496c72291c921d5421e722925b210d424e92d91c91c8a424a7dfd25b1c8a47247df8b98a137496c722909aa117391492d908aa523496c7229089159d393e722925b1c9d395e722925b1cad397e722925b1cbd3976722925b1cb93e86722925b1f422aaa854ce53215139567298e54a11f39148e4925b211d42868c990a09de7464c77950a3a326428a71fd1931c7d427e8c9909ea19747e486550c9a3f24322720d0811c81380e8408bf51c054a3e8fc8c2ca51b47e46174e319c62211a945c0fb205d4a266ea8e2d250f07f414a5285823e048c6ea528381fa4022940cfbd15122a4a93fc7bb0f82215a93ec5c70b86376a8edc61323b549ee81f88db207549e65be8f8316fd48f6389923c9d533aa44205277842e08746ea527593be14144ee5273824a49c60e081a6a4df31846318f2518923132936cc5924a6316a935d25b1c8a293c7275269a1fa0ae4384526784ba097c42a526588a610e47095263907e070407e8faea4c3415446c8fb6a4bf1634420525d8b6e120c82f4f958c721ee27d1c5f91e55394e7228e531f4647bc5264fa39c1e3e8a8fccc2322763092722ca011c8a28040738a029c8b21248418a02a327) (ReplayFast.packedGroup 6 0x379c6ed543f8fde21026c8ce731b22376aa1ed30d1e76112c09d5419a832376aa1dc1ab0376069aa1cd42321d93c163958f04a86f2f3414f8bcea86b35bc8225433a5520502a18c4b7087e411a90ace95242950be3a39122a85b14746ed542b8cea22f433c54298ff248e284ac1ab037a069a773c459228d48b62c4922ca49f493c0208ee70e1139162fc923ca4b71a2c6ed51c9835606f40d14f938d321c943845399908a4d6442a90071a660ac28e9c1ab23a5472e42583cd07ae418a76ec5b70b6a46943448dda9fb73f6c76e50bb91c64fce38986991c1943ae1e683cf10a9383625687270e114fa69f48e0d136220ec41e89c724ea43aa974ce0d25d14dee9bd93f3217549be9f9935124de472c9cc5315a7d2383498a4ee3a6f64fa47068ee2a6fb4dec70693e926fa3e4c8e4925b1c8a42545f35427a7e649ba840d37b27e64202935d3e91c1a49aaa12d3f323954a569f99294a13b4fa4706937b26fa42727cbd37b27d238349be8f96a1db4dec8764f9ba7d238349be8f9aa11338349f49088a17b4dec85e4ee5a6f63b92700ce0d1c0139a69f48e0d1cd1508e70693e921d5421e70693e9210d424e9bd93e91c1a4df48494fbf9c1a4dec9f48fbea137383484d508b9c1a4fa484552919c1a4fa49484e4f9c1a4fa47274e579c1a395a72ece0d1cb93c0e9f48f029f434fa47068fa0a1534fa48544e53a7d2394c5428a9ca11f4dec9f48e0d26fa423a763d3f31d8d3b769f98edca8434dec5ce541fa7d22a0aa0ed3e91501506e9bd8b9ea2c31c6c8b054198c1a44d445e8674a82f1cb4a0ac4590cdd4e4e7249392a827212c1e683d920c5504690c8e891bb636dc8204e9ba0320ca48314f539ea63a6c75e540f9b423a2a6c6ce731b19462e2da918aa1d300bc874540d81c640ba9c9d05d20da455c9c9540b805e407a841d2a91fed3e469f4937b1c1a3e4487693f51f7d366e8cf8de724a5365e6cb8d9b1e5540a601a90289bdb37b442a504da55241344759082a8132b045458e62a80f4ec409e52b98f8621149d887c5257145c62299170a80b398c733ce671cd5500601a9400a807228c80d540181c64ffe1c5813a99ef341c67b8d2ca7fb0b4c6fb53fb86160d3a7a6c84301fa3d32689cd171a26050a9fcc60127914fde07980df205d4fd69818b68a7e7326c1f68c9c9cab4fa45418e549f7b2abc7de53f1907a3cd471382c505a2463a9f7c5bb032a210a9f6c117107d473e21e91ce9b1b3fdc6c6905ca227038c88953eb908e1a64389903aa7d329dc92f8a78a503210c5508aad25014f9e1f493cb90964f2c8324cf599ea37629f2d2c918a14f8e323864d1bad4f86424878b1ffd4f7e8468f9ea7bb070c98d9172a7b7183433a53d9956a064c55b53d78386024c8b952df9bae4b7c8284e5f9c1a397c9744e0d93362674706809510794e6e54a8aa927354e260349388a7ab4a3c5ba53d3908e1c6c23f8f56a7a34cdc97353cf8c7e19146eb53cd90921f0c7ff53cb91563d2a81fc8471eae239c81f4e5f9cbe397493a89c8a793211c3878db8a78f123c36b53c591c61ee295bd11103fe4ada768d1111da14f0e79d8e93261a00e49a4813aa6b30acc9ac51f985461bbc8fc53c1a5524bba7a8cb7d1ea22dfa9dfcb8b1f0e2df45bf939d16ba1a2c96993bd9cd62afc56953bb96fa4ee696a8b7ea76f40e46ed53b59a2a37629a9cf9d26a54d7e7e6935ea7673cdc02186749dc74df47718e452392496c84a8bec9cd74df47354f9fa6fa3e7a736d37d1cd942c69be90b09c4b4df47124f91a6fa3e42875d37d21d53efe9be8fbea3f347e46ec53b1a44e0e4442253af83e640f27f0cfe1275b0df41bd53ab8382067a80fc0910082407a687c1ff1f66343c1a1527387f649ca8ccc6a7108d36966dd8da51bb5340614d8d010529485674b9215226942ee5ae8b771f0e42d45cf90bb176242fc5e290c717b6433499b919925294ea67e18bb8a3c72b0c7de8fc723c54e9e4208f7f20d94e9641e80471c094abe0d18ef1255d4e8e8f68f231bca3cd29d0c8451d2a3e04223917ca33f0d841b18dd8a4fb49f44205273a4e621ec8cf539f94c2160c531539d96fa1a545bf539b95822a247315399986630f295fc363257d4e5e1968c48a72b492c6eb86430e114e4e9549030a72320f49a490aaa71f1c3c9c352c7a58e211a95fc361257d4e36687834ca58f4b1c745538ba6923fda91dc8470db648ea9c4c1c31f1d4e1e3928eeca70b382480552cd857e4b329c1d00b1c12151441f83a106854e0640d884aa6ff16e482f537d95c24d2456f50a7a14e293c52b537b972a2e4c3538846a6f317447fb4e29896638a29bbcff511d23caa8a4c8490ff216dc2da91212292376a9bac50b0a22376a9b9c61126e311646eb536f85620aec15a88549d4b0f9c752536d82d6059c42a4fe988ea3fa29b5c8570b721fd482e53698aee15ec7fb53679c364c7c817536597b64cdc9645363947642645358a6d23de293484b4ef19de2068a9b0c8470e2a40ea9afcda11bb54d762fb8e0b20a1415e70c81c120ad4d6e5eb8bd91f862ee487750cb9c26451c865523b8bfe48ea7b4cd511ed14d6615b8854a6af20ec23d84fd1e754d5662e8e3ea42f20f439692169ed33e9c7b45353970e3f2495250cb80722112855c1a110fe069a857d0af21562ad455b8aad1542)) (q (ReplayFast.packedGroup 6 0x54d41d0883eaa6b527439589b325d23df441f81112a6a1c3c8ed947728c64e5499f85870a8a3b7c83084e90f0219baa9ad1d910861cac41f9257138e04448f78a3b2526429c72a941f152e42bc5658e25153e2ab47e38ac315ae39b472c9363283a2a4c9758ad31cd64d3c5b48b75216a2aa40d78be3066e0f944228b55006a2d749df941b217a54d413e950f1c32053c09e914b02864ec442492a90e721fe488f8f590eea1ddc3b9878d285619bc93084831ed554d65aa884516d2322c54f8acb147631a48348a4f2976398c8468f9f26a64214a108bb3178a431487d93372a66380ca43931126a2509c61e8c33186a0c5ca70553396aa21148768fbf16fa2dfc4ef89dd2616142c96a5531a93a20eaa97d1571e59514e42487f928a554b67699214a21749dc885549393ba0324a49552ba2ae36327a9c8411ea63bdc82e5529a24e45346ed55278f8618042988768aa4b23146fd54eb96be53ac7c38b77283642d485e54eb97722d7c5bb8fbb21022dc47ce8b6929d62d4aa91ce192441548640488032a39547e6ca8dd6a6d74dac42052038222065c901551d909609e49e5551ba55e4d2482e550da31641829eec17f27ba03dca8655199f8e2a826d7c7c30e724f12a7bd4f71f3d3bae62c8c5b1dd60d9c1b28daeaa2f52e4a8ad14b2a221fe442455139bd64dd2a88d14b02864aa4795550fa5b23a7c0418e1aa9d7094c12b921b29d55436045808f2636038c9b3550b9e3242ac0c3931aaa131834a158dbd1b6e1b32a83d2f303414c564d8883b147620f44e392752629444e0879112a26344c47ac5505909605fc1fe93caa1b343641d55503835e069c0e0883ea90b059ca425501a6a23142a40c2cb04225202a7fc18924ed53f68d287231ef953ee0438035239a053c96854f996fa1a3c5bf54f7a95a4232a75c189030e386c98f94eaa9eb4d2497754f3a69612cc25b9466a96f044401a81af296e4b62993c587264d53c680a88ab202d53be98f8f72a9db28ec9a994ed1f3e357c6b0908d1f124c5473154ed908a28ec9a98b871f3e2df45bf908d25aa398c9859314a4b72df45bf939d24b55276389949ca9d739d4a48535396aa4d4c42254e988ae4a72a73c8410b1212cc9af945fa8be411aa72c83f149e47bc84354e39cb6397c8c689b0a97728ec41f8a4f23de52eaa70c1af27fd537e7998e4ca54b508498192a4a9bb021c72654db96e25302a5ac2cd296953665e68bcf29af0a7c1528854a1b72da47dd90daa7ff00d49ff5077a0ee0e9aa6ac0d325d94a5e1c592969a5b0b3469654d38236046471694c725e553465ed8bad266e2f04701931324dd533e56b8e6ca99b026471694c8a33f31648cf8c5a9dff48dc79e8efe9a5b0f9419a94c522214a1e1f28dd51cea4a1a67ccd0119f234b2a65ca6b2839532604b932b298f49dc88d532f9d564cbaa62c27f2969530e23b9258a65f39d49978dd4a9832e1ca1054bf806a4b426f4cde926e952f67159120a977425c78154b9806e00d47fe54b7829e04f292cc58924b14b3e5e68bcf289a0a9414f92cea96b019414a54458e365112a59c8d70f713f5607b8fd4a963150c3c68537277316d4816537b96ea42d47728b5517722d749bd8b71179a2f3c84086f516fa2dd485a8ee516aa21145dc8b5d26f62dc48f693b9210152be7818a94a95b3c0c73154ab979a2f3c8f691f8a95342347cf94a7a10a4eec87654a596be2dc28fcc6f523f1528e73193dea9432e1ca108baca93f18049e6549d895a518aa4dcbb9155a478c56b8e6d251e2aa455f90b716ea2b4c5c58e6b28362d7485e90db96e24202a04ca95281141de83b90db0755502654f92eb15525022a4ccc3d17824c4aa4bcad31cd552567818a9515514a6e14d8d012535524e0658854a00f401c422549183f240f269ec3d91a7a0a6a802c2a92041401e803886f2009422e8458f9ea32f433496491972529511674a94449f9f11147e7548fa2763d967b28848a91b0e6441f548b98b2366c62d5489a1ea3172a43cbaf17822e949ad5485836a04f2993c545264d476e3a391daa867417482d9349286545968b28848a227060c88951658ff24592a41c53320d9520613c82b9010e0ac2a3fcdd7220b122c882547d909251ee30087c30ff23caaa3cd4231f2243b47e48b52a8ef021c9a59462a8a7514c4245475a10a43b2959c5f72565442e13c82b9221544a62c385891bad4fbe55a93ef156d35e66bc9044a2f721042e8917b2252376a9bed37d21262ee47e190f2a8e72df48aa8b7e9d0f110c27f8e86a8e318246bf5083a03240548ab9082a8df18047ab4fe98b263fa2a36ce1925b151ae42087f928d314e497754679082375c41f85870a624e2c78c54658bf23ffaa31c64b28c31cac384545f9ae63a4aa2ec84108fe392a6fcc7f91bf14836744920ca8af515c41f545b90960f9488d94599c364192a2bc37306e20dbc1ba8377246551563899046a8a745bc8b24fe9891a3fa287fc5f90e8243faa28c5f921fd458623f9160a89f1c6c3008ffca88f027ca23544da3da3764a25cbcd05462f3aa24c71b1d2a387a91bd2371e7d35766ae8f3ea88f027409d531d9bce443295dcbcd179e47b495d8f22a7c321242ff93e0a58f48ec963525588f64952880c5f92201470e34a91c29c0f1154703931d1bad51168be84451f01510e739918aa883) (ReplayFast.packedGroup 6 0x502c41f528b87fa0bf417f932b035e41bc41f5287859a02c414a507f874220faa4ed0eb202554c6a98817f07ca210441f81110382192c1ff93ab25b2069c9a5883b269211fc389949d0e1220f483f806922b2022c047928722224a2c9e0ce7f278154c65f19399189228ec94990a71caa507c5448a97215e2b2c7128841177231a44218a9f1f8e2ab45618ad71cda3964a98870f29da212461a8ecb107e39841d08111283a2da454992eb15a639ac9a783ff29d63eec51d9293214e3954a0f8a89152e42bc5658e2510823f1c5568ac315ae39b472c90b9269e2dd45c5941b217a2f8c634949d13923974a5d8e63211a3e7c5af8b712102206c64554eb90764ba48c694bb107a398c40d9477211a322c7268f9f29d554d64ef80c713b953b6a9886410e1e210c42087c30c021fe441f811129da458442054ed907606bca5c918d107a530c395946307fe3c84260814f1e8a54429c4cc8b174a4deaa98ca3b2526429c72a941f15122a5c8578acb1c4a21044218fc7153e2ab45618ad71cda39645aa928f2a622da45ba90b527124ba49b1941d15262aa49df941b217a4bac5698e6b16ba26cc9cc94ed17c62ee4634883f149e52ec8f7918d1cc620f44e3908d1f3e4d4c84294212a662ecca438bc52622431487d93371c060ffc937881b191537a64ef89dd1bd246d26c3cd870dee36029c4d3992a622da4a76949d107a463441f54ed94764a4c8538e55283e2a2454b90af1596389442088431f8e2a7c5568ac315ae39b472c8b55251e2dd485a884517c62ee441d89b1293a397c4e49363283a2a4c9758aa915a64efc735941b16ba42f45b894ed28422ecc5e290c521f64cdc701883f149e52ec8f78e63211a3e7c84292d5290e4c4463483ff24de206c64552d59f7e43b44ef89dd26162df45bf851725a954c61d0883ea7334e64a98833707fa09e440d8e7caa634e640bf833f066e0f94420953103864e241ff8e7f22e6023c03e883b08fe206c73b81192a6a40baa98d39902fe54c41ff94ff04fe09f49799502a9ff0cdc9cc83ff103639f2a98c83d293a20ea9ccd3992a62463441f5531867a0f94a9882792732024ca7f83fd20e20cb419b8841107611fc38d953b1092404c8ab903b053e20fc1ca839f0222472487555238bf61bbc9e45399a9fe54c41fe8843065a0cdc1f2884123b220f49cc83a1107d4e6631c883f072a0e7c0889399010e06bca6e91cd22b64cfc92f81870312053c893870f0e56548c4249013240643ac01582c1251237fca9653999082210c13c83fd107e47bc51d9293214e3954a0f8a89152e42bc5658e25153e2ab47e38ac315ae39b472c8e5b26c6507454992eb15a639ac9a78fbb216e2da45ba8b8b283642f41f28bb9262a398c8468f9f16be2dc45c3942117662f1486290fb273221048b0883aa73330d48648ba52026455c61a8849107a210441d847f24ea26c47dd863916d2271c7e38a89147631a4395881b102e20445278c8b20ca3df49f4925f21da416ca4392a91c824054964838b284e2d4c7718c3caa471f0c30087392a2d542614f829aa9ff54c442294ff010e0ff419b883f022247340aa881b272953fe422953107fa09e419e833707ca53fca5a94d3103641940c3927728b6502c41f54ff908220ec23f88452a620ff413c8843065a0cdca7f884310762114a98833723b254241d0883eaa1321043fc847f107a0ff413c83e50e2612b440d872b0c964194a84883f102e204492f81871efa48e4a64905d2a4648daa7fc84920260e2c8ab83cd079e405495480e325de53249a4883f072a0e7c08891c920de53fc9cc539587fa09e41f29065030e0624a6492772436516aa98d531107a0ffc9ca8b691fae47e48c6883ea3f328ec94990a71caa507c5448a97215e2b2c7128a9f155a21044218fc715862b5c7368e59139239749b1941d15264bac5698e6b269e2dd485a8fbb1716506c85e883d17c62ee4634883b136254ec61a881b19162e945d88bc5218a431c41f91ef149e52ec731908d1f3e2d7c5b88b8728422eb487d8bc1266e4b24a138c3d2622521c8fc8bd69faf54c441e8fd7231a20fa7ebc81b1916204440b8a3b2526429c72a941f15122a5c8578acb1c4a2a7c556884110863f1c5618ad71cda3964a9889c91cba4d8ca0e8a9325d62b4c735934f272a2da45ba90b515522d549df941b217a2d745b8884507fe20f45f1832d066e2ee4634883b136211fca76942117662f1486290fb266e380c7eb883b0e26210423f864b10860cf419f83e523b21ce43fc911f1ed61c2483f883f298a044441d8713108211fc2c48e291bfe0a5413e8e732a164d24a7354c5a98a4d2482392ef0a62375c6b487b90eaa48f2a62c1c702220f94a628f192156542c047818704fa4a1c8388d01015e3afc79782a322193f5e4248c3507164b245d290151e3a4064a138bad2552455c61e8bc125de4c449a485cf17ae513495d8f4f006616d42a18791205a3f5ca9b813ca027404c42451f9a1da2f345e791ed23f2508aa9dc83b22c22102a9ccbb9257649e45ed8b87266e50849648bad2932509aa9bc111107d53d609e92ab29e93dae420847f0ff2447ca795395874220fa809d019110e404a8fcc9df13ba147406391f8aa6b42ac95494f4a1d3023c874553190862a244208bb923b2530ca9881af07fe205c40888e31036)))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c5ed4e6984023c4aa04c7ff1be541067ce8fbb29814f2638793c91186410285ecc6104de522a7f4c4b11fd139665e38ba517594ede62c92bf18b54ade29b902ca43f0a0c90f4e07896a35347034cd999b2335495b536799ba33649b34ed1830e33647684dc18dce37043748dc3276d4d7631e8d5726b93b9e31d84ab1dcd4b6e66b8cd525b542c68588e589c4b389472c50b3a16242ca732ce2521653b1e7638e64a837506c85e4ec1a8362ecaa0fd41b1761383e707941ea14f429ca0f4e6d95b239b2a0eca6d28394f769ee8ec0a87b50f441d517b9ce645eaa08d411108d3d9e7b3883a9dff3bfc41e5445a88a2112782c7171e0950ce70e94329d0f3a1c41d54518d365142a18d43110753da66a68f68a653357c99453099aa24c228a1c2e9022a0dfc9195287a2761d3aa3fd3490bb1530e35294c2a2270be488953278e7a4c9a916c473245945868b08846a09b41344244e35a55238d2a43d487108d43a608d90e8a9a73c1ca6954f1a9e22122a0bd41728fd544e4ef89dd2a2646d27cfc1f12079502e10e940a9bf337e44205291a5223e7aa05c113281534667d687190d9940267c78cff20114ba6974939a9cd71c6493f5089a11239aa69fc8490f86180479552a38e1e1c9ca915359908211fc3fc94f2a8cb1c948ca5005855e4012725c4b3096e375a69ec5df1d1d532624290429bbf122c6ef54d3a79e4acc6eb4ec39d124ce2781cf032121467638a8f2ea3bf070c0bf9172a7af0ff49eb51778e4e492ca91542ba69a45ca9ebc17f27ad54261079490aa47238c3844deda86e37b47a7510b860e0c2c9ccc14110d204fa72ac03722f94d8e9b1941ca8432e24a10548187fa5202846d2c9284952768c7949caa63207ca985401835e0464a0052e9aa322afa69dcd3b10a94a2e9f693c49c7b080471e54b5907e293c8f78f9099f333e414d5077835e044478a91ea9cfb49dc90d507f83ee41c2a98d53120fd3d9e79e8f671e7541fe40d884a9cb7396c72f9257136154c6a98907f1cfa0ff40bf82fd05fe4cac8b981c1107d39f61fe8279103639f283fd53107fa21048ec884320fe41dca5a883b010e06bc41f8111231a41bc8e6883d029e1caca61928b040207f475a8e1708b200ac901813d10924ec43008f452a294a2ea9883fd20fe41dca5a883b010e20fc8e681af20de21040888189029e4a2c7dd8b6915962a249749363283a2a4c9758ad31cd6210c7e38a9f2976398c8468f9f16be2dc45c39421177228ec94990a7283e2a5c5568ac315ae39b49a78b751716506c5d98bc521f639548578e251cb242e485e90c502aa293c4d9939918d2206c1f28f13231a271c41e811123de0ff413c8acb177228ec6459069272a2d4c84290ed290e3904701926f2216455c6989523174a37a4771510b85360aac88e945aa51744ec1759111109200ac3e186010ff25442a5ad0772a6241fc42183fd296a4a2c41e80932216497c41f81111e3247249a4881b02220e7c1ca871b108211fc31c827907ca476483491571b4241747e88f7f2a12080419586751e6e4e5470f94452762420a885d173038e20fa945d53120fe41dca5a884108fe18e442191d9245a4a2c92f8187031220fc8858201065607f4a15932b1baa3dfc6ee9177076a477c7ae919d202545de6ee88431082476431c942b1efe19f434181110e3611fc1fe827907ca41a48ab935f20b64d2491092a9267e05540a793952866050c9d8802b08963abc3958dd71d6a45dc761510b90820f94a989077296a4a2c41f8111073e0e541fe910b030e09e499582af2079442e8e4881b2a1311fc13c906922ae458442490eb0582542493d54b590820bac8b08848a0ef54c413c884520ee20f4a5a910b030e0624a6992772236386ca05883ea21754c41fe9077107a024c8b981c7107d41dea5a88452a6241fc1fe827923b241dca5a88432a6241fc422827923b2442c0c381892992534c93b911b0e56386c90d8f371a7a0804325866e9a7b2114a988279030e53240c4927729a6446c70d921b005e377492f884108fe48b41fe939907ca20fc1ca839f239205540a88f1303464d1c0d88d3d0582463c42a884906be34e43fc8f4520c64bbc72592ab1bae4ec4a324d3d84f20ac469e9358a21752d4a9883fd04f20f9440d9064a0ef20ec04381af057200d48119077030e0624a69927722163a7c88d92a325ae34fc0aa8d18a0ef0ff441d8087035e41bc41f4d199a3241da945c3fd07ca09e440d9064a96b2114a98827907ca0cd417e82ff296a0bf4a9882ff2656211483f83fd273231248ec928b10820bac42487f905fa0bfc995913b108a210c1fe91d908fe48b4943925f0312386c97992771bba1c4c395921b1e6e20fc0aa9347239a4bbc2988f391bae19cc8a1921926bd4a1e93a884105d60bf417f932b18660c9462c833514764a4c8538e55283e2a2454b90af159638944218fc7153e2ab45618ad71cda39645aa928f16d22dd485a83fd04f20f945dc8c6922e6293c94389c71cb620fc9b1909723de0444a0e8f0329ba2a4ca04909113622b4c9df8e691f7e39aca0d8b5f26a642f4a108bb3290e2f1486290fb2192390486692c918a2318494a881b19154a2e41d81af057200d4811928b0312386c979927722164914a8792a31e6e33bc69f8155074e436471954b5907a52d469692f324ee) (ReplayFast.packedGroup 6 0x120c76f5365a6ca50929a3c83b1d761114a0c545b8b7650ca965d0cd175a4a545e392ca9a2f212407290151a2e04faa8bc71328c136e623f883aa11321042da85870a5a416aa8cd1570fde3a6aa49d49313bd399e733951921114a7e18b90629b17362c94f8db8a2033a5489a84571d2d40965eb8e40a8bb521c720528da69e2dd2813c8c71dbd4b763b892aea5cb4d2c972512b9bae44aca66c5311e55518625694609cc34d2c98d92e5a5ca1c22a46d48d1cc13f5642183e903063f52737d18b20d934ee84892e89a6b34d469d4eb98a6e3ae2763cec71cdd4e1e5be8b7f273a48e4345918b2a0f49e40b294329d9b26c472f94bb1512398a778d239246d4a9e72f92a7239a26c2730c81f1cc14fb69759496a517277c9ba89dca72b2d7ca684e619cc21f0c8ec953107fe4e54421928b27da021c0d786411de14fb6730883b22c22102778cef102fe4fb408c87b91d9a541c89d8e90a51705fc8ec928b23be01f441d916110814a2e41e90bb251620ea9cace612a620ffc9ca9387299a4b748c6883ea5bb20f4247884124be06bc04386010f861c1c37f86f90e0a4b74a5c9027107a123c42087f90c024ce491c8e89088a4a343335027a04e517475490251ffa20fc08891cd029e4cfc8809516a8bb20f424788410ff21804366912d0db63a249ba928d253a35b433354cda70e4e5473083ff29ba4fb43e191d90c823b343dc913b248944066b38f44a1ff11f42439042a70f4e1c730511d86760cdc8324fef915a3fba9c3c83b22c221029cace610c021f0c8ec953107fe238c3879395297206bc42087f9270e4e548c6883ea70f20f495194c3269613047a293c527da068ca88814f107d4a2e3e192a32696130425f8e4d1e8a4a2a9cac70f10764e549a69386a72b1f0c408881711c61c3c9ca883b217620f48b981c7107d4e5641d860124be21043fc933908fe48e474484450cce1a5c90c85cf1f59398640f8e60a8a31d04a2854ed9cba425a730c8451cc253b41ff93950312061c93b8087006a20fc08891cd02aa447496b8e8d2222446a9cac1af010e41bc41f4ddf96ea412e5c5941ea9db53b492f883b1cc22114a9883ff0312061c420927708fe412c41e8ddf107e04449ca82fd22224cac6ee921b02aa488487f5395aa6253b441d83ff1cc2412c41f811124be20f46ef8845030e062493b8841272a0efc88094cd28b94e56a9894ed108220ec1ff8e61209620f441f811124be377c23f8845030e062493b8279299a4e54a2d81551bba4d1c87f545da236386c6ee921b1bae0554910945ca1ff37e479c90ff1bad412e422818920964444a05883ea09721140c3818924ee20fca058e1b1d1a446aa76c83b1cc254c48ec83ff29da412c41e872d241a210423f9217103a172c8828cef107e3ce444690ff282e375c9b98ddd248a444436a8ec51d01485e90688431cc20ffc90b82fd05fe4cac8b981c1107d485e1ff8e6110364912762ce191d89541e14182852656541a906d531209620f441d8e6107fe2104916920d22760bf417f881f242d4836906881d2489483641d883d10821fe4247872d248a1f9c3f19239241a182c90e5217908211fc3fc883f107a4cac8b9906f1c324d2490b92ef08b214c4703521d8db61b5a906c47f107a123c79e920d107a1cb490e84571c3250ac94e524584f24912825ce612a620ffc82593d7227620ec8ec88410ff211fc9ac881910263fa42e5858519de3ce49778e49296616cc2dc87bb0eaa346493f535985fa0bfc7f19173038e20fa9ebc843103e4f5a825ce6107fe412c41d953126b220644098fe910821fe423f85cb0b0a48aa825c84327ae207413c8e909c0f375c79c9450a45748ac677905d1e7216cc87f8dd71c0e4d7c744860b0bfe1b3438c936b1dba412a9acc3ff1cc2024c8b981c7107d53b61d0883e9cc354c4730872516d228eca769099103e4d64565881b1916238c5f18b551f8631a41ff9293214e394ca7f883d138e42ec4d9953b24be05fc4208a8910862a7c7e38a97107e42b455691ef1cca2b0ca6594cf15264a3c55492eb16ea525c85a93bf16ba506c5b88e592696293ca5d8e6327be4214a999421175e3b045e390c117b64cdc701950324de4c445eb8ba521e139665aa8acb02fe21045448a3b213247bca658a9325d6525c5ae8b7110863f1c54f9293214e2a5c5568ac3299e4a3c72990ad1cca2dd485a8aa9277e506c4d98845006a322c8e68a4f240652ec6198e6327be4214a999421175e3b0472c90c117b6431c99b92c9284e30f498894eb17ad54eea9883ff26b253fc40f81af2a7620f439288e321fe207c0d78845006a123c41f8111034e38640a792f725a24aa49d8906f229621049a594770ff2530c97c924308b2375c7a285872a2236ec35f90d8aa77210c938883eaa0720f4421848f100e185c8ca8dfb0dae4a347445271822249c2a7fc81f231a20faa75cba521e139861d0883ea9db397472f89c91a5b42ec4d954d196ea2e2ca0d90bf29a14d6640f88e32a620ffc41d90bb0e2620f487f8f932696477c9ac8842a04b00d415c90249c6720f49ba918b08ae384286cd18b20b54406324910099df21042c78df8a48b0f948325353a98250849ce908525a64f7aa68cb71283e53045e294d0a94721045448fc729453f4e5a99040a04f409c8118ea91fa55276a4e88489f7f)) (q (ReplayFast.packedGroup 6 0x4e0435286a129764e6ca4b94a316be0e845b48b710c961a64351839f072a210c94990a715322ab48f194cf269e3e1c72990af21622ddc85a941b1082322c5dc86a7296631a47dd94c11d822f1486290fb266e380c84087f90c024dec30088410ff23eec5b486990d46212c1f28c8b1772239c3538c6902220bac1c593cb174a418c92f83cf062e5384884883b08fe4f4ca68883b24721c0437d93c31b1e44d48978d6ea9a353445e6944d29ae41ac68d9118a6f730cc9bd864b0df635aa9bdcc4921b6316462d91f106c62e94a9c549996aa4214a108ec1178a431487d93371c0652643fc937b10821fe442583e519160444175838b27962e94831925f175a0f3c18b8bc129c2442441d847f2a322f5c9889351284e30fc87990ef270e43b29bdcc332592509c61e9311290e43b45be8b7f273a1a2c137918b29164dec6248337223a497c96a884121da2dfc5be868b273a462c3fc8fc71512044456591ef147606bc92b883d138e54cc4d9847f2472416c93c92a9272d4b5641d89b108fe4b54a83935f138e08bc9a4911b2a1552665dc90fb266e322c4258849186a4204175838b25922df45bf8ba51e3a509c1378bad289a52626cac84516a6410490e8ec1290e2f1486290fb1c82380c6ca93110e062f8a6cac6a3191649bc9a88d9525fa509a85ecb7d16fe4e7485e9294a72f059497b551982222f345e7944d29ae06ac88c4d6b8f861ce489593cd1ad61dd43374d6f9ade19ca840d4c1177243ec99b884b07ca21046458849186a3b2c175838b27964b248408ba51e3a546492f9427272e54e45d68c3d29e216d45e0931125522f5c9b9905a9b2b2114320884111ce1ce43fc916f0f8618047fe8d691c16161c6ca95270f1644848c5847d20b5541e91c9506a6f72da47c38b77216a506c5dc90db174a4dea87ec4571c564a729c0d4b32a62210c9c0884910823fe417590fd10364d0492f9244a68352cca988fc3159620fc8f78a3b254e4264a658843153e4a4c8538a99155a478ca67884115122a4c9759497269e394c85790b107422da45ba90b515524d045a993bf283621147dd8b5d16e2530476090c1270230d4424864b0e4a206c90b8bdb219243f45d28bad191631a47f491cd107611fc97a951f284a4b247208bd721e24874a5d94a2aa3f21244208ff905d60cb430b919523b6404c3378f7f22ae35aca8f905aa39b021c8e64fe9959647bc51d90992996210c54f9293214e2a6455691e3299e21045448a9325d6525c9a78e53215e42c45b48b75216a2aa49df941b1f762d745b894c11d8243048648bad1c3252eca51921d21e22f5c72092c9284a201c8a68fe8a1fb52cca988fc3159620fc8f78a3b254e4264a658843153e4a4c8538a99155a478ca67884115122a4c9759497269e394c85790b107422da45ba90b515524d045a993bf283621147dd8b5d16e2530476090c1270230d46348be31036431c645921717b64cdc9649427187a4c445eb8ba529762eb487894a324394d06565883f23de28ec95390992996210c54f9293214e2a6455691e3299e21045448a9325d6525c9a78e53215e42c4a5983a116d22dd485a9381109254c47fc82eb0e4a192c7e18c6907164d04a7d883b08fe1c4c40d8ba51dca510c92f9244a6834e04424838b296654c441f87250c9631a4a4e925f296e20ec38993f32a4620f49a59340a8872e94424838b29f620ec175884310823f1c54483a116d230d456591ef153e28eca2190fd262a293ca518b5f1f0e2dc4a0f90c127d143f60e3940b012621241c582eb22e6488470d90830506085c1959078a7d3322c4d88acb107a271c9f49421242e2eb45ed90c9284a4b247208bd721e243b47dd9532a88721041968617232a4054809866f2552455c6b8944320b553ee08894faa683071c9a0549d908620fc1d088411036322c5f1938110920e2c56591ef14764a9c84c94cb153e4a4c8538a99155a478ca678a8915264baca4b934f1ca642bc8588b6916ea42d47fc82eb1f8e1c943258fc3073e0e540888a4f2976528c5af8f8716e2506ca4e8acb107e47bc51d92a72132532c4218a9f2526429c54c8aad23c6533c4208a8915264baca4b934f1ca642bc85883a116d22dd485a94a316be3e1ca0d881b19162f8c9c0884907163fe417587250c963f0c1cf8111035e495ca5f803502ce053c790950f03461c3c87e934b16aa4084a818d25220a472c74d83cf1ec1527641d89b108fe1c4c9f99523107a27249a581c723923c6491081b1210652741968353260e524ca6094231d8243b45d79364a9670e6441f52a79cba4a9c0e389c69fd3071c90a912710794d664228b531f762d745c5941b21b53cfe2568f3ea71735ec94e52aba2964aac9c553d7a69206bc6dc9430a857211431b866b2069381e0c4808b22e548765b48fbb28e93a063438edc9d8b2114300871b108a1f0c3dc8ffd087e3d127b2d13b1ec937b65e782a51bd93d8e6ac8f229b2f497c9e58f4b20ca21248ab913b0c021f0c6cb8f62a91f4f2ca479064a6e71acc5e74f6585d63d92a0bca9325d533be422863928894d9661a884921822f1c9b24f63a79e3d8a90fc221243d4e06a469380a6cb431c9b25105986a21245ae8b7129823b0486090c7284a4b2499b8bdb178e2ebc87694a32109485e5e38ba51759528e54f94a310854b9603e92e4a41b) (ReplayFast.packedGroup 6 0x1a3442b54b7a96e4ec49e28f4508b219bc3398e13253a36c46bd90e31c6d52de01a9257035e0f941cf83a1022252dca5f813b1a22061c0b4814f1c6a543c07782fd03fa46cc86b929b21ce0af4699901aa77f20ec23f93bf10760f946458acb10823f1c51d9293214e2a2454b8aad1586533c9a78e53215a42c45ba90b502220bac9e5838b20c62e9492f83cf062e4e748848ecd2a324f7c9ca53bf98664efc325870110821fe434c8bb90d46322c47386a51596210c7e38a9f14764a4c8538a89152e2ab456194cf23de396c84c94cb15264baca4b934f1ca642b48588b6916ea42d463481111f7646ac6cb87c30c023b9c8a3843f171648e4a5d883d1e6e199ca0d8e952946071c77d8de716be05a48cf90daa77f2d545ae93bf16e2506c86290852976528a7b2c8451eca365ca47906322ae434c7628e1f22de46ac3e186010e021bec408883b0cfa377476492571c36359441e91b31d6a4a74186914f1c7a483c30d847d1f9a141c86e947ea1a71a8c34c8c491772322c6348849186a3b2c9ac870317c5431662494211d822f1486290fb218e4cdc93792c926223144a4390d3217a43b2871ce3d21c6113a6d7c83d08b2384c267929caa7346ac22c86730cae384a9c4cbb919162b2c42188411f8e2a7c51d9293214e2a2454b8aad1586533c41f91ef1cb64264a658a9325d6525c9a78e53215a42c41d08b6916ea42d41cc8c69109230d47659389174a3b9486d8b5f2976528a9c0c83f291a1a643518c8b254e4e04a4695390e062f8aa9cc843107e0e644208ff9291a1a9c351869907ca0cdc8319157223a497c19e8bb91916239c1d08acb1f8e2a7c51d9293214e2a2454b8aad1586533c8f78e5b2132532c54992eb292e4d3c72990ad21622da45ba90b5155231a495381112a7252343518843107e0e6442086a70d322ee45658fc7153e28ec94990a715122a5c5568ac3299e47bc72d909929962a4c9759497269e394c85690b107422da45ba90b518d24a9c6d78fbb186a2e2ca0d8ba5283e2f1486290c721022dc45af94bb294554e65aa8b5d277e2dc4a0d95390e724c9c9e28e0b0e021bec408881727621eec98387390c96210492b883d08b23df470986731ae64a72983c83b08fe4e74a608ec1178a431487d93371c064c1c8ab8841062e1d643ab93c320b6370c81f530798664b24a138c3d2622521c87690852976528aa9cc6a707ca0cdc8319157223a497c1968bb91916210441f839918d20e7c0888843109230d4a0983cf07162e9478e94f1283e4aa45e290c5218e4204a9c93070b6a4db46dc905aa7034e043818be2a7032b2c42188411f8e2a7c51d9293214e2a2454b8aad1586533c8f78e5b2132532c54992eb292e4d3c72990ad21620e845b48b75216a2aa45a993bf28360e644228daf186a2d745dc8c69270252eca514dc39b8646926dcd4bf1b715236421883f073221047fc83a115963f1c54f8a3b2526429c5448a97155a2b0ca6791ef1cb64264a658a9325d6525c9a78e53215a42c45b48b75216a2aa4634948d2a62212461a8fc321ca21145a98fbb16ba4efc5b8941b29823b048609425107e0e8454f8a8923de28ec72d909929962a4c5548acb1082210c7e39293214e2a5c5568ac3299e4baca4b934f16d22dd48728b53277e21147dd8b5d16e25304760870f07323fe4a46884905d654c43928fc30c96044419688070c2e4654809866f1ae23dfc8ab8ee910362e942a18c8b242e2f6c72094fb10764bd423f927b21121b74a6988171dee50c2720d5311f86210c4208fc7153e28ec94990a715122a5c5568ac3299e20fc8f7909929962a4c9759497269e394c85690b116d22dd485a8aa9277e506c7dd8b5d16e2530476090c11ff2523461a90c9175a31a45f193372592509c61e931117ae43c490e94bb2945509640d8c8b242e2f6c5d290c9175a50949648e4117ae43c490e94bb294553ee0d794dd010e497c95750e5908620fc1cc88411ff2523442482eb074254c43928fc30c962b2c7e38a9f14764a4c8538a89152e2ab456194cf23de396c84c94cb15264baca4b934f1ca642b48588b6916ea42d4634838b10364394a7d883b174a1c4c23f8ee52886497c92250e5907e0e64a98872518d24394421883f073221047fc948d10920e2ca988c69296e497ca4e50e590761c4c85d9523107a4d2c0e3917324be52727fcc84b1ff21a8ca984d739ae600dc26781af0222195c71b90e50bba4ae40d7811106e20dd47a3903d029e543a95cd3c527621f0495c94b72552497c7b88da728fd338e6708ce2a7a723949e94ce399be338c8f54edd9716506aa7cd3df1f8e21029cec84116fe4e74a7c8edd2a0d4e064228b53208248747609487178a4c4486290fb187a431c99b92c9284d4a9e953884310824e0435183ff10954e6e7dd8b54a7030dcc1ff8ff92a614a9e565883f23de28ec95390992996210c54f9293214e2a6455691e3299e4e04a5d939b292e4d3c34c8bb9296631a472990af2162528c5af8f8716ee42d4a0d83a11b2a4e043818acb107e47bc51d92a72132532c54f938129764e6ca4b94a316be0e845b48b71073e0e544219293214e2a6455691e3299e4d3c7c38e53215e42c45bb90b528362a244208fc7149e1a8c645884b0d322ee435394b318d204445f1949917c62b2c41f91ef14764a9c84c94cb153e))) (q (q (ReplayFast.packedGroup 6 0x13f436f94c8a7874f0c7498844a75f07a49d7553188fe4a62709c6531c2536e6342826710894c76222844b1bb64c74a884d7b8cee3a5c7344fd99b023f646bd8dda9b5f36bc42152d396e24d4ea60935316fd4fbe9f792d29b871bb46ed4d73872e0bec7d9546da63e375473a949183d652427dbd2a90a5e4ffa770c3e51dc1360e8308d831f6d4ed676f93b520a94f6642482eb231e40427bbc83b22be174423f88c91eed4b4e7e392d3108637949ec8dd89b2f365ca369260a77314cc9dc50ffa3163a2487f8ddaa60f11f482152b38e8e4aca7e5c84b07da201c833817f1085506624386df0dad3c06893914d1e025062999c083005a4cca6a2cfa71e0e4f12a20d1f52882481a6a3cd471a8a3f2ca464f398fae3ce43dc541782fe21045449416a09306cc82453279bae184496f4faf9f5e03d46ec540d830e5032a02c843153e3f1ca0253f98faa1f648d252a1a5424fe2840d1570fc2418a7f7c84b1c363fba876c3811d0a3e8285ec6831d2d51fe0b280e50289474634191d09b77212429c87c51b754bce9798e4c9ddf4a1477750dd887211547094ce599ca49e2a9cc83d1c320704a9c8fea9e970ce47115353a9824d4c3458b7ca8a31924a284fef90963fbc7a55033889608fc8194ffb908a3fec81a4fcd807221129c0c3d9270150f6072816527313e8608a9232a4a335846af9251251620f28e2c5350f461da275ac7710eda3ad2a63d3490b960682707ce0f14c2429c9498a3b112a298a795d16b1e55399e73388409c5b38b4a63512ba2562122917d1bf245d354e6a991c49c9f393c7d0533399ae4cca8cfce4f233d4f5e38793d69e133c2441f4ff99ff220ea9c4ccd527113ea61098fa8a37346e44245245a48a212a972c08725c94ace34d92b2a7f34fe4423536799aa4d9a83cc20f20f140ae13f8189010240aa813c843204e418286bce1921ad487e17e921e9da33354768535d9aa24d72a1dc17f287533966748ce5240d3a4e7499349287942364248c3521194f269e488469fa73f4c4224f319c623cc442353b5a4be0fb43f29064a28b451441d4faf9f5e33c49da4ec983ce4eba81cc6832071535601f8e9c9f1b20fc0e38f8c9c6716d471952eda5da53540668f349d8b20f416780471c4d47162a091c49ff722e47fd4cf19f5e33c4711500d911e4032869c7c3006a2112a47c381297d41e60fd9078a18b212c13c9504a1b71954a3052258fa648929c6d38d0685438e8718dd89d4f21246ec81ed1d4d467e7d09496a9472f6498851478ed208041ac8f12a56320fc8868dd901ea4ac26cbc8430bc249828d5c8450c023b5e42287c31dad4e864228637274133f642583e5222241a2823d349035e411a683cd0719fa0a6278bc1af1e2d4e566ea8eab26674a1499951e395264a0455791e2a05320ec0d79028a8d321042e89468aa3320ec23f87131d253b36392864b0c2e19ba78fcf1f0f960502884c2cb25d307fc680549fa93e21227d0ce5f214a295ca658a951f424ba44204d3382d24842873c169006254426d1c83d224252f422b8fd89bdb37b45e64f2b9e563ffc6d18f80a6b32da49a793589ccf421c733529195424a4290ecb532439495e97f86a307ca418a89cc8470d4a44e2962c2fb2589481e5308a63107e481c92b50d79bfe13bc7f84cf5a296344467a4f0982d200fc78453cfa79e4c246eb4e378ac2157c7fe50e39e6a07d41a64f7790761c6c2249044a9370b2c01f80451c5a4a6a77cc8450c723be29cecf3d261936be0338f8ea96f3b9485f529f9cf6376a8c3c1bd230d45b68b68844aa73123c4214ecf9092448480093e11d9d495e0b78dd8a77f0d7c1ae8854a71303840789366a0a308048284e719bb239c401f8258a41331247659208a37f46fc4224d0f87ca343a794c0f502c545168a28f2908f64c32987d30f18b13d962478e890c1e201c36b5265a4ca375a9c0c3e110a952f63c38789297952361f093fc9a571fe48954f8f90860f9c07e8f8ea507210c1f392829e1f1c3c78787089f530e047d44cd987ca3362693cd271a5609628f3c0f506ae479a953c047059e1a1412c4d3b95122a4c69d8840a23b447462452eb957e39b2a63d4c71ba9377e9478ddea6b32dd45dc93589ff300d415c9022a24b44944214e5ba3b2207c72d83ff1086210441f83991ff1396e565884310823f1c54f8a3b2526429c5448a97155a2b0ca67883f23de396c84c94cb15264baca4b934f1ca642b485883a116d22dd485a8399254e192c7fc948d0d4e1a8c34c86a10d4a239c1f293811eca523438193811892210c41f839910823fe4a46869907ca2ee43518c8b0d4e0e845658fc7153e28ec94990a715122a5c5568ac3299e47bc72d909929962a4c9759497269e394c85690b116d22dd485a8aa918d20e7c1ca92a717c64e243fc8811102e4efca4692a7107e0e641d0864b108621047fc86a70d461a649c08c4917c64e2437d870107ca1a943508111153e06bc92b8035107a54e4175929f27fd54e66199539296e192c35287010df6495c41e953916aa205c40888410ff21a8c645869918d211fc6d78e0b1e8a161c9e293b12472495c41e8035035e2a248f78a3b1cb64264a658a9310823f1c94990a7152e2ab45618e53215a2b2ca6790b116d20444a5f813b273a05a4954949b20b6316462d948b0b6e16e42d9879b1eee) (ReplayFast.packedGroup 6 0x43b29afca4f29d94ffe18b93fea72f11f42db9402a41f0e6417d920ea9af535c55452b1a562376a907c115241d3fb68dd8fec9cfb39f48884ec38d323b0a684cd091da154ce78f94b89a8f295c6a3514d9086201c8a654d7a3de52baa5dd291297647bca5794d699e30d0419d8cf09a5721243008d2aa3cf479c87154d795422aa4a6b8e6ca70f2d549c352d596ba507a9c3cce525a647d4a564ce596aa21145b892d329823394a564d6ba95e3c0aa10cf9d2841346e1f282eb20c5507e6e5941ea9af2a24a564d6f87ca4d0ca2c5135991646845d2941ea99b21243fc86a51c163d14a6654d190960f9417d90629fe720f403180c105923fca9bdce8506f552661f291110699500e42087f91c923874a01905a9b2b184c6b84f878fae3b32a59c2eb1e29541e9418a8b23c547ae1fe94faa33720ec8cd84792089369e88191429e8f2d7c7ce52b99c3217840cf5233843e04a4919549d8d4e1a8c832535ba6b6211aa21c345115a0d22a18c3a11a19478603e91e0a60b31643cf8c5aa41f0e0490754879772521a974c3e525d13d467a893049def3b749fa941aa83f412ca0f93f5a7ea2dc2a69d3331ba93ed642292671f69431642583e9218949ee1fd82f106f550760bf8ea49f9b112c7e64e5f9cbe50745279096a9f7024c0e3819e9c833cd4a784ea79e363a9a678ccf1107d406654490191081485e9548237221d4036a568a4f29d940669de94971f8e2a84a5652ab87164aaaa01d34928053db69e59065109244ec7b64d1f87b60f8c9334d0d907e011c0e38d0c9ccf20f44e392752135351e8f794caa82b47bca5651c78f9e471a83fd10d20fe4f8e886829d05424db26a6cd4d27c65052a5dd0912501374e84b94ac9c5f011c7174e819d02462a796c6010e1e40d2a34c84108fe1fe4a344d2195524baa72ece5d283a293ca7653d3a7a6211a77ecefd295d4f4e30087f927a64582694d0a91a5138967299091215e4a0c7124f3199ae38c47988d211e5a455c67e4fcf8b6e3f3a700d2911c01507e5c6941e9d832e34760541b971a506a85acb8b1d814d3e9a790b49b974d3c5bb528fa51e42d2736cac11cd9525e5609496a14f429c54b5091a14e2a62729d0a71ca549ae93590909cc749ac7315099a4d62a5272fce5f2131429672f90a49cbb397484c4dcd9b9a372c6e988451d7a18dc8df511b99b6446a88bd1171095355e6ab94baa4670ba49194d419a82351a993d3e3264d51b6755946c9c9f393c7334e61a65639827d8cfb1108551bea3788469a47348c68f832f20313ab67568844a84b4aa4a125491841e5242a06c2f928193f2e4008fcaaa73071ca9c5333842a4cca6a9cd571aa53c9e0878f2699db121c67652b38c7e4aca9c4c11f2711383e889907ca8f714e4a3d4d29a15e34a2712d4cf1c4934a66948e24a38347045278e0ea383394c5448a97215e47047324f698c9e3da28e0c81f15954a4672e90a49ed311647b4543585f63e82941c843153e3f1c941547f871651fa967d2cf02ea05dca6c54f982923aca88dd11122355496a928f009e4f03e47935087a10e53e28e7c83b1082174423f915d239e3fda90ed21d108942365b48b712549468661a90c1218e46848464d6d9ada50d2a7cd4f92521427627584e90cdd3f0698595351f823e227cbcf97213a317a9add0f126b54e7e8fa939f238141d635190749b9f373c76d4fb1907e07040bf81251f614ab641f83a101fa4ab40e68047201951be3fc946e9e930f947a45459a8b2212a6b8cd710cdd33b623e85b70dbe410a77ed1ef107d4a9695294c09b1745d46c54d07907a018c6838efc99e733cc6765085a69612e40cf5421a98250849fa9084a6630afc0db93309bef0b6c1ce8df6a55b20fc02383a12559464e423869d23253ebe6ea802f272933fe39c8f6ca78f201c9e34eed8e563bb2907c21b07f20deaa98c83b0a02173ca984fb1907e210c1cc8fb0a16f502c6ea4cf1a01a388a99dd33b108950fe423943f20753cc60f58f31109134a68f194ce9b4b36947ac4ea59036212a748d2852755445e88b8e90a1b7086c86d50339c6240ca66eccdd19ae212c17e8e76a5bf185496f4fb1907e3ec47528d2919e142d685a90b727ea2dd269dd0eb202152ee395861327c619ba84bce5f212d538e7189030a6c74d8c41f881f29c54d8e9b194bb1a753f3e42285b51efe3f3c90752ad907e03f495654179596505ca4b4eb194ae532aa02d4171cd934ee4208a891a7605fca02503d843240f2938c17f24e14efe42a93bf1d615156a2a883a9db320ec79e8ed8a6ef4ddc4244cf5a046340c67a4cd9874233627c7c7131f254a0e5568ac2a5631e643ce8856a1a71f0c86954db96d23eeca6d538fa6961a649c74f8d9f1a4ac2895c849227244aaa20d39f288135766ac8d5ca333212c92283e5108e419438991992a4535766ad8d5c9e970cdc7a54dcf9b9e141ca5e4ee19dc2212a738cd311ce1500e954910ea17b115c85e50d3a1a64ec4a01884499e3210c07e8cf125063e3c67f8fae9fff00cc0b4813ca57b413495e8fff2762443a8cad3b107024f12810d021107d35c66b88678a0430e847115403a806408293ed27d1ea9532623d94c8a89f513c4225021a762434c8104ead8e363ab2919c37d2465509601c85730275535641f816929a9439688d830923653e7e0f48f9ea993)) (q (ReplayFast.packedGroup 6 0x386c942950f1bba48c46eb910720164f1470491caa38b21149d08601227e47146a98f131c164f3a9acd1b328b14f3e10093ce9aef47649e24d7d8f8a14e46b886770fb235f47b78d771d3215fa8e5d1d91d6541463509050a38f206c42387f9103e05fc421931729861f1429c8189030e226492f83e5238e44ec3a087431e8a34649258ddd1cea51640fe91b323964d647fa918b1c62416c35a86bf1bba192c89f88451c5a518a8e3d25f02fe210c90094690f8a06240c3889907ca471c7ac8769108a52cc2ff85f9035e48cc1ab830d06a20d4c68d827d1cea3ccc942950f1bba00b46eb8d531bb637946ec8d03057a0afc8c3523385d6226492f83e52366386c6ee92331bae4f14a11900aa5234a448c689c69cb3428461e8ec7189a3f6c631909e9fdb120c7f64ef58b6e3bd2a9dcee1214653fe634909ea4572f3c79186b325c151ee89d82eb28f6212268cd33d24c94dd6923933d1f4e49926cbc8430a8637ec92f8d969c23210c9a5924b267e151493054dd87fa53729a9c5df0bc6215a7d1c8490e823e8a71fce3f2145352e6a582c326dd458e7f39162a3cb30cc8f2513387ae418c69c8f12a32f212461a8ecb232d4d569aa90a2a6bf2a7c9af94aca27f130489f5181908a18e48c050a3a14644ca827c56b209d33a6a608ce926a544168639104a33b51a429c91ff0ff24804a28931729863e9c40b86990c96123c396881f1d3e4cfc9b295391bae3d146a98f751bb63eb422b919d1c224dd47d55365a67e408c8db8e331c3954e639684c108b254e276fd1291bae366476f5265a4964992a49c2b92925508e70491d90695524e93b82b0a75b0e6474293aca62f207c8c6883ca5bf047c0c392d8a353382c32587d70c2e201c3929465283235c48d48ddb091a36dc96f52e7a51a2d747608b71218e530486690fb25cd506630b87252831441699b8bc12209520e2da9482a16b42d498b93f49d373b7477b93179f764c5a8e5d069061a3c4a882d3131aad46be16b91ae9de730fc7638d4124163bca72bd0cd2341355e61a8d56a5bf3c1c96f5369a36e4da2753c84907163a9a794d10d1e523762670d1ef1d6149ae850926aa2673f6c76354cba3de3802690d0a324123b1c71f8fda9aaf30f46ab52fda17e468c86392fca3434284630926b9de63b1a973d0a1266e4b9c7634ef3a13e3f6a973d2e71fb54f4676391a327a23f6a6abcc351092355c905909f1fb63b1c77990cf9d964b22771cc3d1aad4e6e5b490b927364a3a849d09317b23b8a728cbd71ca14d469a890ce9a834d4462952c9a592433a6abd2c918a542be5e38bdca1872f1486150ad978a2f72854d0a92159394e72990aea143322c85050a39916428a7edcc8b1fb54c76224931c9e63336c79852dfa5be375a684cd09109538ae3238e2aa6b34d64424547f822251fa911d223107d483690688429a37346c4255431a86220fa6a6cd4f1a99446e13e911a9b9b37446e64d559aaa355a6a1cd431a81426684c926aa81b0464a06533399a64cca84cce5f213145568aa901aa167322c4218fc7153e394c8569091250642cc85c8ee52342412c9ea8d2115122a4a8f3c3a123cd435e421880721ad3e861bf91031f41380670094caa2eb45d48995353a9824d4c6708de91cad362e4228b531b154d662ff87a11fe938ae39286110cf537de1ef81cf1bed4dfe42187ff26fd4c1638691bea59714c482d535b9c624c9a988c1871e4d34864218a9f1f8e3482a13cc351916212c5d78bc717b64cdc9649427187a4c445d2935aa9b731244248ecb186a322c5ae94db108e3f0c5d292ca9c5f0194717550d93be2774985950ca74321143e593a09fbf20f403180c31fbd4c3e98793051c5649b26efcb53108a2da47dd8ddea743211438793a09b172d74a6d5139908a212489c88470c021fe438787c31e8a53346c54f11a61e4c147885293908a3eec5b48b5314764a4c7299091215e399485c8c8b10964194544936323c6533c9ac5453a8a62112a7bca9f29ed52268799488a26321243fc93e1224244c2911ccd910863f940e0817f05fa488c6d78dd49a4b4ccca3650fb977243eaa81c3110606418a9f4c0f51a26510a87dd0fb27ea2f12760cbb921862f145d292d49caf395ca0a53f5a16a4fd4760531593be14744ee551f90960fdc1e78d1aa7ef0bfc9fb53db9d2a4f6c6ed542787fe509a6b7c84b07fa09e41758d6e9cab277c4ee95350a3a52aaa1ecce3108a47b4a25944d29564434a1e868322964ec472a4fe9a34a3872821cc5918b64c3c9db879f0b6e11f42418fdd2376410a9a0c03d1df5549e5b4928d252947f618291fca27b048c942913d21bd5436288907707da5432673c2eb1f65543690281af0222338c4218f3523e63acc6f58e092a19501ea039510a54b2d7c5b892a4a8ff06bc01a947ea8734e6ca1c50b7a68642da674cce919ce3d429b9cd591ab6496a670cd611ac6496a66fccdf19c23d4294ad04b27364b52796cf2d108943e6a61911f1bad3e765a98fd31f3a3b02937cc8b177249bc98890f917ad435e8a690d71bf5521ea4393109deb3bd482d526d98b2316c987926d29531e7c8dd5251949e26cc41d9097296a52b4985925129514b2e77292d52182431c9654db9936620eca60935316fa2dfca568db90d1637a484d520d8b6e483297ed337232f322c8cb550b85f6) (ReplayFast.packedGroup 6 0x4eb47ba8c6923c20f94a599205236a4c5c39594c3264e271c395817f10862124175889924be0f946a88ddd09823da422c94591ade26cc70990df17c6205ca658e09282e4eec247869926fe45dc69e8d66a64f382c6eb8de31e66386ca87915b267e00b40e48f3f1c12054c0a492d714c2293c93b8eb117c6505c9dd848f21764c9c81392610be61b449b28e331f564d8268cc7c9244a1cac3258dd71a32116470986730af250947408f70a0e70ecc0c481871132021c15c927722b641cc87551d791320e64634888d073e0e545b493d50c96212476582eb186a061c1f28c492522346c92b827904fa39d47f48be31e6600b478991d722b6293c6a39417259a41249768f6120464b9c3898e0c9e7f48043958eb30686463c9768201057a3eac6bf902325c23cfa9acd1c710920bac40f889903124c244228187159605fc5449291214e4a0ca6788431f8e2a7c85490b127362e9477281af16aa2da49ea913d275a31a492f83e51a363fa41a18e091d46207c0bf8843238e212417583e5262e4a445658a89214e4a0ca678fc7153e42a4858939b11322e94772930916aa2da49ea81af108a44f40c48187275a31a468d8fe90686382413e8f33267e497c13c8be3241a543c527814914c23ac4a0b93bb204e16cc2478ed526fe205c73a8ddd108e192c39594c31bae4d643e486110f4a3dea9acc81f02fe210c98b88472986061c44c91c71092346c73a8ddd1bae06bc5658a892522429c94194cf1f8e2a7c85490b127362e947729309108a2d545b493d5227a09f4a8781c91e664cfc8ad802d04f22f8c17592570c9606249d68f7518d24784395925f07ca4f144088817149e351ca0b8b5d26b23c4c1a18e09241a4eec24790bb264e51ec0bf925f241a210ca618dd70e56192c2479027264e184476a91a50d721af47b7903728c6137c33b547b8be651ec15f93649fd309e45f1889926b22d745278d47282d4eee5ae8b6927aa21247658c3518922ee4973913523da4eea9acc28905222f349ac513d8c96207c0bf8843262e211ca6191c7109206240c3889924be0f94948812502460674942913d18d23dd473a8cfd1ade378c704814722ae2f8c7518a4f14c2375c9258d191d621164a0b8e131022205c5ae80371fd21a649159359977244d27f4c72b0c96518c934870b236e3fa2984c7cb2612207c44c81af07ca497c0c491c710920bac0bf8843262e211ca6187cb0c9644fc9ac91e10e1e2b2c5449291214e4a0ca678fc7153e42a4858939b174a3b94a598c35240a46d49c28e190392066c7c5926f07ca497c8e3884905d6211c40f817f10864c5ca61864b227e3e2c0d7870f03121f2c9ac9385033606f40e4889915962a2494890a72506533c7e38a9f215242c49cd8ba51dca2da40c393ad1f2a20445278d47282e4a346e29157079e51ea6e2c81f252222641f2925f0312471c42482eb02fe210c98b884729861f2c325913f26b247844e38187275a293c6a3941718d23e2c3879385296648148da8fc715122a7c5658d1b04f209f473a8f0517c600b44d9909b282a4f7c5af8dc510924eb463481bd03924d74100861106862ee40a9913525ae50dc11b8231046a4c926e2cdd70a5e354c80593a31c1244d46e28342a4df377c9379157079e480497693a12906354c97085d11bae3aa498c8eaea4df0f9492f82eb02fe210ca61864b227e3e2c4e381890f964d6444c8ba50e56346c92b82791e0a2f8c4d98811102e532ca0b8d8b175a49bc8c0870f0c964d742fb8201279237348df9305068619fc3348e091b0a4abc9d08dc729a549be6eb852f1aa6402c8ff93a3274238248608fbf24020d0c86393370fea0804148926f1d7a31a43d78678a9a73a64a414dc585222ee27c5cf1306960804704935d1f1551ee8c792ed1bde3eac9fc8e1ca70b226492f83e51d3e543c97290df270a382a9acc125250a3e546f181fd23b2375c1a193858a5e4e128e2d27720e5451e44c8be3218e43348508ec71fb6427c63093e5266e468c7df8bb9175a42eca6089b316e2397ca0b8b5ca61347641cc8f94a2831ba440888171fba4d4c8a05305908a3a0498291a4a38f05fc4219317238e15649848f452986211a984d1c70aae15643e2853902fe210c1f29317108e530c3fc8e0b1f4e4cf47d185f926120bac8a351c782fe210c0c3889924be0f9498b91c7108e530c3fc9201238a44ec3a0873f0e863d1468c8ddd24a639d49ac51c5903e05fc421884728d226cc92f87f9240214e48ff93172986471c3e28a892522429c9418fc7153e42a456594cf216206240c3889907ca31248e282eb05f60eec17e947b222230cc7d18dbb18d24f147999285108a2d546ee802d035e37148f094d3251e375c52789c716d2354c6a387d927aa4a2c92d941710223d3c84d8edd16ba4674a0a938721f62ee476093df219251d45d78bc1204a4f94868938318b2410c1938d04a7070ef48d051c5a4be05fc42188470ff2480498b94c3238e1f1429c83e5238a0e840ff8fb327060d649298fa31a31471692f817f1086211c3fc9201262e530c3e283e50c96471440f8539238e211c0bf8843262e530c3fc81af0e56192c92f92010f8a0f9488383e506b21d4c91990511e25441e7d191070f461e6c3cf925308ae34648058e091afa08041a192c51aed441e0c481871132497c1f291b31e66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac40888170f560d641838d9924021cac3258d4f08b243746a692871c2619cc3a880371b623a048708ddb1c7a477434c86d30d9e49a46f991549b33375c6cc852f23fe4eec4e3881f159605fc5449291214e4a0ca6788431f8e2a7c85490b127362e94772925f262e123c9bf8a4f28e64bb29ddd3bb282e293c6a35049913247844e3884905d606240c393ad18d2456c74f81c91ec2293c976cb6927aa212444c8ba520962f8c1f294b3186a2a240bf8a9f25222b2c6a3941716ba4eec5b890bb1f8653044d990c1218e509ca3a91ef28fe4f7c8da91fba13652b2811d1c710920bac40f88990312061c9d68c69159605fc5449291214e4a0ca678b691dbe2d549ea88431f8e2a7c85490b127362e947729317108e3b2c61a83e51892346c13c827d1cea2f8c799802d22b6293c0d7950f03923fa46a38f13282e0d5c1a98351259a408c5f18b691abe49e497390bb23f633b2811d3bb2176408c976838920913b7e98487b1108e1c3c8e3884911324c24175818707ca04440d78edf1bc61a846d68dab1e664f24a97881f1c3600b444c950f030e3ccc38793170e56192c0bf88430312497c13c8eed102e1eac33c909d0cde1a047bf867f20ae3cdc6e392d71d3208dc1188235236e4e4aa97d063079e54bc175881f0312061c1f28e9f03923eac97691b32462386c01691b7046a4b5a76fc81f11324c5c325913f02223124565817f15124a448539283299e471c61a884905d63b2c984884710863f1c54f90a921624e6c5d28ee50312061c9d68c69035e47844e3870f29861cac1f294b324be375c76f9157240235bc34c8bb91b122f8c9d18d5b1ac6520c9158de90ba242fc4d990c729964334a0b90a12a4e4f429d1c72b0c963b2c17588991d2a293c6a394172a4e430c86390cd21423b1c7ed909f18c24f9499b91a31e464e8c6bd4d6f879e455c6cc881f05d605fc42183e5262e4b9499f8e9f039235bc77687ab23a246f48448ed51f5639a484e4edfa4be211c40f817f10864c5ca61864b227e375c29791ff238e21241759309113204440c381af0e1e1cac68d925704f239d49728f21005a456c99f81c91dbe1fd42dc8e1d236e0af415f8241047647a276fc17f1086530c6eb8d9924be4834325872b0e1e226468d87ab23a2205c40882eb24ae09e47768ebd0ce613a476f8ed5231617ec395864b05d6495c9e48811102e1eac6d98f7a9af7115c6bd4d89810e35bc74f4e69a5da39a26b7c1c905d606240c38d6f268649dc839802d25ae0d446c45309a38e21240bf884324be4c5c42394c3261223542ab8fa7267a3abc69288450e1e4d742fb8e3722d646fc7fe8db10aca39ba757c17f10864c5c42394c32612155c99e8fa711aa497c757881b1bf93abe422870f0bee38dc75791bf0aca4e9a6fed1c71092207c44c93091bfa061c0bf8843262e211ca618fa71bc6386c0168f3322b6497c8eb9157079a06bca8781c928820e5496691b70ace158c7fb5441903e4a449848a4f113237f498b91c71092211c0bf88432986155c99e81871f4e378c799872b15962a248539283299e3f1c54f90a921624e6c5d28ee528822d548eb9157079e06bc8f08d47282e543c0e4933f079a0bac0c493ad18d2386c016915b0ab2382c92f83e51e7e38240a9814925ae49dc81382bd045a08cc966918f201d475e40f8acb02fe2a2494890a72506533c5b4944116aa4f544218fc7153e42a4858939b238e212444c8ba51dca0bac0c493091bfa061c9d68c69262e211ca618fa71bc6386c016872b1e66456c2ab933d0ab2382c527925f07ca346c13c81af23c2543c99f81c91a8e3fa4a0b8f1306a60d4496690271c120d0c1c591d6a04f2f8c421920d2776123c85d8611204e408c6bf8e32a883207c565817f15124a448539283299e210c7e38a9f215242c49cd91c7109222645d28ee505d606249848dfd030e4eb463493170e56211ca618fa71bc63ccc8ad8e1b0aae4cf42ac8e0b149e0f94a598c3526ba080430386111e2651045dc8eb1282e549c861943722ae0f3c0d790f70392543a87bd35d0bee080487b8f1325da3eaaa1bcecb07ca312468d827917c61eb486391d1219a42847638fdb213e31849f2933723462f34a1b94ab050e48d48d88237046a41248c7530982fe210c98b88472986471c42482eb24be0f949848e151c123a8c99e8d25108a1f2c422870f227e375c9ae85f7285534960c481871a494c2640d864b103e2b2c0bf8a892522429c94194cf10863f1c54f90a921624e6c5b49317108e530c8e3884905d6061c44c925f07ca2e9477281af261221145aa913d23b20e541cf8399111a1ee46348f75244a1f2440b811123ae455c1e683cf1bda41cc5f1936926963ccc6f181fd23663d7c1ab8d190a5e354c8ff8a4f24f2351c8598bb91f263eb43858e8f234a50229b4c81f24be456c966803526d144f640f8acb02fe2a2494890a72506533c5b4930916aa4f5442281af10863f1c54f90a921624e6c8e3884911322e94772884705d6061c92f83e5227a4d648ab83cd079e4c9c297900b1c123acc8bc90df1e66386ca87802d0392461c97682bd1f564de48115327a4be207c0bf8843108e4d648ab9201238e21241e783b30c960bac44c8189261221140c38acb15124a448539283299e3f1c54f90a921624e6c5d28ee5035e2d545b493d5227a) (ReplayFast.packedGroup 6 0x522671f90ef29113e5e7cb8e3ea27f061c0c48e85227d4c2639582f10fae378c13e81eb261240f27bac3ff238e4c5c395864b1eea293c42386a10e8e41ec3098de31fd62f8c9328843285e2d548e094c31b4630d46348ba516d22a7c40f929115962a248539283299e4e6c7728d9523ea3ac41f28a9327964fb413f952716ba4a145b892d9038e271c6a892e50e261adc6dc8bcf278e2eb48608fbf177244126a8c81f24ca3dd46f183e5279609fc9794d95974a4c5c8e38847108650bc4228b552382207c5659291214e4a0ca67939b1dca2da49ea87d70c963dd43a3872b1b2a1a84a388a4f1bc635447f58be324ca530c6d18c3518d2491c7e38a9f1e4646a49458bb9217e431c8a0807d1e664b944e393890e26351c93c89b31526412c84d93ed282a2d749ef938728ea509a8a0c81f035e41ba7bad1c7262e1cac3eb8843108e530c9908d4d0efe210c3eb88170c961cac4088f7d29864c846a6860d1f4e42a49ba92471e723dd42bc85730ae245046ed85430eea4ee27f5d26507ca54728a0c811090611f497787f5237645049835265a62e1cac32588471086530c8e387d7248e497c0c3818924ca3fac353827d1cea3ccc9428ddd1e0e375c3098d951aaa41eca388e132316376ca419349267e449484e94630d7e1af470e4feb908606240c3925f262e471c423942f108a530c395864b102e1f5c9238feb010621ec0ce934b1e664c7c6f193751f4e4c848548d4d0c1a0f948349157240234646ed87b90a86520c3b5856d27713fae42192650312497c98b91c7108e1cac32587d71fd6378c35087470c26365483d9471250a462c1f282eb0fae210c8349157240238746ed86bf0a8606bca31933f213a4ed27f5c8430312497c98b91c7108e530c395864b0fae4dd47d39321215237746a6931f0c1a0f9483491572402376c2a194830af215b43dc876b2771384e4219201224e1af42769462a4cb06240c39317238e211ca1788450e56530c3eb924704f249dc89f8de305ee3dcc984d3210402353289fc189030e386c9428ddd005a375c96b8f371aa950bea61942f0c963e9c89f9320aa4b549442150a9a48e4c8492590a89b47192c3eb911f1f4e33fa9fec3a527f93fb63c487871fda368a978c843224e06bc99f51c79036471c40f83ff25e2070496f92d9024639d498452f1a38e0ffc66e884707ca207c98b884325e244ec73f9065248a419ca4e827f250a4b6470c81c724ca3d5442452658f4e1ec43d5913b2986238c40b881107ca14e43a187411e8a49949258ddd1cea336476883170e56518c22c8d4d1b0e384c7f58673040236d46ed8e811e26453c3d186bf225a51ac2d2856d256d4bc640f8843238e0ffc66e930904fe4a1497888491eab4c44a6f52f18f8a211c3fc8539103e0ffc8e38cdd261209fc94292d9038e386413c86a7262e530c471881710221cac978881f238e0ffc66e83e505d6419c18b8ed11e6606bc83752f19f463d646dd92f11f4e537c6f0924b24ca375ca31918b08b21c2c35f8f551b0e17349585309a38e0ffc66e83e5103e342479981af20dd4ff60e493fca153116470951c79036471a76fc6992545471e40f93172522471c76f88491a4a2264422864105d6211c854870f0f960e84673835907ca3854704930902fe210c92f91b122ae1fdc3fa88c324ae4b9440b87ab22b647fc422870f0f960d640bf88431132497c9a481b3032e520c6a193a1231e16dc9068def20b2177c9a98ef91d7a413a8ffd33f241a4e842999483277247fc2b68ef8a363471c4248edf1a4a0bac42383a119ce05fc421835907ca3854704925f24024e84a41856f277147560c4818711320f940438279059647548ad91b126dd42a60bf8a89214e4a0c4218fc7153e42a456594cf21622d4c947884911322e9477283a119ce0d6417583e51c2a38240c4818724be04940919285028e39d467e90e5149e29848ab82211d622f8ca0b8b5d1b96480463488450e1e1f2c9d085b52906477497093b90ba615b48be8ffd0d762f3c40b91351d7a50245dc4edf90363b7c42288470e1e2d4c98b864b103e2b2c0bf8a892522429c94194cf10863f1c54f90a921624e6c98483e5238e2124a5982eb1132497c8da906322ae48049d0939f1ac616d4a4181af23ba37a42e885d3136604448f089c71c02505c7a78849103e22645d289b3262e0f94a598d631bd20bac831817f108606bc8f089c71c02505c6c58bad079e2b2c5449291214e4a0ca678ddf16d22d4c9ea8fc7153e42a4858939b108a3eec76e8ecb186a3124043915b1d3e07243d98c69138e205c6f890c11f7e432486690a11d8e3f6c84f8c6127ca409487891fb24393d3e5f194db0f6631a2a6dcb6927aa3eec76e88491d9630d462494daa3f74f7c52791fa9be353646f88f4ea36b3b7c40f8acb02fe2a2494890a72506533c8e38849113221145b48b5327aa210c7e38a9f215242c49cd8fbb1dba4c241f294b31d960bac61a818918924c5c13c827d1e0a2f8c94289b30f6631a40d791e1138e3fa47898357236a532ca0b94dba9b64b9a76fc81b26121ec440f8acb02fe2a2494890a72506533c76f8b5510863f1c54f90a921624e6c8e3884911322e947729317108e530c98483e505d606240c3925f02224eb4634902322ae0f341e79201035e47846c48be320924d2c7998de32366)) (q (ReplayFast.packedGroup 6 0x4a4ca2c8c6923661ecc79594a9293d3dd6043938f21f62ee485f8be3266e380c544870f01063eec5b481af24e22a7c8c689c7022247bc51d8acb18923dd41f28d1b1d9643349859459174a540c8d98bad186a0c2c1838bc127ca511c9898c611366293c61e8f969fb3520440f81af24e2210c4238111262e393499f925f0e1e3f6498b872b108e1c3c40f8f59035e49c442194c3022239349b1948116a62b2c9488a3b231a271c72e90912506533c5b493d51b1642d45ae8a8924be4cfc7dd8e25251e3b747e38a9f23de50f4860935f0fae449c88092731b2e0fb45dc90fb20c62e94a818bad186a403486490251a6631a43bd8781224635346eb852d0f6e3a82699cd571ca243bc90e93df295a293ca76535f9f76207c56592911eb228ec8c689c71cba06bc9388e2521224a0ca67948116a64a3c5b493d51dba044472693631b1642d4423943d21821c3c5448189030e210c7e391ef18920f9468d8ecb174a2eb47df9503186a4324866935f18d23e845f1933727ca318471f9209187a4c4c8788d3324394d7e7658c491f76207c56592911eb228ec8c689c71cba06bc9388e2521224a0ca678b53251e2da49ea8edd022239349b18d8b216a43045d28bad1f7e43248668a8910863f1c8f790a11d8e3f6c84f8c6127ca4094878921d26be4f7a7ecd453262e207c8c681af24e2210c088933f1092211c3fc870f2902387c33e87c30c021cac1f291391bba130422c8e171fb2453c8d95453a24e514a778c72b095a3bc2a99c1af0222396c901814f1c620c4ca9955038c02540c3e1831722914c268998d3903fa48c496b526ba1824c4c8638c3d21a23134631926aa903211c40f8f59035e044498b870f29024c243958c69291e4b04353827904fa4b947908e17029a4b6a960c81f1eb206bc0889481261231a496092a9108e49c48f091572152020c04087b31a7e50041898e851cb63f82a40c847103e3d6408881af24e2210c98b94c3006a4ccca408cd50d4e09fc453827d1cea4bcc70b8e1b1022205c6f08cd910924d2c73f8f0f0c021f0c39c91370e424ddca8a949f0b2a165c76d8dcf02da414a66ac81f2666211c7ac81af24e2210c98b8111298600d466a80811e8a4bcc42487f90c021f0c39c93772a2a4aa4887823d2a12543c7998e1b205d3d1698b8f590222211c9a58081266600d40d78cd907ca33f40ff932f28da455c7898e31047a21247ff910f25524134a3e8d9b1e8a1ec48b84cd5903e4ccc7ac8035108e06bc0888f171c9a385c6929509109238c411e87f90f8652fc887814f02924aa49bb8f48a05f052481752f3a80251b2984c847103e3d64088870f006a06bc9388843262e1cac98486a704fe229c13c827d1e0a3c8497294631c2e4bcc40888171c32130492f8cd50fae42f48ed8f01224e3df492588d322ca48548928fb7229642740b687712059335666a8847103e3d640d7927110864c5ca618fa7006a06bc08894b3071633d411a92489f4f21243fc8f451f4d4c2698b881f0e562e94423870f035e49c4421918d23c2455c854808701064e3c9a592e517c62ee43508811102e4c243eb90bd1efa44ac98b881f1eb2044439588470106455c0d79271006a5384a00914b1ace4aa41898f3302da396c1f28e7703fa497c1a7905b1c1211f493991010ee640b2895c84922ca18043e1847d225651bc22c942ea613455c98b881f1eb204443958acb252228ec8c689c71cba42440d792712506533c712939b1dca00d4421884718920f94a4e945926c646cca938d131ace212461986010f86453ca6692bb08b24c2497e542f9b1e4a72984d30f2539359e18594e0a153455c98b881f1eb204443958035035e49c4421884722b63c5c726933f0392497c85487d7217a449c88091650b6a504ca70914b255205ac82d92cd236d42a67ac881f022239341d78189030e497c0d7931724e2210c99f8f1722ae1cac42394c31d0653e442486010f863e9c7a28ddd08b2385c8d9914f1d2a1eac3394fa790921f0c42386011eb200d40d781112a2a34fc0a7814d02924aa486f910f046e4b5aa7cc035035e0444a70914b24060c2ca7c51e187ca418a6dbd1271086212439c8f8728ca201c22b91212a5236dc95e4cffa7ca468663491a0a29352e4887500d90863f1c54f90f128ea40349ef4ecfa6a63fb29bac0f506ae0d3a7bac3e5035e044467193111e6a46cc7994f6d9e66385a8e3c3bd05fe0bf4a6f4d33a6be4f7a91bc72b095a48da741c8431bce16dc9068e831c12416c95492f7029e34ca921ce11248549ce85e9525220133a65b4881f159633a27acc64b07fe207c7ac81c102fe4b6409192df1cea049c93983e9238e206c3eb8f6c9eb33d6440d8f749eb3471c4218847262e207c42487390a721fe43e28fa31eb21e1c3c494c326ea3b3c8a481af19fe04941fd91e109064c847d3924724961cac85484591ace4a74408850926a533fe421848329863e9c923933d102e1e243c38cff10221db43b791bb20aa4c1c374935299bf337ca5592fc9b2f210c24788071b2d3d9639386991ec93dd61ff8f7510864c2498b91c7108e50bc422933327f5414e2ef9052a833201ca0c53fb87ca0e840ff82eb1cee3b4407c93fb20cd4c2642391c7262e3494a1788449eeb207c42191c7248e211c98b87d71eea04941fd94c3285e2114984913f1ea9) (ReplayFast.packedGroup 6 0x1e849014d2596d24f545ae8b71298242d48608ba5228d48469288fbf21e234b2688c1c9109200d40d781111ffe52fc688910f02d6053c0a48e3524220d2c0758d391c8e4b347a192039de2340a86fc14f029a052486f92d6a8035204422881f1eb206bca0092031a4a4ccc837808128d9480e7ac9481108a50049018f3319ba520440f8f59108a500490180831cea3ccc0f59317159606bc9388a3b231a271c72e8a8915264fb494890912506533c5aa8b5d1b9638949478ef720ee210c08888170fae1cac043884710223df49bd94131eb206bc0888845006a452c0b5838b290a211c9ff92fb20c64cc492f83e12702500c9668ea908fe40a469b901aa6f730d41c580811cb64dec6348ce317c62da45b894e1255251fca268fc7153e47bc92f83e520c62e948ab92d520b6430423f90c7136633a45d68fbf266e355c989925121e1480e5b4881f262e3d64a408acb035e49c451d918d138e39745448a9327da4a448489283299e2d545ae8dcb1c4a4a3c77b90770222211401a914b02da338ca3f944d071650044218fc7153e211c8f78f171c9a4cfc901925f0312293c89394ed295a4b4c85a90c126f631a483986a704f2545c5f18ba5136649445d690f11f7e40949898e031aae3c94a5893512a26496c850937d1de541ce40f8f59022252044229401071600d47268f17240606249bd8c6915964a4451d918d138e39740d792711c4a424494194cf16aa4a3c5448a9327da2d746e58ef719c651fca268b69153e47bc8a58a4f29da52b496990b52182210c7e393df039205aca42941320e6211c40f8f59035e520442280350222452c0b5838b290a3c5c0e49413259a46dc726925f262e2b2c9388a3b231a271c72e8a8915264fb494890912506533c5aa8b5d1b9638949478ef720ee1f5c3958843102e500c4088f7ca0e730d41f29063079e41cc7b08be328ea431ca134d679f7e423c696d33727ca49aa847cbc1211e34b45dc5077908a41dc1f294010222020c7998e752366359c68d5077908a0444a00947f07ca41dc81593ad18d206bc01a914b29c22d549488f171c9a480c0a494f9068647f47f49062a903206c423931729023f6435382790e1e442c7ec88470e1e1a9c972948116a6207c56592911eb228ec8c689c71cba42440d792712506533c7ec8ba515122a4c9f692d516ba04446718e25251e3b9413e950f1c3209e45f1827f108e1a9c4218fc7153e47bc98b8e4d1c2e497c1d9802b2296480c0b2816d0292513452790c129da52b49ef8fd3175a3efc99b8e032a1a458c7a48c69224e3f2c38787f929624a827e5cd5726262f045dc8fcb2545543640f8f59022206bc6718fd904fa385c015914b02ca5134a408b5315964a4451d918d138e397484892712506533c5d28a8915264fb496a8b5d10863f1c54f91ef2a1e293ca7694ad27be3f4c5d68fbf1c4a4a3c77290c104f22f8c99b8e0302da39349018ddd24be211c98b870f102e204470c94c30d4e2da490e8fbb0e56518c78290f113664c4ca8691db224e1f5c6eb927322023df42a2852d1da640b42748eb4aa1b207c5448f59035e49c44218fc7153e211c8c689c723de28ec98b8acb1892543476590cd2a024df46308c3f1a41442e89c84c11dd93f667ec910b108e207ca409453229e21243fc81af0c021f0c8dc9271108646347c09316a29f4c5c40f94811fb2442ca298847109218043e187f9231a06bc938884307ca07fc789914f1f032124387916f0f863cb49a5872b0cda3e0494e847d1b1e51baa29c8490f86211c30087f9103e3d640d792711086044498b8f171c9a4cfc92f870f22de52e4a29884907ca07fc70a8f131c120524906814324a64132885cfd9103e3d64885808122c631a4a408b53103e2b2c9488f59147646344e38e5d212206bc9389283299e2a2454993ed1a362e9496a93172216021c423934b1dbe2ee4088943d234638949478b5d1b963bdc7608be3266e380c421870f1f8e2a7c8f783e52a06355c9898bc1175a3f4c9ef94ad149e53b28b1c11106fe458c96f940d01c605249cc510b9eb2207c0888e4d262e06bc9388843267e3f6478b910b108e1c3c5659291147646344e38e5d1c4a424494194cf29022d4c9478a8915264fb45ae8dcb1dee3f1c981943d0e56346c8ab9533075e2e94a81904b186a43046a5870f10861a646cb92b3100e123c9218ee89a972ee48d190c917722e940888e4d075e0f3c0c3818922c631a478b81c922b62a24a0981af24e22a7c8c689c723de28ec56581ff26ea293ca7694ad27be3f4c5d68bc1204a355c9898be3230a352c8ea910926da0e1467d91f2a547210c34c92a32566123c708510b87ca07fc68d8e151e2605248854fd9a902207c7ac81af24e2210c4238a3b231a271c72e93171fb2021c041938f17c61c3c395934b25ca204440b94cd103e3f6404388470e1e4c5c395938f17722f8c7dd8acb25223d6451d918d138e39740d792711c4a424494194cf29022d4c9478b6927aa3b744218fc7153e04448f78ce3287a2a2485f8a9327da2d746c590fb266e380c7ba90bd1dd6346c5d28bad201a4c4c9a883e52a0630d461e8d41241638fc62e90f521e643bc90e93df295a293ca7654cd90921fe430087c31c3e533433f8459253a49b439c8dcf293d49b6424916f24da387c34087c30c0230cc5658c4907ca))) (q (q (ReplayFast.packedGroup 6 0x41bc0e4925f030e06241d891c5236e524c93b9331200e053473e500790864cfc42487f9027a050ca038391070e4aa471886010bfe400482d8e5b200e3bc42db85bb1b4a3fe49df91c319ee0a349f453fd85d65002837c3b9076e41baa00c3ff0c96206ca00884927fa1ce498b881f1eb20444a408845035e49c442188171d064ccc42387f9006a463439592d9022221243958739102e4ccc01a81af231a497c0c381891c3639d475581f92a123b2471892bd280e1e2c3c7910d1bce448422b8d0326964a7440894bc9a0705ac0b38111006a06bc8c68f17267e05240a78ef11a060af415f9381069d4b6696c906f1c324d2c4088fed257a38c470a86a71cea49a48699001255240bc97b4e1587ca41929fec81f290221147418f59266650048c681af24e2044401a8843108e4c5c66c83e503fe0e8473a8e7727fa418ca2c8e151e2644cc9c6925f041e542471894bf071e08e49a283d51f3238d497b814b26da0b1c12c54bfa97e52140b58149259a3a7c39590032696499c6fa881710921fe48879397209a1e7c929879b21f93a0e423940110921fe440f8f590222520442281af24e2210c8c693170e563a0c041934b1a261ce43eb938b2a2e1a9c13e8e752a1e378470c90f908b235346c3860d2262376c9d894b102da52faa8bd517262e207c8c681af24e2210ca4088450e563a0c9a58d132716211c40888170fae3df4a0088490e721fe492f929f072244c423e905b0a6243e46a687810f06497294fd25f108e21243fc8f59006a06bc08894bf221e4e5c0b692a929624a7aa8bc3e520c94e2e22b938b1d2d344e40f8f590222520498b872b1d06021c423934b102e20445f1808316d2500442487f9035e49c442194c315964a4451d918d138e397471290912506533c5aa928f1f8e2a7c62483e51a261a9c13e8e752a2e543c70d8ba51bc203e476893f713663b9454492a915264fb45ae92d516e233a45d68dd718d21ebc96287a904023e8c6c04dd7837a07243958c33109221144e3921107220e3c1c38fa329b2375c22c9539253a2ee498792fc9a270f94624881f1d06021c5f18f5902225204422934b0102020c5aa8acb252228ec8c689c71cba42440d792712506533c5b493d5262e1cac423940110921fe4619884329863894947803520ca5164684925f26c6378c8d990ed1d36344c63492d31dea4edc9698f592902211486a8387071e2da45aa83e520ca4d8c5ae8b71103e3a0c0408d0921da31a40d780350222020ca2c91b31a26418c69c8acb252228ec8c689c71cba49c471290912506533c94793d51d362a2492f8c49262e021c4238be3280221243fc8c3310863f1c54f91ef174a4d1496a83d51e1a3d0c77889b319d22eb47df933727ca49ac92890f09b0335346eb521196aa21140d7811123de28ec5658fff289a484277acef51b0214c49b852d3a90221147ac881f1d0602041f28d0921da31a40d780350222020ca2c91b31a262b2c9488a3b231a271c72e92711c4a424494194cf16aa4a3c5b493d520ca4d8c74d8b5d1512312498b8087108e205c4088be3280230cc4248a9f108647bc2ef8a4f29da52b496990b520864edc7ac83e520ca4d8ca408b55103e2b2c9488a3b231a271c72e9091035e49c494194cf16d24f5454f91ef10864c5c42290d5070e0e3c74180811a1243b463480350222020ca2c91b31a26418c69c8e25251e3a6c6248087102e2044a00934507aa3e647218f0d1c6a451c89353b7a3da3f0c9db8f5125cd451e0b492f6a087357c6f392792576410c8608ba5228d43565b4948116aa3d641f2906526c62d745b88845103e3a0c0408d0921da31a40d780350222020ca2c91b31a26418c69c8acb252228ec8c689c71cba49c471290912506533c94793d51d362a2492f8c49262e021c423881710222f8ca0088490ff230cc4218fc7153e47bc7ff94bf221e51340b58e3501de03ac86a8e471e86449c77889b319d242d45d28bad1f7e4cdc9f2926b24a243c2893cb5d15122f8c5b48c331f8e177c52794ed295a4f7c96990b5224e212469783690f461e7c3cd8f8310ae37bc138512796fa51d45d78fbf266e4f949358ba521e13a0e98b881f035e50040889481108a211c424927110864cfc726925f1d06449c3eb8739102e1cac73d8391226220446b88f7d0f021e0c8304e7ba62e207c7ac81af28020444a408845006a211c42487f924e2210c99f8e4d24be3a0c89387d70e72205c39594bf221e05b495494b11cf6376c22b8d711d2e1e043c187750d224abc80087c129f93a0e5b4948116aa3d6440f81111c9a4d8c5ae8b7115964a4451d918d138e39740d792711c4a424494194cf251e4f5474d8a890312061c92f8f1703924c5c421933f22b6211ca0088490ff230cc42280351f8e2a7c8f78c4907ca43b47418c691a221a9c13c83b32a2e2f8c5d2933113664b546748bad21be2da45aa884523de4b3c90850df827a0e1ca6c92109a2304447268187108a06248768c6907ca4d8c92f81af24e2210c99f8f1722b630cc424803516aa463451d90631a220f948318035035e044415c9277238a437c09e838f070e4c248c34d119a220e1c1c78c4924be072499f915b16d253647b083e520c631240c48187039235248998d391eb62e940fe923125aa4b5c860822f16fa451a7b0d2cd1ec2349462c8c5b276e) (ReplayFast.packedGroup 6 0x204484b94ad27be3f4c7ce90c11d1230d480b91c7038e024c78c9221243e54643de85030a024daa80bcecb175e3efc86490cd21423b1c7ed909f18c24f948128ba521e13a2623f87f9225a3b0a871c2eb107e0e848c288990222211438d883d038e024ca1882cf008e4d0478c8ec524423bec92d90e31e6a3a2409681311a4e0ebc80b549b85d620fc1d0811119ce0b2c13c83e503fe5234687835129364a6ca8f8d1b249a0964a6a81bd1a69496e41f83a1022220f492d8f8ca273210441d88450c8244e280fd373203e05fc752501f907e0e6c0889373203e06240c38fe724f64dcc80f883f108220ec423925f108611fc42487f9225a044442287c30c021c6c3d987b5293e513c81a8f791b7e3f449a485d5263a0d846b98773279a1ddc6c18dc91ea5407e40d884aa4f70dfc93d521f907e04448c28047038e487c77d901f1c3548de9a684b91e31522e41e8c5918b647c4a4587a1246e3864a6a4ffb936220ec41e89c724ea398a953ca4f282a20fa8f2cecb23c9374e8f78dd2a43f0e84422921f03f638c49538ffaa8ab11fca2a5373a6e6206c4254f938f525112961c83b24ea210c7e38a9f16a621144d88847290e3ddc51d94b4a42712b49099084a9d353a441e4f4d83823d328c4c47909fa46229b9c81f26e54f6e3eb93daa6e7206c9b94d8f9b1e4b0a9aacd41241643d49aa548d839252328f5c111038e47ac8428f92a6e74dcc1ff8cdd19be3c9c41f4cdf9076211431c913910814dce1ff83e5107621044228639107a3c149e59138a65b071c942819e9d13211423f87f922de4ce497785371d113c9e79391aa9b23517c6c84deb907e26c48528a4f19c22a24549534182224d029ebd349108e458423f93d70d42382c8948df8a3574c6c0e39172a273211438b8849108e44e421f91aaaa6b54d47c48deb1e51538e09a813729c64cb27bcc8450e3618043e1916f1ef23fea92ad255108d4f3630087f30f124f3280ed01d107d4b9e9739373174a211c5dc92e725aa337a80ec169007e4072680c83b107a49d44e389b11526532c41f54159cce505277cc7bd1df151f6a3e92089a0f20f41668d071a0207f47f15317a62e4f7a78fc8450e3618e46778e951e3e48bc0b685fb0cb2376c27f9038a9d313fca74503988ae40e2804c84301fa07041f390089c2f02649958e8d20f145fe422844922fd46b61a883832359486e0888211008a026490d4d2d978234b2756c8450c7e3ab2849cba521254bc699b8d569d3b396c74e5317aa6a398a80fc12f203d38be41e81c7011638ba799d0a71ca53a4e41d871b08f613f47495175a62a52aaa5cc0c71c0951f6a438c3c9fe309541288ff0a02321249ec9011018a3cd26cdcf651e79471e4d8883b107a271c8e34e679362399c41d50e7947650e28b6d2a517595126a248844a667272441e89b11076468c8568bc1175a4a9472a9086a38f49d47c84f59987e3502a1ccb6928723e42a53d313294647b4a5390eea803500440d884aa4b720f40e38ec4a68305a40e39340a8e751cc2df925aa803192ca00881f035e04447ac81c11d3e020c04091109eb30ffc423881f1eb250048e38845266621243e1870f22da44ec3fc8601035e0444873949f1b3651f495494b9028645d46f3910d1e664c5c97880831c2d4bc6978925f1c993cce17f82fd03ee3ccc78b814f0292510a999c2eb2801471e40f81af238e0ffc93851c787fe471c9998e17a802385c04091109c2f500440f811105fa385a8e3c3ff2802471ca00948f01060204888548f9eb2523c0b2816d27fa212442194b124f2207c5659291147646344e38e5d21224a0ca678e2527362da498b8847280244ec08891cd223e2d549ea8edd2a26206c7928169289a2f8c3fc8c331f8e2a7c01a81af23de4cfc7268a8924be4d8c5278db716ba53b47608ce5295a431c87d93df266e51d49648baf211e4c4c61e8d4118c2428c84f82fb18d1471e17f8f59291e05a40b2944d262e207c088872b15964a4451d918d138e39748489283299e38949cd8b69239a2f8c42393fd10921fe461988431f8e2a7c01a9401227606bc8f78c4905f60bf48e38c691e663db4a6f950f267e334c92f9363029a2a249468e9b149e4b5ca7694ad27be2d7c84690b5242e2d549288fc7151253b4a5693df17c61fe4117823316fa46dca3a912d175e544c6b35251a4a212b49f98d5d1772501a928cb55189205945b491ef14762b2c9288baf174a484269fc6992831447e424911f0fae205c39587f92986527c69f87c322021e243c385311a56120c9258459102246ec7d25407a9164bf290bd2171a7d523e98b881f1eb204443958acb252228ec8c689c71cba424494194cf1c4a4e6c5b491cd17c6211c9fe88490ff230cc54f8843006a500489d81af291e04f40a1940718d20e441c783872552342c30085ff0bf240045aa93d522b6205c3eb87890f0e2044a7e912526964e2c7f68ecf226223143748509260d44963958843035e4cfc7268fed24be492c892854525ba42728add317103e3d640888b69108e1fe47e39401231a271c0d791ef14762b2c62482fd238e3ccca6f950f22b64cfc92f9363039253645448ef116ba3a6c92889b316e233a485a8baf1f7e4cdc9f2926b174a43c28e6c84727fa207c7ac8111006a500489d81af231a4c5c1fe808704f24734a6e82b922b6)) (q (ReplayFast.packedGroup 6 0x3eec7998e6521723b7476090c9259252241cc81c723de04747e38a9f274230f49aa863926164c54a9a8f3727b54d569aa8fbb16d2293c9be53a190824dcc8c2817f10863f1c54f8a891596407c4d8883b290e4c4c90e8f2327be4c54731548990362ee44209373230a05fc4218fc7153e2a2444c8acb203e26c441d8d5f1ab235847918f892626398c61e93df1a82482c90e9488a40b20fc422901f1f762da45658b53136242949b9918515123ccc73290b9108205fc8539283299e4f5476e8bb91132206c41d925f108606246808187108e4cec4248ba51bbe430c7658c491e0a27241788c3508fe3f1c54f8da707322f8c90290c7219a4e8441d937324be21048c2817f10863404423933b10920f941788f15073204746f38f8ca7434e846ad92e314764d8c5ae8d8b21f62eb499b8bc127ca318471f9209187a4c4ca43931729554e86624883b26e6497c420901f230a05fc421933b10923b2c4228fbb16d22b2c5a989b1214a2a247998e652172429c94194cf27aa3b745dc889910362e946ef90c3186a431c8668fc7153e4aec7e093a1234628ec9b193371cc6362c9f293df18c24874a3e8e3e9e0b20fc9b991851076497c420817f1086211c99d8849108a18e478285b50b6e3e4a99dc845102211fc38b86390ff21f0c99d8e1f1f9e4174897905b087e1a042e785311c164ce440b8fdc9ba720fc5278dd29a03407c422881b17723eec5b48acb16a626c48529373230a2a247998e65217221040bf90a72506533c9ea8edd10863f1c54f889924be20ec41e89c71a0249d49f68b5d1b163b0487d8fa118d2211c7bb9449147630d47fd90c927be48745d7945d1782355c41f91ef21253e8680f884126e646140bf8843108a20f4423883b24be51244248fa10fae18e440b883f10221cac7be8f04a127293c8494f05907612b442291851e0a0dfc420847f0e36047440d9373030e062444c925f29a2369c8ab8eed20b641743db92a926923b9c7498f1f0a5a382a7d0cb53203e2da4565884126e646140bf89b1214a2a248539283299e4f5468093ed16ba362c87d88451f763ccc73290b91dba3b0441e881b1772210c7e38a9f1132497c41d8c491f4231a44238f7714763fec9ef921d28ba380c8cb94498ff251227d0cb53203e2da4565884126e646140bf89b1214a2a248539283299e4f5468093ed16ba362c87d88451f763ccc73290b91dba3b045dc88431f8e2a7c41e88471eee28ec7fd93df243a51747018baf17820bec624883b24ea271c40d8187031222647d0937324be46140bf88431076211431c946f10813e864248c351d964f945d292c918c243bc71f9209187a521c7288be323da512c7d09207149a424aa24c8450e3620f431c92392676512470f8d611fa2120c8c486e90d0217542668eff0de24d4a98bd317243945fe422863922fd461640d884aa03f207c80f4ea5907612b48b4501fa03e4dcc0bf881b1095407e41d884526e6497c4208847203e210c752918526ea206c41f90bb107a011c0e391390c823b0c61a89c91f862f8c56589b1214a293c67090912a0e533ca0b8b5316ba372c7298e65251e3bdc54488991f8e2a7c634811123de0e841759431268237dc8108efb02d6059c8f388071d5a33c41998a3b212e52b49ef8fd31f3a43048638ba5284e2eb47c88fbf13be27749858fc1266e032c7948dfb1aae43ac6ff931320d2404c9c78ff117824c0469351e7907e461441d884726ea42ec41e8047038e044477d816702d63a949b988991bee4d0489c881b030e0624175883d008e071c16a83e523ce389c7f9808f21d639d467e5375959620fc4d890a5149e33848489507299e4dcc752941716a62d746e58e531cca4a3c77b8ec11772211489c91850c822f8c54488991082210c7e38a9f203e31a408891ef108e497c41d83a105d60f940ff937510362e9496a946f186a431c95381c7008e4d0477d944d23464cdc6ab931317822eb482093df295a425c51d915f026648da953c84110863f1c54f883d138e4a9c9ef8fd321f64b0c9784ead9082211441d844922be1f2c9238ead1c9551be23f88450e361fe430087c322c251bc796916f1f0a382c6de918b2595438e8609016a30b3a9442291390c824dcc8c28843107e0444423884124be20ec1d082eb21c652347618d9b107a071c04982cf008e4d0478c8ec524b63bec79a8d27025a04c480a548da1c620ec9b98841108e210c89c8ea510360bac41f83a111320444165827907ca07fca468ba52a3e346c974924d26ea0a548ab93e31bfe471c422871b0c021f0c39c94691dae4f5c7e69510a38f471c0e380471df5471e61a8acb107e26c48528a4f19c24244a8394cf26e63a94a0b8b5316ba372c7298e65251e3bdc7608bb91512226442088431f8e2a7c80f8c69022247bc41d884708fe211438d883d254e3ddc25693df147645a47e991c721f62eb4a2e90f121de43246ab8e51289a3c8ca6a85431c323b526cdc843100e210441d847f108a1c6c9b9925f091e12b46fd91691b363d9487f4ec388fe211438d87f9225a45bc76150e3907621149b98841108e407c42191391d4a206c3209185159620fc4d890a5149e33848489507299e505c5a98b5d1b96394c732928f1dee2a240c388991f8e2a7c63491ef08fe1c6c92f8c4929363f0c34c90e31eee12b451d9169102e) (ReplayFast.packedGroup 6 0x1c4c40f864b23d6497c90281c7244237e46ef883b0c96211c40f883f0e2647ac9b18ba51362429454490a7149e33848f18d5b10823f1c54991ef1476425c78192eb159605fc54f94ad27be2d7ca0f8f3321624d3c7729205038e48849a0818703123f0c40d8c4926e63b2c17590ed18d236848ab87f91d4e30d46bc8be321764bf468d80631cea4c048d34da19bbe061c0c4937305d643b4634838b02fe2a7c088925f1076211c38991ef1f8621047e3847f151231244d892ef1b4248f47398e8b247e516c95492790eb63e24a2f9421206230d425690e307662724a1c90791f5d37e642494510ff237e489692c71c96517a715ce2b1c95469e92791a6a98343a499754219362425ca5693df284253045aa8fd11f3535e6424838b05d6502c6bc8e1b20c6348c7b94d79a8164c447464d759aea35e26adc8431bbe05fc8ac883ea40b024c9a6864b1f1d377e40d884aa30b10f48ae54cba99620fa835d25f28b549f639594e89b7720ec23f85391b763a1c93e545b82ca516c83554b9907a00f4a5c5373903e21144209373230a05fc4218ddf240a226492f883b107e356c97a914d1c324acc42352f5a40a210441d9373230a05fc4218d5b25ea2f8c41f89b1214a293c67094171036407c42286391bbe16d47dd8b6915962d4c5448f331cca42e48539283299e226492f93d31092536c1758c6906fe211c23f93f3271e3e3c41e87b3096e071c910935aa56718e423f938f1f1e4acc91093231c954d6e991935b27254f4e4208845240a4f4c41d4d5ba03e21049b9918502fe20fc08888450c72210c6ef8d5b240a226492f8d611b4e201c3eb9525107a024c8e48f1902fe210c2a18807245206c46ad87d7108a18e492f9525107a024c8a68e19107e044417593411d9a3cdc77d90d727e205ac098812d05a20b1469d4da790764dcc92f8841203e461444c817f0312061c9028ddf107e35846d38c6916a62da456589b1214a2a248539283299e4f545278ce1282e362c5ae93f5103621147dd8f331cca42e476e88431f8e2a7c6248e951076210490293d310893a5661a8e951476374c9ef921d21c63f0c4234e958ba2520c4234d61908a2104902883b27a62122914c78d0fae1ce49144ddf9bbe407c4228639240a3eec5b48acb16a626c48529373230a2a247998e65217221040bf90a72506533c44c883b1ac23a544238cef22fe4d8ca1f883b108a4dcc420901f230a48146ef8d61108e33bc91387bd0f8e464c7e18fbb16d22b2c5a989b1214a2a247998e65217205fc8539283299e4f5476e8e9522fe4d8c6c58b5d27ea430451d847f0e3630d431c933b10863f1c54f81870312226434c946522ce312498a8ea519da272463494b5202d50fe5f1881b28ca1ea463494daa32711fc38d817f1086497c1da83bd0d3a464c818943f25521b647ae8815234933b66d3883e9ac3211431c920526e646140bf88431082497c41d8d6108f2121c423871b0dbe33b428a8513232220ec9b98841230a05fc902933b108e206c42185b7299220f46b08f891ab23c2c6ef901f16d22b2c5a989b1214a2a248539283299e4f540c381891132024c6f58b5d1b164fd4a0c82f106fe0474881945706f550666348845203e3eec5b48acb16a626c48529373230a2a247998e65217221040bf90a72506533c9ea8edd2182481442185b7107653244e4883d0dbe1c6c23c8c350c723f1c54f88990d3250649f58c4922ae0bac80b921d27be398c41f8a3b29c63c628c8cf8f1022205c8c884c926d6374477c4ddf908a210490293d310754cee4228841240a20ec9e98848a40b20fc423920518d2407c422881b1f762da45658b53136242949b9918515123ccc73290b9108205fc8539283299e4f5476e88431f8e2a7c44c925f10764cec61a8ddf1a022f8c7568a3b26c62d746c58ec121f6431c99b8d57290e48746e993de9fa33a944e44d01a30a34040498f19036221049b98899038e20ec9108279203e377c3eb925f02fe210c423933b1092044423f88450e3618e440d818707ca46bc68d91571fa236847fb94451d2a4d1c95492270f96341c83f94f519e640cc7204ddf90764dcc92f8841203e461444c817f1086211c99d8c351092211438d920518d2206c5dc8fbb16d22b2c5a989b1214a2a247998e652172429c94194cf27aa3b746248ecb174a377c8c0884126e646140bf8899103620ec92f88431a02211c99d8849038e11fc422871b04f2024c68d922122ae368482e87030e0e36428c0cbe329b64bf49b18bcf089217443e5948323023ada72bd5011d96395a6f5d373230a05fc56588411bd64fb2902c83f26e6461444c881b1076497c420901f02fe210c0c48d01030e211c99d8849174a3b2c56589b1214a2a248539283299e21147dd8b6916a63ccc73290b927aa3b749028ead26c63b0461a8b5d1b1643ec8648a3b1e0a0dfc23f811d17723f1c6d381c717c64cdc96494891ab616d46a0918526e605fc54f8a891362374a6a0d3df243a43bca438c3d1a82482c71f8c5d21ea43cc5e691ed289652ac886943322ae346c73a828b050e023c7105489908e20ec9b9925f1082407c8c2817f1086062468081872676212461a8f05139248147568a3b1d96226440d8ba517724d8c6c58bad1782369c5f18b5316d22b2c4d890a51512429c94194cf27aa2d7487d9337108a)))) (q (q (q (ReplayFast.packedGroup 6 0x12b4088921b1082386c77d54ff87fe377a8f2cfdb21864794a7f4fb387420b2c0ff83e51f66343c1d08211249a44247385099908e377c84c8d5b107a4dcc41d883f1f36426441f8ddf241e4dca7cdc72b095a1c4c7cd952325fe0f947708d090312542a7cdc3fb1bbd393e727908716be3e6aa77ccd719b653ba670d0a519c220faa7fcc6329fd430e63094fe9b972d7c6e550a198d2428276ecedd2185506ea0d90c29dcb3b9486150c1a8364302a57d4af1f7951e6a3c9438a977532ca5d5429a85221027a6cf4d10855056a0a883ea907520c4205099903642629cdd0b12735426641f8ddf213221244208efd29664a9492f8189030e377c175883b1ab620f4256872b29d2192c9b988470e263e3c40f869908fe0f9413c934320d24a1499591571d16367c9f585b50da2546a952cd5b107620f484c94b31bbe2124175872b095a4662a59c3ff1bbd3bf684c88411f8e377c42482eb1d9630d441d8d5b107a12b439594e9136242944e3927529964244527909b1dfa3ef441f8c6916d2394c6248bb9103e0f94a598acb108e2e94a6783ff08fe42c49cd91991dca2a2492f817f282e2a7c9469527282a430c9ef8b5f254a43ec5d690c9178243348508ec71fb6427c63093e5204a51748f68f23240e4b8c87350999076356c41e84ad0e5653a44d890a5138e49d4a659091149e426c77e8fbd107e31a45b48e531bbe31244238ba50e260ffc84c925f02fe50144208a8928d22a7c858939b1f8e1fe4a148a3b26c63b9479191ef2a4e430484592a5175a3efc7288699258d42666ef8d5b107a20ec256872b108e0ffc38994e9107e2104722847f0ff2044484c881f0d324fac91d92c71d7248e49a491292a72069a84cc9b1214a356c4e3883b107a49d4a659091149e426c77e8fbd1ca62a24423946914764264a728e6d21624e6c41f91ef1c9e2da49468e9b174a549c08888411bbe12b439583ff0e2653a46348c491772207c66e919921862b2c17582ff210e30cc5af908d175a43ec5e090c91df62f8ca31933727ca49ac8688f2323e23184353953a9ca3293c5dc881f17822b2c81294391c0643bc72895011cae43446198e589df7211c3fc883b08fe1c4c381932b207639cca638eb8a2b3210c0bf9158a6834d0441f4d0d9a1a3bec67c8258a8a351443fc864b1f1e11fca795185a30a20ea840c83b10821744389847f0d4e1a84352949d2102497c8e74dd59baa3cc49974e45908e1fe43508e449ab7377c1ff883b108e210423f8d5b1bbe206c1f290a70e2651a42e8884905d620fc40f8e7f24be46bc35386a10d4a42048e751af9082377c6ad8847107611fc40d90a70ba251a4424883f103e39fc0c3818907ca071c8d782eb26e6192c389917b22ae418c13e82791cea4a1498d9461249e3a7c7028d1d10920bac1c581b1026a4f647f99010a2f720ec423884108fe174492f8fc50c961c4c91e8811207639cc977917b20ba14bc221945f1ada35d490c8ed9208a4d2c7258dc10a3a378c6d493f91c0a4ecc70d4e7f838e0bac1f288411cfe33749e592ef04fe4aa49428ed12636067a853c9b1214a2a248538a3b1cbe478c6ef91eb07ca2ee440d8d5b10823f1c41d884708fe2e94624937322c21a9c35086a5107e207c0e381111a122b2c7038d29299e42dc3fc94f32932497c9b1817f225a4d3c54f8ee51e36335c17e91b303fa33f487690711cb631a46198a4f1ba6425c9ef941f16be34c471886af298238b45e7908d17c62eb47df8d2c9a6334c441d88470e264dcc81f92b524aa0a9ca2f92bf221a4d2482692f6a16f071c70383e5235e34240888849186a3b2c175838b1cee346c1e790b7210243b4835925f26c62f8c78e8c691c564d3c0f58ee51c364bf487495269e37386c98d8ddd28cd526666e91aaa56b211c389903f24aa4ad272dc315061a396ca4c51619362429454490a71476397c8f18ddf23d60f945dc881b10822e944238c4926e620fc40f81c702222b2c8d78e071a52533c8b091570ff2212461a8ecb05d60e2c9888e77216e346c8768f1b26c62f8c13e8c69269e4c6c7d78ee51e32474ca9392fd036253648d6944ca2c326c48528a89214e28ec72f91e323d6210441f881f1596533c6948ddf038e381c088883b108e4dcc3898bb9103611fc6ad8ba5189248f481d923f1ce63c748b085f916aa4a3c772908526c6061ca608b6929e63ae4910808f2636446c888821918d220ec420916116aa211c8f58ddf0e2611fc739903b038e0f9440d8d5b18923ae42e785d52442024c047931b17c6548c73a91b31e22418c1868c3325cd46b61ca826b2359421641d908521564d2475c4f1d838e381c1f291af0222212461a8ecb05d60e2c9888f1d21da42dc6348be31cee497c9b1934f1dca5304a9392fd289a38ac0d88ffe9c5751349678033255539de66e8f269d7320ec389884108fe4bbca8c945f1d7147ae4238699107e206c6ad88471bbe20ec8f5946910921c4c32592051cee497c0c38e2b22ae469a73bd1eb1076211c40f9205107e071c6ef8d5b28d22124175881b033e048c08f8e76a34f346c13c8e75051e0a4c85d91a69c5720ec423884108fe17447e2871325de4fac4088e8b20ba14bc36c8d6d2432517c9fc8e2aa39f4bbc8e7852f1c95507e41f91ef2a4e507c95694f716bd47ae41f883b108e210423f8d5b1bbe) (ReplayFast.packedGroup 6 0x4a64a2f92ef0a0644c43aa903f24fd3d2e90d8847103620fc0888843283a07049d59075107612b4425883f1bbe1cac6d78f4b19d6444290dd4ef1076211c256871328c553be40d884b107e044441d884726e653bc108921b23be1c0c79751df907a071c049804723be53ec7038ec52442210c0c38e1b1d1a378c7cf88490e063bea7cfc83f263e3e7c0f5910d1d394ec69d8883b108e2124a148ddf102e1fe4256871308fe39aca018e4920b63f342e7875526ae40fc6ed4e6b8b6a16e42d985b71cd53cbe9b9883f29de486c40d884b1e5e51b49b994ef107e206ca1d884310963cbc90d8e1b1bc6497c424883b095a211c389847f0ff239cca148f3d1e76496440d884b0e5648f48c594e9086e024ca334f2f90363cbca8e83e510953cbe424883f103653bca1d88431076211c23f87130ff239cc088872b095a3cbc9b9921b1d72531c04b9110a18343049d4941aa87720ec2569373243608444258111108e1c4c23f941d275649c4a1d8097055a0aa49a481b1208e454ca2f8fcd22ca0e2c88a9504a2cb20ec42387131bbe212489891650ff2401288ad1151a3e093aa77c81b109620fc088883b108e4dcca7787031e8153be41e81c70126477ca0594fb1c0e48844218e1b24be378ca7787031df553be141883b08fe377c9b9884907164c7c0f594ef0662420a77dc83b108e1c4c23f87f91e5e39cca798eb89e8320fc40d8f411086212c4238ddf04f220ec40b88110fae1cac3258f7d08fe3bec92f923d109241748ab8d1aa0bb4dcc92f827920ba416c9a492a9252e386c0fe94ee9df720fc40d8f41108620ec25681111df6206c425827907ca4f2a77dc84b04f2212466e83e51a123bea91ec83b108e11fc92c84ad0e26377c3fc9429247a39cc82d8f3d0a621d5479d90f91ad23ce27a0c83b108e12b442581110e2611fca0e93ab24e24d24823915328be3f341568847283a212c41d87131bbe43141f4916522623d04802d3b1247e4012856cba522da2f0485693371ec6433a866c83b108e11fc5d28ddf109230cc39c87f9218e433499b91a3215a2f345e78bc10dea52847a38b550f8645a48a854a3a3de28ec5658a8929454ca6a519328a2eb528c8ba9312a9472ee498994a3179a2f3ca2590ef0dde4fbca3c53219bbe491c41d87131c964614990502590924094867931317c609e468d4d5f907a38bc996546d830e0624a364f639ec6357ca535111909644448cc516d96d245b2867c849186a433aa26c83b2956513427f80e527853d8e5d2884726263d8ca53cb69294d39ae41d884708fe377c4248739226239ac6edc84710921fe439c8ddb226217fc93f86e71ead3b2e7e69046aa43497ca9050cf9dc6433c8508ec71fb63b2c86150cd909230cc79290cc9eb33d648d053299dc6430a81fc847207e4ca46e14ddf9bbe356c17d91091f613a1e41d85d11d0d356e88488431ab620f46ef883b095a206c0bf872b29fe356c41e8ddf22124cac41f8841103e488c39589b1214a20ec93a89c7299642447299281149e399ca5d939b16d2210c0bf81c11b5e3d348048acb1772206c2568aa129ae03f4624906517c60ffc8cc8cdd22760bac8888e91250a33ac0d38e231d7e4d241cf8d1515123d44a0a9497251a211c5d287f91b764a5451d8edd23de06c49679500a9ff212417583ff233154068439500a0cb0ff4832532b9ab620f441d8ddf26560ff485d8846a657377c8848843107e206c995881f20c94cae41d8d5b107a42ec423506582fe41941428283055a3a42832c1c102fe0f9c8328d0905fa4cac8b954d7a996535a884c81b22124dcca7f90991bbe0bec7d4883ea8ab515441d4cff87ca4f2c68d925f2a5543368668cfea213211c41d8d5b107a44244248e7121761c1c6ad883d108e4424420883b08fe2124738848f21764c4441f8ddf04f24dcc84c8211108e53fc41d90791cf2455c7f78099266a1c4c7454e79908e356c41e883b0ba23a1c23f92ef0a6614bc38991851cf13a2e7e6915c9cf339e474553119bbe21241758841107e53fc84c8d5b107a4dcc41d93110222486c70b8e8d20f2445ca2c8e1b1fde0fb4a6392b922ae49849778e391b3a364c71d4e719bbe0bac84c883f29fe356c41e937310760f9425687131ce21cac66c90811f66548a66cc83f19b20624a368cd71d560e8467382eb29363ebca91819924ae0c2c94b4fb384f23ecaa80cdcb2096468c99b8e03294a52845e093132a01442641f91091ab620f441d884721764dcc84c921b0e0620ec42387131bbe33649268cdb108211fc6ea5109908e20eca348bb926e642647e48d5b149e399c4d8883b107a49d44e394cb214a424441f91ef295e442440f8acb299e28ec8cf8ba5108e2a248438dcb1ca642c49a7904b1dba2f8c6ef8d0f05d630cc86388411f8e044425683a129fe312439594e9291643348508ec71fb6430c9f29337234642b4a558bc11e12528454f8e4e9a1f4dcc84c8fc91ab6293c73389b1107620f493a89c72996429484894af103e2b2ca67919f1512421c6e58e5321624d3c5d2904b1dba21047e3883f0742211ca7f8ddf1892343c7f28e71153e497c727942929424aec5e091a3204a4c4c7019501aa02434485091e51d8d39c641d8d5b107a12b43959198a21342646ef883f26e609e47d982fd249b42646ef8cd929fe356c41e93731076)) (q (ReplayFast.packedGroup 6 0x205c8a2539d907612b49ce4ebb9036212a8a9cddf108e20ec41e84ad24363a1c2e8871322a611fc75d857d226246142b4883b095a1c4c6ef87d710364f143a48f071c1648b4a3190c5108544c642487392261486e41088472436206c89d8ddf0e7221249d5952721d2212c9b9946d107e486c40d8ddf0e72212473b8ddf24361ce4424881b109644ec97d83cd079e455c41f8111212a4dcca93884710761d1c3a48e4b27560e2c389883d29863c1c99e8fc90d3242ec91f87b1042254741f084591dce432c7da4fc9974a4dcca938fc9138e211c41d847f1036486c89d8ddf0e8e1d24725873910924eac7e389b1107e47bc51d8acb107a49d45448a4f29863c1c6ee8e0f153e393ca50909719c2429484894af299e35ac80c90871b96412c72990b1269e30d4088871317723b945e090af21924cdc90d913b1036491299bcbe3266e433c989944d28c543a66ef8749107611fc9b98ddd21d2382c78392591079383e707884aaa4f192c4d890a5149e33848488e531476425c41f91ef295e2b2ca67939b16d2211c41d881b243644ec6ef87470e92392c39c884927563f1c4258ba5151235ac80c9527251a466492f817f153e374c9ef916d294a43048898f8f0c9620ec6ef87470e92392c476871308fe530c3958f0708b2353474b860d0efa1de4920918b2a5213bc82f4f8f93923e3c0e38189030e4dcc424838b022220ec049927704f2502c16692211c365154a8c81eb275e3f347ef94b91a2e37627c7cbe31f1e377c90d8739186a206c527883f174a211c4d8883b17722f0485790c91ca9444e6ef88ed107a530c3958f070efe35328ccc83f2436206c6ef8739109239dc6ef883b0e8e1d24725913b107a1cac8cc53ab909620fc088884302fe4eac889883b109605fc83a87130c96398466b907ca437206c41f921b21564f7441e884b26e643a4a368e76a7bb192c855881b109620fc90d883d038e20ec423871308fe377c9ee925f030e53bc34c92051f0e48846b6940f22ae469aa77d4ef17c6211c52789b11476425c67090a5212220fc8f794af1ca62b2ca6790b11036486c41e8a891ad640649a7941d153e374c4218fc727be372c5d2952716d2529486092c927ba497ca0e884326e642ac1c5881b109620fc088921b107a20ec423871308fe1fe472294f328a2059488c8ecb255551464238a4f136228ec84b8ce1214a424441f91ef295e394c56594cf2162206c425921b107a2a246b59019269e507454f8dd310863f1c9ef8dcb174a549c5b494a5218220eca77945117724ccc5f193371c0645b45e093dd24be50a46ef8f2513923f0495d9439294643bc9a890f31eb14b2661a90c722da272441d8bb917824ccc72ad337219e4c4c72a94a2a7bb20fc40d921b107a39dc855541da15620fc90d883d1036212c088941d2756444c9ee808f05ee41f2855c81b109642ac9b9921b107a4b24874883f038e456470381871d56211c42494ef1cea20fc088883b28a20f9468652c99596293c4d88a3b212e33848529091107e47bca5794cf1036212c90d883d151235ac80c91591f8e42ac0bf8a9f1ba64f7c6e58ddf10923c946198e5321624d3c4e494ef17c62e94423883b16d2549c8b69451294a2ee486093331782431c99b92c921423b1c9a08fdb218645d477150ab9076206c4258849108e391441f8111243620f48ac90ab26923bec35383e51a1252628acc83f1036486c41e91591095486ea778be31036212c52789b11476425c67090a5212220fc8f794af1ca62b2ca6790b1022220ec423871308fe2e949b99275095a42ec5dc921b0d4e3d2c1c593e710862a7c7e39495277a4d3ca2694b719ba497c0c381891512374c9ef8dcb1efa3f24a36904b19ae43a48d18faf138e4cdc0cc8e4f1c064a5ca508bc12626433c18b8d1a9efb377c40b883b21762ee42568be30e2611fca93916d0fae192c39591a31782204499b93131efa380c86794030ff250a47e6905b1e7614c479e8e0b0c1a3532a26d37307162f3ca2686b1006605a4a7a4cdd908e206c90d86a71e964f2c1f2884aa7cf212ca0e93e69e97206c425884724361a9ca77883b217620fc08893731e963374a98925f030e062475583e51a1a53a2a98d37319ba3f247a58fc71bbe21247928c331036212c423921b0d4e53bc41d90bb177212b493a8be3149e26c451d909719c24294848883f23de52bc7298acb299e42c40888713174a2a24a988d6b153e4ef46e9934f27be372c8258ee5219a431c88e83e51a125264a4e89c70672393c80e94a1178242bc99b92c921423b1c7ed90c31dc64c4c93e94aa9a1b07fc41f83a1038e011c16a8d0ca9d31cac41d8847109250a46ef88170ff21a84256871308fe53a473593b120b64f842988f3d1ece382c6b2929c99bb377c7a58817108e21243fc921b0d4220ec256883f02221c4c23f93730fae192c39588111efa337492f942920b64aa42988e0b1a9a183479e8f67278635a48ca4cdd936242945278ce12122394c51d9097107e47bca578acb299e4e6c5b48f4b1f8e377c4248f251866206c425884724361a9ca77883b21762ee493a8be3174a2a246b593bd2a4e3b948639531153e374c9ef916d178242bc99b92c921420f9466e8d091d8e46ac7ed89c7265154c66ef8817108e21243fc883b095a0444389847f275649c4a98934922a6) (ReplayFast.packedGroup 4 0x3a1c41f9153200220ec2e8871308fe4dcc8ae9185261a517c7e68e0b10424f2ca918e25109638bca48931f030e4c6c9ca531fa63e4cb2712ce250e4a2ee2712c83b108e11fc389921b261a377c7ea8843248e461470593cb17c6205c41089b1214a2b2c5278ce11c4a4244a8394cf22be2d5494785d128be457440d884b10222e945b48e7524be505ca41952b1b1a51a496a91f71e461fd461a8ee52346431c8128575178241b4a3994a09ceb486c4238fd51bbe210c923883b0e264614705847f261a1744a2f8821107e454c0e390011036212c98f819f023e048c73a8cfea9230bdc13e9490a63f212c047808b263e4bec8ab8e7325de363c81d53cb9042211c6ef921b1faa210c923883b0e264614705847f0ba2517c986881b1096400413c8cfe9fab3f548a9921b107e400441d85d1108e11fc9e54fd59036212a9e5c3e902fe206c41093cb1faa047c17c80f727824d9a9e5c3e902fe4f2c13f827d26363bba743d21b22a6400441d88470e2611fc6ef84ad1d0e461498684e709c6139475d881b218a210c92394c31c160ffc9908f07267a548ca38939d23163b4c2a1952120a943160bf83e9218a548c3538821279540064238811107617446ef88490e721fe43e285391c8a40048a284b3096e1f5c6a251459092377c41d88470e26))) (q (q (ReplayFast.packedGroup 3 0x71c41d921b0ba2211c38989b1214a293c670909108fe377c9b990011d0e27247ea8843153e541c7e3881b248e212c8ae934d096612dc7258f07267a382c6f18e4528e2208438386fd17c6460c71793a51abe497c0c39483272a3f34822919b2859460e56589b1149e33845449183277a30d46ef8847107612dc2598f071096533c38990a52122394c41f8ba526e62da49cd87d72246184c83d8b550cf238c49ea92d523ee430486393df151220ec9a6883f038e293c9b989b123de45cc1c59237026a52b492f94f12136520c1ab8fc0a7bf4f7c8568bb91a7e50447e2925f1cfd45766ef921b1faa210c92388471036) (ReplayFast.packedGroup 2 0x20ec4239435043e086470d92131ce60de4a4e5435a2a64dcc1c0883f07f650d2739c841108e1fe441d847f0e26454c9b98e732076436c9c88eb8a437454c90d8379107e207c421915307f604949b9921b24e207040bf83751b5e498c742812d1f71486e8a9883f07f64dcc1c09434a2a7210440f883f22a6)) (q (ReplayFast.packedGroup 1 0x20fc8a99373103e0fec41d921b05e2450c10f82191c36211c389949d21b63c9c41e5143a2a620fc1fd91432437212441f881f2436454c09283fb26e6) (ReplayFast.packedGroup 0 0x84122a6500441f5153a2a6206c425515387ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000040000000000000000080009000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000040000000000000000080009000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000040000000000000000080009000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 84, 87, 103, 174, 207, 219, 235, 251] 0x800080008008000000040000000000000000080009000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
