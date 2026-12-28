import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb956b236)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5602c)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf05d9256)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3946686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x109e0c416)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfedf63ea)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe3dc024e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e2226a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf85e925a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1348b8)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd159b244)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb155b2b4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x11b62f26e)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf45e1258)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdbdb035e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3545a895)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x10ce12422)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16625449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x101dfc260)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c6b8d3)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f88e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3ac568ab)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x111e1c268)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd2254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb5563234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11f637270)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12581a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ae0e41a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128820)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13683c)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x16629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdfdb836e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x110e1a268)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeadce252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb355f2bc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x1388c0)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d82a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10de14426)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe75c738c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738e3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe2dbe24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x108e0a264)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x85)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d53a8)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11b806)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12163b272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd95ab248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x10a60d418)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11562326a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619268)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd1d9c336)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xba15426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xb255d2b8)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x11c63126e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf55e3258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10d613424)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12789e)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13583a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd5da4246)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x132834)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeddd4254)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb6565234)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x139842)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12c8a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10c611266)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130830)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x116e2626c)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11161b268)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x106605262)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12a824)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2022043e861) (leaf 0x11e635270)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf75e725a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615428)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff3fc)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63cc758db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc758e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11a62d26e)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc8589310)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe35bf24e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12b826)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb8569236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12263d272)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5a034)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf0dda256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd8daa248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d264)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f725e)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x114e22442)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x18620c21803)) (.fork (leaf 0x15629451883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10fe18268)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x20230440841)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x131832)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11be3026e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3a473867)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d88a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf4de2258)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdc5b124a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2dc4f897)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a625449883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x117e2826c)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12781e)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd55a3246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10760740c)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023f460881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xed5d3254)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5d64234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11fe38270)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c828)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12589a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x133836)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1368bc)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x105e04406)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeb5cf252)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x11de34270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12d8aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2ec4e89b)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff260)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe7dc8250)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1378be)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12f82e)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2844e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe2dbe37a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x124818)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x10960b264)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb7d68236)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x121e3c272)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd9dac248)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10ae0e264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf825e)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1c629451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdfdb824c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619430)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd259d338)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb2d5e2ba)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x138840)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf5de4258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee35c5b897)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10de14266)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c7250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x118e2a26c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe25bd24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5d8ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1358ba)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd5da4346)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1328b4)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d5254)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1398c2)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x79072)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb024a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3544e895)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x11762726c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1622bc568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b434)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x106e06262)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xb4d62234)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x20220438861) (leaf 0x11ee36270)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf7de825a)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134838)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x11ae2e26e)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe35bf37c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668c5)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11462126a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x109e0c264)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15224444809) (leaf 0x122e3e272)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca4294c7530781085610a83988a4716ec4d585b4864b0c9448688b70a45149e45d88af074514961dd839a8a471a7c41988028a430e6c28fc27f04fa0e6219fc90b0e4a0cfc394427584ea09cc1cc425b84aa096c1de451d9afa3632209c4131801143e2098bfe89df104c5fe44a988262fea253c41317f10fb61f68b1689270fb458a449187da2c4a247c3ed162112361f68b0e87e70fcc584448b87e62c1a244c3f31609121e1f98b02890b0fcc58043f787ee2baa241c3f715d112061fb8ae688db0fdc572446b87ee2b8a22dc00b15b511562038a8488a7101c5414451880e2a02227c40714fd11361fc8a6287ff0ffc529444b87fe2942200c4011489102e2008a4287eb28d420583f5144d11262058a22820f23dc083408591f6021203ac8f700e9111e47f8081088b0c2c06f44438a7e16e2220c5bf0a66165221fc50d0a1e246a21ec90d0d3a20cc402443b878a1184385845681c3038447f442b982630540fec1fd1211104e5fa800117ed1046316862f0c6218cc1e086f70df2246a207c1cb0a921882204c07100dd100e4808595130e164a1feca5b14ba0fee235890287ef2b7c1ed8ae087e72bf42a58afe87e32bb44a88aee87df2c6458d8129825215ac48043ed96160f8458640a9894e02a448240d195962b244a68a9e81972acc0658ab48017002c5628ab3156a076c0058405080e2b140688a75150a2a5c005840707f22b140688ac715562ab454f8a931506103c53941db9512252454540d1956a2acc535893f14d9002e20880d1080e2a1c2028a79080629a41ff8a5903b60fbc1f883f307ee0fb40058d8b1b1227a2005c00b13ed0fb61f68a0487ef0fec50743f387ee28721f8c3f314590fbe1f78a3c83b70ff452540d1880e10141fc83ff08022a6c54e8a8915162a1453a8a7714d629b45328a53148a03441fa83f1144a289c5108a1503b6284a068ca35145e28c406884088823101c20283f9155e2ac454f840d152e2a1453b840f94c6296c49c8a5c881b2a7c54489451515102e2058a110786284a205c3f11429102627388fe880f29ec1ef8a7c880b0fe42018a6687f3101420383f907ea0fc451b8a39146228945138a21142a076450944078802291a202c3ff14a9100e201840107fa2922201c3ff14ad100651f800314810ffe52683c5149d0ff61f783f914750fbe1f983ef14550fce1fb83f314350fde1fd83f714190fee1fd83fd1b12361c4f343fd801627d21fdc3ed14050fe61f783f514510fbe1f983ef14310fce1fb83f314150fde1fb83f91b0e36144f243f9801627ca1fbc3ed14010fd61f783f1142d0fbe1f983ef14110fce1f983f51b0a360c4f143f5801627c21f9c3ed13fd0fc61f78a0707e20fcc6c08d7f13bd0fce00589ec87e30fb44fd43ef87de0fc46c18d8113c10fc600589ee87df27f41f6c8fb13f1002e47b89ea801300244c2800a87d700244c1800a87d300244c0800a87cf00244bf800a87cb00244bc800a800f00244b1800a800b0014495800687c30014494800687bf0014493800680070014492800680030004491800287b700044908002878b000448f80028787000448e8002878323f447c8916877b23ec47b8914875b23e447e8912873323dc47d8910870f002c47a80088707002c479800887032354005437b91a6002a1bcc8d100150dde3e7800a86eb1f2c005436b8d92001a1b2c6c7000d0d4e3628006869f1b0c003433f8d82001a19ec6bf000d0ca635e8006864f1aec00343178d72001a18ac6b7000d0c0e345800285ff1a2400142f78d0e000a178c68500050ba62af800685c3157400342db8ab6001a16bc559000d0b562ab800685a3155400342c98aa6001a152c54f000d0a5e293800285271494001427b8a42000a13bc493000d091624880068487123c0034241891a001a11fc48b000d08f624480068473121c0034237890a001a11ac483000d08ce24080068463114c001422f88a2000a113c44d000d085e2258006842711240034207888e001a102c445000d080e22180068403110400341ff887e001a0f6c43d000d079621d800683c3104c00141df8822000a0eec40d0005076e205800283b3102400141d5800e101c00241d3800e101400241d1800e100c00241cd800e10040024199800e0ffc0024193800e0ff4002418d80060fec000418980060fe4000418580060fdc000416580060fd4000416380060fcc000415780060fc4000415580120fbc005414980120fb4005413f80120fac005413d80120fa4005413b80120f9c005411d80120f94005411b87c2002208cc3db0011045e1e18008822b0de40044113840a0012080c203000903fe0ff800481fb077c00040d383ba0002063c1db000103160ec80008187074c00440bb823a001205bc11b0009023e08c8004811b045c002408b822a0012044c101000101b607f800080d703f40004069811a0012032c08b0009018e044800480c301b4000405f80d60002026c0690001012e03280048087018c002402f80c20012016c05f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x114e2268a9908aa1da42028a74889b114c2c383fd0899161e3b48a7287df2c641f789050b0e2c6a3cdc5390c0d1da6535808314d91cb65648acb0a3614541e047258da61eb420f86e48e471eb421486cd0dc91c860fa821d03c5165e21185968dfb0c541e046f78ba6225c1d2460d8c1a240a365c5390c191ad643a8864892f125c24c83ac8aab15541d646a9920622bc3044691921a20144e088068cf723fc11c824509e5191e391890a8c0b1814481417182e2246230dc5b1054a16d2308c6770a8616c203dc07b0779176e487889d139e22922ecc861136a21a22e9c58912190e861d0890e895f23fc257867309e11716480812706ae05122d1c7dd0fbe0eb22c8c591120115c609485711209162645c89028a3323fc27a83d30a2f14041e04511813a027c1cc44e786460c841cc44e186a20d5448c44c18dea1bf41e043d391fe13d411a84f086f31c94485437190022432125c5170a32246a06cc835106220bc41983c10a22144c48d405d9a2a20dc68b4035850a0abc3b2876b078100ce48281c5005f047c0d2402d80ba2422015c5db0bb2246a014c71d0ba5009e0158025005e00d448080290066243c013837910f61aa42b486f71212092c448858a804f00cc0148035005e00ac01288ff004e240448783710ad221ec484858b11220c2c125402791fe00b4012802701c20364073437987a2184432a890486e30f4c1e88905094a19542b286750c8d073e36683ac806700a401a8901005e00ac0128033039e00940198029005e00ac48483430495073e484824b10f615a447088910b11060e38d86cd0f21039624e879a8073128438e8790806f16e44c585b6806700cc2738908806723fc1858908805300d44808037006600b401c8003004a009c1e18029039e039443d86910d96060c48143118fd61fa41d642ff8d9e1b92178c24b12110a5e5a98b688527140c28284c084f71a5439540e581ca23fa0e7c029006a240401b8033005a00bc01c80030056009401383c310f61a440e785690e41073e480887b0d22195c3d681cf05260c34365867712120c2c1808967049a127426a823305e2140c28283c105fe11dc27083ad0ac609ec14b836f06e216c217fc90110f6195c1868301093a0bc417f830b0b4618a430f83790ad21ad42c888d911b61712149c8ff06162422117c9050aca19320e7c90110f61a4432b87ad1212073c18686cb06021274178872d0da20eb41188796839f23fc33d80e7039e0c4418389050aca129430d864d045e0a4c17883ac8e5b14bc48143178e5a242a14bc545052e222c18b42ff845e0a4c1d642f185e21b343cb42f185e20bfc3724763833a2412273c49d061a0c043d686b689c3138427384d4846708cc11e84f68e9f34f41f38d3e8d1725740ce467b91fe0704073461d847218722ddc905037e1a922b5ccb3058632d2263cd151a2e20f441f83c0805300d4480887b005200d448080370072000c1e186910306240a23fc3c10d361cb20cfc26b0741060e3d68463098d00a6013802b006600dc06c87ad006a2404016802f0072000c01480250786067c3a781830cf624242dd824b11261a4426984d110f6020c2a487ad0cae128423f83ad0d9a15aa23fc293052e18a418b868a8107020c23f88fe8ccf322c64f4183920a24ec0c188ff0cce06723b0cce707ca33a23a0cd570e811d3e0198039006a186c480474986360e6a341c9710745036618680d88c230f441e98905093615943084317862e1a0c41346bf8d7e35823a0c6bf1abd1c7e418882f12350c36186890881b300d4480887b01b11c1624e87968d93127426a44c1918222f448d44bf8da21b9206cc6c90cee00e401a80330d9211fc06c8705097e0f0c001803709821c7c11e849d09a91c7e26389028dc71d0427b45a38d6612fc2d14683869e0d9437145a39202168c2d48590898f11743414317862a0c5c37144c18982131c38f8741931613e20c0c181120613163178628897f12fc26284f68e7f1a8c486472192021644168858e8e3f130426384f68e33125c22b47058d9200d4480803300721eb434886868def0f541eb86b48a6b14d41e046cb8f5a1a4434346c9927a23fa363c5e70a551ae646686b88b8317042dc46c590ca277443146c38b8217162e2891a8d831d6c48d46bf9ab60fa46ae46bd8a92208235dc6770d751ace35988fe8d6b1eb424e87c70d691aee46286b98a92187a35bc8dd0d6b1b443c946b389e2266427946a98ad2241432a8673093623a432346a78942134a352c90502ee066a2adc56910d5067e3d6819f0caa156a2b5c6e50dce0cf43458629052615ac1d646918cba240a345c24305aa0f02344c5b1135e16ca0cfc905033e0384333c6670d0f134c4cc84d08d0b09141e046839202195c2978533075a0f04366868f0dc9195e480858f135e163230ec36b0781186e32a855a8c2f1a8445588008c2b067c482454d8a9a242a0cdc19b1209184633986468ba71c6c1d645bb9212093c4b4824a8b17239c36888628b131f9c433424f849e24222b5c6971219157e1cf890e8abb1a54372455b8f5a129426945598422082c1cc4215843208522abc8af113d15562a285b08aa70f6c297856d0a5506960d2895f033d154616082bd0779153e48788a513a62282294c90507a205f409b819a850b1d3c294428385060a141cc454d867e) (ReplayFast.packedGroup 6 0x1d3a287cd270a1d1ea6692850e89df336c27744a999b212a23b0ccd70ec21ea467047618ec233aa3e4cc550f8f10ac620449198221242247cc0f091d122660684888f6f3024243442b894e1edc3e38c070856305a3e3c7c718491ede3db8c3288272f5c209446d97aa11b2227cbd3089d1d465e7844a894f229c25387c9179a1d445ee47c98f922faa453cbb9114b2e8c451cb8d11432de43e5cb670f4b2d44246cb3d090b0fbc595446b959e102a1f7c76907de12342428af1159a11aa1f7c3ef16391da655b8587951a2a821feca2107f9147650f83fc88ab147422a85871ae5115622a8d7a8a3b14743b485871ae11da622a8d788e9f1d3c69d87a51a651d3e3a78d428a1f143c69c87a51a61143e3a78d4089df13bc3d48ce489df1d8467744a989521ea467144a98ec233b2248c491095210ac60f44a98f8e30b2248c7b71875123e247849108563072248c7c71855123e3db8c3889131224247842b1835123e3e38c2889131edc61b4487890e12242158c1889131f1c61344878f6e30d2209c413090e1d445f244878f922fca236c50f08da1d445f1446d8f922fc2227c4ef089e1d445f0444f8f922fba225c4a908961d445ef444b8f922fb2224c4490922026c57a848888930fbc590440b8816123c243846d15e5102e1f78b1e87fb113c3b483fd0896102c22487ca8a7714ec4814521921e0edc290489f920a049c26f472180021c822cbc9010b86165a125c3c500fe01ba06cc82f1062092c06c4111878a01c4136806e82070f6c096811102051c661e28718830305dc0c0444188822402207c1c1081d0a0648782810a49227648788ad0fc6227a44bcacb0a0e2b22034c06900c60ac244ac2b7127a0ac21d2c791133e1e620d0c9050ec6255c0d0439f921e0e944af839e846708cc47f409187be02421d1c3a3121d0e6e1cd890e91230e94487460b8c16240a304c6091205183e30789028d03001c34042998532242a346c0010d190f9e1f388949007200c48643e987d2235a1eec3eb07b9192632489048c8b1914482449587be1252395c72b12151c9e393890a810b020c04241e38002078a394c72912151f461f287d0911b0f6c081429b8536242a14ec29d12150a86150890a86330f9418c429f853e242a2b0c3e10ac1221e1e2806e91070f0c0184209800a08220a5c14b120105160a2890080cf000c0334141828224020a3c147120114ae1ed852a83af001c0eb424984922422402c8051219201e403890c8b27164c480458d8b1a24022cac5951201163e2c7890090132024486487987d623ba128c2511211091e123890890af22844874009801223c2424c89d121d192e32589048c0f181c48147ff8ffe2432421c8a7121d1ff6451890e8c9b227c48740df81be23fa1cec39d121d190e0d089048347068c48241a5834a241227bc4f711fd115e1e2845689f713ec47f44f189e223fa27cc4f911fd13ce27988fe8bdf193448244f589ea23fa240c64312090f8e00483e288a324042b4887b0b2510be1ed85ef0a8614aa200c90d10fe16241b84049809210bc480409b8902026c56980d115922b2c56a850711fe2ad455c8aa308022a240548a8a83b72a242588a8a81371ff42288ab51566076c2288ab30ffa026c2008aa5151a113c3b483fd0896102c3e58449143e24bc51041db953e2a8c0ed840081372a2404d8a8a907f241432289b30c91050e0a18900907b0874111839890771e3c4e287948b8f2d342e38b4e8c2f185c48643cd80120f341f140e381c623fa221c5bf0885148e291861b0b860f023b3c75f0ece246a41cc88b10ce271c42f47cb8f9628ca228c45115791e763ce8d5090031e746a747fd88a22afa1fec3fd14bd1da63b48a6e8ff7240c233836d920618c4305436186da0d8448c47eb9a6a223469b425d98ce097463447e5973e18d45d0475599661d5465a47e18f8623fa3e7c7ad03061e4436983ac8f9b17540b783c1000a0ef23a8cbdb03962f623a6cbad173e25845d0467f8ea21d3448d412186d204841a6467588421b922b6c56d0ae60eb20e5c675120a072c33f88fe89bf24140d68762833b24140d6819d096f05fc0be839888b711f427844538a9216c2126c24d121111362c18585075910561e18414881b15fc2bb83ac85570aac65144079206183c4d3860a880b14c430343f98a8218bc31143f78e161c1c1d640e791fe038449e80e687e721cc3f085d887e30afc15d891887db319c1328c6881971e4c4e6878e80170fc43e683ed07e60ffc57d83f708a6113400583f9080a101c56d8ac915ba2a2420680cb15162b2c25b8a5c8197298c53b80cb15162a245658ac914d629b406484df11fd032e5428a7315062a6455580cb158111362268a9308b60344553445388b603442298aab1586002c56e47cd87de2c921f8cb39166e1f3459383f116511f361ff8af70916124c241c3ef16450ffe24187cd08a22b0c1ff845315591f3656c8451157a2acc55a8ad71596253c564445187fe2aa4553840d08030fd454743ff87ea113454a43f588a21f343e783ff08021f2c1fa47cf87fa29823e6c76914e11f2e3e588ff146210e451747cb945e00b451847c997ce001c5f447c79842001461147b7985e1b6c61847a999ba0c3466f47a5921a34bc4408d2c8f3b24346a685891a95161e6b683eb1add11566ba80091aed))) (q (ReplayFast.packedGroup 6 0x22a2531c3ad081a298a532c30d0f860ada531c4ad086e10520f9c1f3057a2252347c68f0d5a1a3251dca3b105129861d68531081a240c1d685a3085d297e17382dc94bb243429b869706e1296e0fd8301056d296625584ad0759114648085c30ad211422a9c3ad0622151c2a94a5780ae294a52ac8dd0fb622a2529c03b110513ce0ff821309e524ee27b81ed09e10d9648683c112761a741b286ec93071404212898314a3263426a49c788e2271a527c5030a0a246a526c8ff09fe11c427d4a4b88d20de24c7c98f062d1836306898d125d292647f84ff08e213da523c4770e31291632e84290d0d24be481862f125d1836481862f0a6e1832521c87b0ab52206440890c9483240443f85390cad0cf6373833d0dc928fe21684291106049448042d58c0e0b543054a3d83ee078a268c03f1105081e10b820709a128ee19488209473142c284891a946f24140d681270c2928d60e288fe93df327465589ee90af1f5442b4a3384be0ef2518c3b9074d27e648281bf13f128be2df83c0945b342c68c4a2b992e268e6538cb88817240c30489a30c150fd623b861e81a30fd4068840a945301cc48f4a2780061542502c1ad140a240a512cc4718b5288e5a68161169d288665982d31969287e67f8d0a93e727cc2c94a0988a615245044a1d969a17545a74a1b96ee2dfa50cc53d0b720b6c3144a1783fa0ada3f7c53d0c4e0b6c2dc421b8fde086a50ac53d0c520b6c2d94241862e09041bc4a138d4221cc16b421b8d2a1a320bac22104360e620b9c17302ea0e62508c1bd0c29280e481862f1405283e5a685cd169d2836601873f180927763fe89dd10ad282e2a4888b08a628260ff85b893df23f445289071996244425489ee93ff18b44ff4a078a6e20d43ff494d8c5e2532502c53912011b2e0d6890103661b2c4814a03920606cc0d6860d0a66240206fc0df11fd28061e184b681bf071406f49ff8c66246a4feccab197927ee48281c513f304c40cd49f78406079427946a583821a924fac58f040a1652228c45113e7268c2c849f19116114a4f7c91519ee27a44f6cd0113d7343468d49e991721ea435f880109061d0424949e593ca24124f3c201042e13ca4f2c1ad006506060bb89b3132e06024f1c63107812786318849493bf088410d84b68ac7158c2b383ac93a72dfc5c949cf88c2115a4e3c6310c492716233872e938310943738957042e263426c49b588ba115a16bc37105ae20224aac90503362554321441b883610524d9c53d0c5e189a4d8c2e90592189a4d7c4fb132a13d24cfc87313331a844c2c6e5040e1bb223fc90b0a9a0a14233847e9307109428084d893030a141e0869b0e5525fe48688730fa625424bcc8ff09fe11cc27b497592161a8445b837892e310a443f86e492db0d7c1a6496b8f6a10a4234865d09a525a62b4858109be24020d5c905035606ec0d241818a7a06024b1c54908fa233430f495d9216119c4514957842e081c26a423f8c0e08fc306495389fe118c26b4951921a249c49d422f8ca208ba4a7c7a10f621c7a4a6c5410c4d22f60bb88bc90df21bc434494b883e10522bcc5790aea0eb231bc4710c6e188213bc24504ee1a024a4c421082925161f08550927f242c23088b71147242c35088a2927b119427f84d6898b1504262493b921a2024403869d0a6e0f0249cc807069e0dc2498c79f0f561c7a497c5370c111f663eb87d9075924b634b868c925711c431889298c5226b431248bd814222f2493c833124b20d41e0417b83d2078a036c1f903c501ae036806b073505e60bd81790731248e0ac815d0aa1043e087888c92430c7c18e8398828305044a98142923f05640ae83bc917b06fc0d6811f034d229e2c4890c86070c0c17b8820914b32f465f856b194e323c64b48a392161e8c1bc48a1920a1594328864a8f9b324c65247cb98da320a215c42b18ad1f266218c568f6f310c62e47518ea21eda3e3cba517751e965bd8b8e8f3b2dec5ca448d891a2da21f7c3ef16891da65968b44894f0fbc59f4487965a2cfa225c44b0f9231ba225c42b0f8e3162215c42b0896121c2538c0a885710ac622444b8ed2112c4538bd08ed31da44528bbc8ed31b1c4518ba68d8f1b1c4508b908d8f1b1c3e58b7c8d8f12343d28b6a891b12142468b54890b0fbc2428b4088130f14009827508110fbe23583ef165d00c6007800d0786015c2ac803080df0f1404e807102ea01ba2c3c5cd02ce1f32189c5750fb20f6c2a285310d8d021e189808680ef0c4c03b43f587ea22f2205c3f51572102c3b48ad088d70fd4235858715751d3e3a7879c917322e43ce491d9a26348248bcd131a3d24566888d1e922733e4683491199f23412483cccf09dd23f66588cc291f732bc66148f99962330247bccaf198123d66458ca091e7323464f48f198c631e2477cc6518f523b62488c4e88272f1420948e9978e104a470cb9d1761235e5cd8bb091ab2e745d948d396e22e1a468cb731711002e0058b609183002c5af48bd957211aa1fac8bd07ea2a4245eca8d154911566b284548927358c22a448b9aca35a2241cd631ad1026e04d8b488893026c5a3400b8136002c5a543ff88922cc204dc8bd0906124c245809b07fe2be245ec449166922ee2248b3288ab359c22a46bf9ab21afa3cecd490f3920066a388008e9f34ac3a748b99a52) (q (ReplayFast.packedGroup 6 0x86e367821a92d315ec4b448bd87aa22f2575c7d312191026006840892971b544a54553831a154a139c31d04e51f8e38d87e294a72bac4824899813e294a31fc5e108b211bc22b45d387ae174c44c83a082531794094863f033501d61fd80748ed314743b44b37839619c40d24b358f4e12743ca4b338e3e036432c84d69663072c0e08a86965f1b6436b83ac965b230c4214b2b90f60cf2592c6a110e61b92530ca6112052c8e0d484e0964311a458fc6a1116e1cba58ecccb0951186e445861a94ff29fc486412f825e016602c888296370eb420685430bbe2c5a58cc0ad073129fe493853710051076480841d14fd2c5e298852a929710dc4a54499886e1262412c8330d5e209258ac1650e021ac44754b13921e0f541d0471988be1c624eec9dd121d1ece3d987d0916b22d443c4b1183962552587c1cb14152c36296862f0c1d28c60bb8a3095ab178c56a4a6f8aa60eb24dcc9031372181a330c9030cc214e44dc8a6e95f32be44864b0b860e0b722a9c18502c6177c2a94b09814602941cc4b078b461762582c8bb12212c0e130826312311236242848d052e288c59d4a2f9972261e55b8cc70ec1195626b898709b117d62e18a2e8adf15bc32a864f0be717d42f983ac85c30b841e040f195962b24078850711fd12d632587910f4e12d2131cc6704c631a24cdc7d90d261a32475c5a30d321a32130cc6918ce0984484426384c62422325c70d04d6242a25ac26b1215073e36981ce8747243c1ce8973074512ce25a84b306210f5e1eb88eb1209120648284811336192a580c6251352188a3c7caef075a1b5c3c74aff8bc211ec4da4a3d894211742f08a3c95fb048c092839895f7222c206885e95f314e443a8370937326e43024af782260ef257acb8b0fca2e4c5d44a9d920210a454e4af38f5227b655889ec933b346c3d447998f3226743c742cf859e242a578c90d115a2022577c7130e2e0eb251ec71708f6115a139c27303d2082c51e4aed921a22b4553474d975e1d345c58b9295d7068c4a1819a92cf1f5441dc92710510bc63e1883a849b2424126896705e11b8e37188fe95cb19745724ae9814a220a54ac70915292b9e1cc851111052b963d6842909a92b8e3d3879095c3028c4434adf973e18e45d0416d920206b40a2416982d205b448c488780fa221a049c093012a0e6256ecab11a012b6e0fd889495b302041584ad781060ac24b2c965053914ee486853b0ffd2b5646388a885630acc4b382b0926f242c15089370535285e3588a16935720ac4d5882495a724041ab804702851d963b283c084f7242c3d1827a95a31ac434647e38fc624b6366892c959f222c521c6d114852b364398364914322844824ac78396189a562c7d5118622a2450c66f11412b0e0a38ac18a76243255ec6ed130a2af255fc6a110e61bb44cf8abd86a60f0255dc90f02ee149252fc26701420c0452f4167969a2d3c0b3816f07792ae618580810559145e27f85169543050c0458144932723fc27a899309f103be3d6879281db03b4077891894ff240429c88750b1d27be01f8125028527a64868697080127861f083c0897b109425e84b913c20f024c7c90b131e1c9a471c905094a238c41f47eb921a1fac687891d154227a2483c49b0bdd1eee3f587bb14fe27ba476c7eb13d122ee3dd89068ec31eec3b0451d8a3a22ea3a8ca0d0ea112265068488891f28342474449941a23b21ffc51d08910ff628e83fe87df0ff428e83ee8137147404d442b87fa1474506842a8d8f14741fe86c688970ff428e8a0d0896320a253c3fd0a3a129a246c51d07fa1232242c51d07fa1212235c51d07fa11aa068c51d07fa0342469c00b11a5234600588d091731fac45c474f8fd61d3a287c7eb0a1d1ea63f587a8922729fc489491194fe2442254c7bb095113be3dd8cd109dd2ade53f8cf4956329fc67b47b98f7221e20fcc1f90559292e3298a4a825b04b40978398893312642bf8414929712642bf894a934b04dc09c83988c7721b4438891a8a3323fc0e684350a31165e48085970846170c4d246398c7618e41e04aaf861a1f0c48481fb0559038e318840681c323fc18580e301c201f402b8398955b095c18c8918955724040d681270285292e339857b0c9d1c4638787110759215e46288ab10ad26964d28590859f1e9c52542c7858e0b3c48c4aa9920a048c26f45079596141c5644a2b921632442b58a2a954f1f544938806954b24140988aa3837e068a550c05d1a352a7632e858e953724140e080970c852a661fe851d090a171c14b4a978f4e128c3c8425784ae096448c4a958f461e4220cc43108321052549cc53121231d463b8a9184ba316c547cc3d188d2a366388c7304ba30f43e44a878c4226e430f45e58bca240a542c63108e2188a541c30104ce0ab253ec87310d1230634c8370801714744608a8316762a0453e800a950711240054a8194462c9a53fccf10fda33ca28ecaed121a14ec57743fd87fa10b428e47bb99aa1eec6694a7d87fe026a4c0c981121529ee255847708ad29e604b812514ad29de0938a7586c60d324a4c4ad086e2522539c5c7165129c646e83a494df06cc502860694a70494529404f8ed6191a013c04f004e220a536cc5318b50bbe17782f9123129ae47f84ab08ee13ea4f2c905012e2792534c08308fa0ac2533c8c50fce) (ReplayFast.packedGroup 6 0x12743e1879691e71bfc3e18b3480bf078c02f83988fd72d8c5e4426f84de2f54479448d97aa1faa054cb630152123254ccb6301522a623ddcbd50f7523b65ea88ec8f9709bc3e548f584de23d2333c26f0ccd0fbe05483ee885702a45b1842a8d8f02a45b186c6894f02a425340d18152034214bcb63052d234e5b188d280172d8c0058b7117111afe5ea86be8e832f543a04bf384de321a5b7cb6316dd2db65b18b6c97e309bc6444bef8f6a25d25f6c85d10b2193a5f5c40712192fa621b875697cf14fc41a89c293c718bc4f14be58f4e2394252879097c700fc0184be1919a2d1a5efc7a7067d2f7647284a50c9d112e5b1826f0152314c2254bdb910205125ecc531137920e63f38838886310c420d4bd790ea219a184c30907c502de21383c0811f02dc047814a8217042c082888c97ab354c4678d5491a32d8c5b788d08e9b2e643a6498989ae262426d4b65876e233c5a3472992161bfc3d3872896c72d8c2f28b648deb319c37a8c6897a72b746864bd18cb21a025e7c57b10712f364868833101109b63d3872e80ff1f1c3a8406f80fe09b40374bcb920a0704584895484970e64288851f0495250615a8941056d0a8e2a8826b05452f2605485c71202059c078848c951724140e080a712a926ae0e08127035a025c1e881a686d70c9c1b589aa95130c044844485875a2bbc346446b815223fc55985070909076e23580a995122a2c0ed80a911fd067e1dd819e978f1e8c1fb83a4978b2adc62f4bbd92161ed4234864697771b3c36a83ac97732434439880885130a2415b47279216191c4e6872688d711ac068850715691b4e48587a3062d159e369856697672c64180826690cf219c4e488649763222c3e988648c7b199431e89108207248408149c3904e270c41449638cee258a5d7c1fb077e2ae241fc9050ca620fa5d4c08112dd2e9e2278ba9177d27e633789f892df0ab44b782ae945328a44244a2b9456261a5aac55103e60acc03c83bc941b1e9c5064b178a9220b2563c36d16a92836234872e889f28342274751941a1d42236ca0d08d923a650688e888272834209442b941a10aa225ca0d08952a964628b46945326ec421491d8a6e145a3f5cd090ec234343f5891d19fe23b467e82a180ba346a0b7c2a1053a07ac5144041808205bc0b64a1b8e7e2bc448143dd87560f723f7c90507a21fba030c6770a9211c4543405f80be01841564065856e0194156426785c6099c16e49ed8f6a10a426948f3988e318450d88ef191223cc64d88f719562c1465e8915163a27b44764a1b98c22a4a2abc90f0e12155a06fc8ff00b6037a50cc49b13f3194c32749f58fbe2c5a4eacbad0e9a1f9450d49a191fe016c07349438c2a1a2c56348a18f5e0bac17a87910e12242a31cc63912051fbe4828aa5128627e22caca19132e1fba170c9f505c21652411c82113aa208a117c5dd120a19bc45089a1045d0fb66338c6907da28ca5d2c8ab1589100e2fa853908052e8e04b88fe973b2ce44884b9b8cca072c0d145bb886e2cfa099c905026616ea5cac0170022147a538c6d10f4629c22f6c5ed0be20eb25c8cc67098231a22dfc5330c5e16fc2b04b8f92120dbc02d8246952b23743688a9496b7178c53348e1921e1f6c46e88e08c6722fc3198622941b2f2c3328bc88137283404d895b1685026e04d8b5a92b72d345a7895b167509be63f8c7d04de1c344854607920622b43034b8d921a14e43508b878ffe27541b84b698cde19dc5b48904890315ec2404b7d88fa24ea3cac9c90f2907be0f781e296f71b443e9888b10e621aa5bcc12b14ad024e04984089007243440189bf100d2dce04181fd0e960c2c1564b6b82be056c48c445788be115a5b4c0a711fd288e594876912022d5c5ac8a231676121a5b3c905014206b4345c9050d161852571c3f715c52d86464800896bf23142f188ad14a91a96352890496bb1fec5aac2d507812d4e46783b710412d4634a83f70d192d2e13583f105692d261a8896c8eaf10342d84625839606fc3124755997232ec3aa8ca30f991b063ab86c08873222c2fa85690b7900b621c802d11fd2d1e2a4888b10412d16137870912152d0621686e4967f19dc2294ab19a32143a470c70911c1258643a888b0ab524464828763128e068a470c8ab1221235647088d5173e2e845cb896117152a6e1e884e7073526f648688ad06e1251636c8860847f240c456823e847b135411e84d2922705dc54d437b86e20dec4024911921e19344de88428df723fc55981db01a11a8e6338c690df5085e10b820109f116264a8890d124e16244d388b7100a10f435183c1128a0a8231bc8150e3e249c40c8636917722ec48944ef89de244a244c4ef1221113e227848887ff0ffc5ad4a0d81362d72489cab112251d865588d0289231d8465b8cc8891f123c506849118a12cf62478c4c956f123c62547618ec22ada254cccd09512c660558b18893f02a424f88fe896302a425888fe8ccb19944814a7f833229fa58dc5a31635266e356899a91d706244754b2182ca055c36c8afa954f2a9c4864a4b8936292a0c0c5e503012c56180830d06162cd447f4b0d8f6a2c82502c189162925265868902920f241433989068acf159c4a441b3835a06cc50285948a33066428c4a57812a295a59cc1ad036628142c7485790ae243a306c60d1205)))) (q (q (ReplayFast.packedGroup 6 0xd1c1a18341068a0ce43e98121004a240c2ff88b708d20b44487885d10961b6436b8bcd163617844e7863f0c1a0f0450581cb0c26017c0d24607921a0d0c1a0834506721f4c09088b708d21e9c445867717ea16e40c681650d321b5c4758a1115c61e5c50488d911b6211c3df863710110cfe4828903116e11a44878abb02ee1a2c352826b09be199447f833f131224744dc45ff894a2f942ee86530cde2fb22edc4a5093a1a9447f42d18f4e2434168870d0e161c1c2ed890308d2242424f890f06820d1c1a18721081a2c6c1e185f3120a251c04b84b70346199457f45f391ca17744fc45db85a21c1c385890d11fe240c48485b986820ce41a28343111604842a4867717d22c6a168c2d11211080e332890308d22624269820316b914fe48184690f4e179431e85df0bc20eb457f42d1893e243c486834106720d141a38343111629d42a487d30a7e241416885b9014a025c1938665122205f440084b68b730b44486834306820d1419c87d30242127c01287a7111623fc33b890308d222dc5fa82db165e1e443cb885b11b2236c42387bf14122cfc5e68ac7086e196458d871f0b710c9e48188b708d21e9c3fd898909a6080c56389270d3e209c1938a0c8b731a6440442d18a7e2414486834706861f4c24f80250f4e179416880970c7a240c23488b70bbe17844c48b2f0f22236446d884701b2202435042d18bca14fc482890d06860d041a283390fa604842a4849f121e00943d3888b11fe19dc1d188a71206177c2f08b2f0f221e5c42d88d911b6211c3df8a0908a616e45e6843705a22c6c34c88eb1012090431b826b15750b4648683c1124e0b44348453f804a2f94337857b0db21b5c2f98bdd0ca6240a08dcb3b023500960128709121a14fc012454b8406135a29fc4051156237453344058bc6240a012c90f04f20092197c8b708090096012890880bf19945f54025804a243c02f890d06820d141a3834316920d9c2528903116e0c0416e8787093a128425188ff163614b434c82cf05220b7c1728891075e2462012c02512110b6e2bb854313e901b648783b700da051e25b839a822f267c4bf4025921e09e41a2834106720d0c090834714ea0cbc2a4805f121e0b6c08b890d120622dc3e9890511161c843d3853f096e21cc3508b8d0da20a4c5e68371004a088c052805709a2220c3d68b40804b00b40128ac111fe051c33b892b0b9a16ca29fc46909be25543b1839b0396199446786271312134c51d820313c50cbe1a38343121a017c48782db120622dc2348b670d4a1a2c47f8665131213fc280897e85f7109437742db921a15ec4728b7a822f243c13c81168237129c6004117921a0b6c2f2805f06820d141a38343073a0e6c08d81171212229c5a484a5120a1d8c48181af0352246435082fb05ba1e1c14882ce85b7243c13c89030bca0d041a1839d121211a42f2805f121a0d141a383430bba0c0426f876305ba1e9c2ef86650522134c16a841f07ed0b562348bee85271344441842d0f6a1a84372405f80be0a4c5a28b89121a09e442b429380be09e4487405f9712127c481832f00be23fc053890511be20fa02fc341111624345c48903116e0cbc46085ff015a300c149805f02e61c8448442938fb61aec4628b690a9211c43888a0912cd017e4868903116e017c0e681d312fd017e5c4832f11820b5428b85ff014202b4601805f0cca0284197890308d20ce41a3890d0fb60a4c56086168527127c3d3814280bf24343ed8903116e11a424f8341068a0d1c445860713122b0428084ff0a2e249c5e6884710e221b45d28293105620a42ed8a8903fa152c1dd888d00bd0b564868903116e11a41a38343111614fc553853705aa213435486530c360b6c4c585b898070d8c48448c186d224222ffc32f12062e2424f890511be194c2bd8644865f2e241a0890f180a02b419784b70e422422197c90308d2243445b8c05180e24bc5b480a711fe028424f834106860e6c601890d116e11a444587d30a9224ac19788cf1476189c30f83c10a2e11dc5058989081a21342ff88c0980f0d041a18aba980b240c24f890511ca20fa601c36912111c4642d857f0aee1c44454461790e6185a166ca21077a32cc1668cb4974b1c0c5d24c01852e29cc0544a8d98a624246248c5b15192ffe4bc83c097f71a841bc4b899712178c481461b920614dc29f861b0b6e072c16d8bfb03452ff633281a2954f24340cc81d10a6e2a9a5e6c90d0d3e2f32027c465009d2fee33286048b9b17342ea83c097132e242348902932b145c28c8435132a13ea5c4c90f17f6240c5fe8b89121e17941a0834304f22ffa5c4c279121a1f4c1a0834311161e9c2f2839b014e23fc050849f15762da42a488cf105228ec0308835124e145c21a8b8909b12ffe48783b707352ff61b4890897f724142ee890297f3198c5fbc659123527762f188c513b9050e32a84d9085a050a5efcbf7120906e648281a90372068a57fc4a3083e134a4c0c6310c5e2602523c4a115fd10be0bb85e5120624ac4a5854908d21ed45ef8a4706f20c4434a8757081a0eb421a842e97ef06a40dd81a297eb17845234bd58d320b3a508c85b0aee2b8a296c90503522842217c3c10a5a10ba5e4c56b191d2e2610285b29003147c390474190021d02479c8f313922dc63d386ff16692d8e1b38256966b) (q (ReplayFast.packedGroup 6 0x22dc1ba88090e3e174448688b7039615fc2bb86d10a92061c23085b3081a10d45a8860703fa25bc4ae4381921e240c23483bb121a1a8445b82d5161a2024135897707020364417890915b20ac447f8083093a1b8c4c487bf17ed113e43987d310cd037e06f86d1121a10ee4398bb086eb24044e7842a81bf037c5e4884511ba243c1eb83751202242425885810da21e8c261849d094223fc20680010d2a06742dc86e486eb240c3d186d10f2e0c344848bc910a2237448788db11b2222c2bb857f06ea1524484843b010612344864375881a2d441ba890c88570bec45b890c85f7052c56083708253241452981a5013e12da06fcbb716ea240c5e4885111ba243c1eb8d4511b623644828ca3121210ac1858613096212742508ab5089e071406f81290106214442288db11b21b443d185490b56103431486950d1e104417d89e2889f2ca41fe809b11a22dbc5ba8b8311aa2edc2098b8b172e240c3f28bad178211b42478a9f03b6288c5b68b7f15ea2efc2278b3d18a6317c4778a9317e223d46628d231676121c3f587a50f8e1d445468bf3121a3424651805d19f61eea309cca312062dd45db8bc911b2236c46e8d45121e0f5c428842b0f461b443cb89090616240c487888b0aee15242bf861312120c2c481890f0876020c246890c8c2710345a8890d06eb152416a8b0d091a09ac4bb83750106285c4678a87105219a438f448d85aa2c341358977056a0ac40fe8b5288572ca41fe809b11a22dbc5c188d508262e2c5cb87e5175a2f04236848f153e076c5118b6d16fe2bd45df844f167a314c62f88ef15262fc447a86d10f4633146848d2311fe2e94230849d0f4a260c3cb87c70f7e1d445468bf3193a32ac47e88a5163a13bc24689870c2610ac2bb840d0afe19dc2d6868f16a2293426383c10f7633f445b86370aad10ae47f85071566314c4848a9f1676103433b842b0d1e2d3c50783c117cb16745264bc98da2222c32f890c974b2a7c594890111fe2acc28380a897131d8468642eb8602083417541a78352069a5b3c177033d2d7633289b890bf1e9c42f8791152e128418849478942128c02f47eb953e2ca44a38297000a1faa5abc0010339152e2a584d28df71bec0ed89e5153d2d06482851109bd2cfe48280a109bd2bde62d89f885471fb415140e781ce23fa48ec5a312392a9e3d186d10f2129e637d81db14ae2a7a110c22114f10a8e53e890c80d301a41514a95978211b2544c5dd0ca619220fcc3b70732147c0fc4a7580ca012e0258af694cf2d5c5b64a1190c6275c42f4947953e2ca448082970152283c396427f84fe251a169c07905a60aba502c587169d259e58d846188c2259a4fccc7117e527d6023816c93df12c454a443f887e249a4f5c487052d09be55b844f04dd273e02480470dc926a62508ae292cf178453d443b8bc210ea12ac1f11129082612a8208928f01f4156491d90ca26dc43448ed90e61f4c32f89b710c915862a088350a6e18bc2b048c1852e2e0245fc2970f4922ae2a8807a90bb312462d4555881a155242bc7a500fd21366388bf3192d097e633825f18d1212e4558bfa907f1a845dc4801886a16ca3fdc927104d1f2e5a68b4f02ce0f7c2e6479b956a2acc2768b3e8eab2414240c66f09011c464f7890080f70adc15981f100f51aa65df844e8d3f07d415640f981f224620f1c1f503c5197e3e98a7c8c7721c431d871f117e20a2327c91515ba27ac476461b884a1b9a30bcd15106e345a309cc99194e1d545e48cb88aaf1a8443985568c0f243445b897e8bff20041cc45f3915e2d6a2dcc03d00610bae13c82eb01420b722dac90d0d4221cc45b8370885710ac22587cb0b23097461e4117822e24322abc5371015150e3e487ca8a7f1a54568452b8cee24aa292c4370622118453d434f8cbe21e218ac34f062a209a291c5df0bc20eb2226c8dd0aad110e368886a880b240c45b879a868f2e7c31a8ba0868b26a42da433f8a8614aa19cc443078210d42914327920a029c4fd42d184f21492167c6a10c8d03b6472866f0c9d0096012890101da197448140ed804a2404481846901da2432149c1cb14a503b6149890281cf03b40734293916e080e29c89b8819b24042e184230b210096486802511561c2446e840514cd009648680250e161c1c06684a300bd033601287070e161c3416887a7121a240c23480cd121224144878341068e0d0c39085b911fe2c6c1e1819d096e24443328afe819b240c01287070e1611342f94025804a242202fcb1b1205009601289030bfe241448688b705a2243c1a283470686152402f849d0942128c47f8b1b00021a6436b88eb059e283450281fd12ee0c2c1358a17056a233c0418b31033614a407084b7019a21cc149405f921a0d1c1a183410fa6009448185ff120a22dc23482d10f4e0cfc30388ff00be1e4446c88db108e080c2f2863d0a7e137c34c861b1311080e486834706860d041a283390fa6240c45b80250f4e017c3c88847179a216c16885ff121e0cfc30388ff02422414445820302fa0c9c33286150396114c01682930c2d0c9e486834706860d041a2833914ea1f4c48188b7004a1e9c3c88847179a15242ff890508d2222c4dc83270c262d72101c91109be080a30dc0d91011185e40084b68c272b0429c81ad15a6267a29fc9050bca137c29f405f921a) (ReplayFast.packedGroup 6 0x240c45b8b0d0c1a1cd63a98abe8e67240c11789090c6f084c13984b68bdf21cc53a84b1095a12ac26f85a30c6d081e3d189c911b6236448286a110e6240447988ff0df2081c24f80a30f2a2424481822f161a11a43988695130e2bfc392866504e617ba103c87311b2236c4e487a30df2240447988ff13461e8c4e486a110e6222c4aa81cb12062c342348a3d05b6106c42885810afe1214488873b0e721994543853d050a109410386ee8df31a842f28903116e2c34234860d050a109437786f9040e196433f441b92060b6c51e8b0d10e6219c3ee85a3128e1fac20d87330e6a2d4a483c0d1156a194c4834b5d81a2121a5accc75152d192613c864896a70a1429e8a869547241408f8aa28fd71e9c51e87ea960f037c481888b10e62d4c2bf86d1147a2c1a5a9c6d1142119261db839a86870d0c3244aa7987a2b0a37ac26b07e20aca12fcb3b165224044fc8ac30dea097c5534b51995a32f20b5cb4d02d62d3a561c7b70b0a314c3e44aa78f961b1c03f44818bba1202369c7a30da6217e4c8872a8c93217c3248902940b28145a6485f81be24141ea83d71116217a52acd15106e345a463c8c714a9266e5a685cd169d23a61e08285092905be48582f502dd040e0be80130205024e0098015012516ae0ab85aa831305940c4899a891f23a424744138826123a224c8e908911afe209844889171afc24544838d7e120a47acbf111e92a6e5f88c9c952f2fc464d43ff87fe2dba04dc09b16dd11b65e1846c95132d645b6424b841a2eca0b9c173049529fe54d890e94c72cbc53149ab95122412425c84b121512ce25989048bb712c42ed491382ee26aa0cfc19f121d0106020890091d7244c482470f83a229fa34ac16511d518f634a890488c31c2c230448d891a241216dc5df05b516e622e8bf485ab02542dc422f85aa242a10dc5e50c79041e117890480eb1c3c10d40639582041a026c063009a01d2109c12504252a4e37986f113fd09be5e08bbf08da09ba20dc43308350cbe1978902951b2ed4354499591fe07344ca44b38bba12ca53ec90d10e61a841b84a758f46296e3e18794948f23fc23e88cd149213dc49d8927138620ac2a086af0a2d28c625084a30759288e54384f10a8e07841d64a0d881a069423d8b30916b1ed443b88b493df0a5c3ce49dd8f4a1f2c14b49b795fa06724d4c8b71419268e48281c102ee25524c3ca47163522d633188b481cb237436887c301c925de06f89770fa6243247ec90507aa23f24bbc8cd168e1cf44868b0d120524763e18a590f29217e3688aa7152e217c250840d062214fa47ec177151523b646686b10fd22d1a468c20b03c51fae59783ad09461e5a3cac7950f2d1f1e466847d0cee152454347bb934612a22c1c58314211d465118b6c8b0b31cc5f9458390e6160c2c28bbb12391a5624d867115110bae1ea82ea81bf037c48186498bba194c25280ed8af603b231bc58110cd184e53a82b686eb2ad406840df9206037c1ba44c38a2e125c26c442f912a0adc534830d0d650cce21a84fa8663020c55740f5959603d4564432b8da223743ed8a7c82470c2c13f41178db21b5c58d40df81be240c19581170246130c4844123920a045c0bb80df06660cac1db89031202222c19881c102461b441eb865f1219048e293895513de02942908123085d0cc636887a3120a045c06f832b120623fc53883a507ae2aec135833089870edc13c890507aa28c452d828f05aa2432217c88d1582243443986a10fa60dc2198c2d51219045e06f8117120624243da84c31219045e47f8909120a045c1ea827901be0cc419583b71206222c1b7830114b60ab42a4867701062a1c46286f7073e0e6c147842e822f045c48445ef95fa24422d5c185135114960a28ac316b9045e481811711fe037c3d1890d098711a41db82d5163e09ac4bb8ada842702945f141179212037c26182131392240c230832b11160dbc08b826b0b55045e46e89c908c20edc482839f0736229c2f281170a4916ae3d1890d10e61a843e988b712ea0dc42fe8525921a1a8421d82db177215fc206881b16a1084e48182128987240c1eb821388c21e8c1d28b2f0bbe0b6c48640df81be222c36888ed1219045e2a487e90cee1184292875681f3243445b811681bf240c4808213120a037c07c84c30bca2cfc2c086d108762432261c9011206037c109890501f2130c48281ad01421a2c2c086d108762432261c9031202037c109890501f20dd436881ad0142130c0e581a50b0210ec48644c38a9224141ba87b5121a130c5868631047218a2261c6d1121a181c4cf82eb121103e61ea837481ef2b2407b80f8891b123432444b38ca62a24246c9b70bdd077e1d681df0ead0e06495894d07810dd648788af13b9084e4458213089e2432109c0df1206084c46c88db0f1a211442883748427222c368865f121907b610981ed0b650dd623487b5121a1a8445b8b0d101220bc06c898909b2196421287670c0d04ce1f083ec81bf037c4728aa709662f3a06fc88b091a240c5e488dd121e0f5c48280df02ee160446c88db108a21441ba81bf14a604cc2588469034619944c487a309a610941c0448d889e24321c0c90d0c0e09145864375920a243c0bb89010b020eec36887a31206222c1c081ad1226137c52988ff09621e5c18687bf0b021b443d1890d0d42))) (q (q (ReplayFast.packedGroup 6 0xffe1ff8b4d01360ff45948b2712b22d3a33ac67512151ce639c890c8c77275c31d405980220162463c7a31195186e38a88c68aaf22dc2ab45eb8bd6237a0c6c18d0c35296e583890c940f1f5c53d49ad824e296a322c64512090be610789ac836f0be40db4819903224323e0ca0712191926324890e8e0317743e044818902241229fc7010a7d1a0e48786830735024603980908bef1c742fb472184fa1c825bcc22316f1040e0078102976724140bb81b8965b2cb44874bb1803a00640b3401f8046007c0b34ba58e3a26d2437c88510dd050e26b866502851b4e369890a97331f6c57a4b8d92a625fa0a0c141120127ae48687d5115a254237bc8cf0ded226e2f288cf11360e6a08dc11b13d524d612d893496df24ec1e049359212093c49a82508a6b21d429a48df91be292a2fec5fd0bf2262230dc9010ada21ec30d48638e7e0a6227cc8ff0a2e0f0423984f88c1b240c456860c86db0db4481461b8a5e2a720f7c1e703dd0db6231836c89830f04260861a896712cc48246f18de2218a5b6c463124d2da6160829c96a701c4570498192020d5c4c04b0b920a12dc58489fa960f14e4456880695ef005c008851f07760ab257ac8730bb12b46093857d12092b1e1908323072e2d024f5cb3b12022c9c2e389ea92cb1f4c4b24a7b8d2e2b422fbc5f714f52b163d689828a9f243c2f188c50a9d2afe44587e714852ae655c8902857b0af40f88a6482df248c0b74abd80522d7a55cc3d10b95024e03e8092952722b438a8ac493b319c4543486187762ae225fc6a110e612fa2c5c3d70b161bc64ec886088bf243c1db8921073d104622f86f10821182e481860b15262b1a390c3210e41134e33281ad09a5296e2c089659116219a017c905035a00ba096c3990ab2016609680588537242c4b2829a93ab2dfc5cc89d481df1b4407742b3803e006403c85510565080e481865d040528ce23487a709ad27b62b88bd68513127452d4287850e0a22048c2c100f203ac048483f907e2432173c42910fe166204cc2e701311bbe3da86ee85470c6c151493f92161c2c49f4991921e00a446e864c82cf059c2e3890081cb1eb438a80e491d3154449b4883918a11c4315485f86ae29da379cbbb0d2a0eb223fc85f1219117e4ff86f308210ed622f89ec84cb099451942858f461bfc23f828513221a6c4744305860a0ed41e64095812a220a554c66711ed1f8602d87e08ceb19d4120485f916e217a202c469080914d64868927100e2f3429a42e185c2201a42fc90d10fe2e323fec8af0ff913d627a83d3087d09be224826e850b11fc142885e948f10641d64a3b85920ba431049f5876624624e6c02d049919d64e6870b07ee073c33a443f905e20c421f49db87660c224e5c02d00b613c2342c8b70d0927163d181cf0f2d26b61ab81208ffb1ff44ed864c8c8b194c25286448c7b034431e8ab4905720ac4d6882690a315ec42844d5884a140426a44b3893612ca4d8c2fd16d5265e4e58bbc932b31d447a498780fe1f94481498193ea2402372c6a10dc90dd61ba8486919719940d6846915fd221e30f88870c4d224e01288cb1126113c486497b886e0fda4bbc097146d232e465857f0aee0fda443c237110d259e1f683df1721241e0e58b6912a923ce5bf8af491d3260447448e39212314c12e8af69197238c48647c18cde15ec42b40098f82232c33c800891c7037c4704887905228ec4d883c090fb199430a448b88e218a222ac48b08a9215e3298bdc90a3241c482429798b60a5c42b8c489083127c332898881ef03dc565431783fa1cf415b424184822af418b44a9997212a240cc87d105e202206fc02501bd026604c8b0a8fff20642d947eb967a317a099c133172106de0db83dc868714f431783428eef147c44345ff89ce17fa3a9c08312dd1cee3a989c48e731c7c48d887d10091cd63ec892d07591cce2f283a08df306241e0418183020f02377c4650ea61cba362c08305691a161d687d906e314c41b8436b80c20dac1e0467f95420ef22bcca090d6215e22f7c5370d09124e2a48a3a8907120c24945cb920a17ac32988e28b9323fc5f387c3138626544bc8926883723fc3e18a4681bf2c1c47280de868718a44cb89b2842f2bd435441818b92172c48d40df960e037c4bb81810686085c48089050eee1e242f287330fd5085e2f288730f1a1dfc3bb878911fe11f448188b70d422c343068285084a085c3774343883606044bb834312022cfc2c0887311161b4436288650fda192220dc181160e037c1a1841b12010e764bd839c88371ed4439878d0f12236446d86f9083623fc3da86a110e6240c45b8b0d08d2260c14285371372196433f88410ffd106e3c487b5120a1a8443980a712aa106c48280a7120608bc13882e3040e242220dc72512062c3451e89870ea62afc2d1892d0a7a1cec39c8b30840f08345854181920a1a844398b07111625dc06f8343120227243d18207035a240c0c080df0bde0d0c06f8977160e27241038901120a222c3998905035a23ac04b864312d2072c20d45ef91e623fa0c0c99f030223744e482070f46240444585ef0bca1faa2f7c905035a025c4398911155225a409288670fda14820c0c8ff14ea17bc23084b1095a17942d1873510ce119c2c08b3705b6259c0c084850d560f0239ac903116e1cbc49787348fd7) (ReplayFast.packedGroup 6 0x19dc0bb84b312050226185808103ea2bda025c1db090d00d6484803501122ca41fe8901013205fc57e8125032a047c481817916761d442c08b4301a2076c5338ab5153e19b406a804b04ea031c5f4404b9116007c5d881f701ae00043e18a3d08fa012c21b8b1b1219035e1db830b16aa0194485816701fe224a06ac1db153e19b40688ab50cee0004481817f01ae00b449980d503f21f0c51e847d09fa132c53182db1219035e5a6801f03ee2e5406b80d105322ad206bc3b70616036a04cc035120624142be85e50c8a2412025c6770c2213f42658a62806b240c34d80d1156a179402582b90096242434d863d03b62a7c0688ab5111624042f281ad012e00d4183822113be04044fa8001171e19b4485846108d203b44a5840d034a0a0c1d680d70c2225242718098806b1a6c0ed8a9f01a22ad459483fd120200d41858908806b00d40e881d501de06b404b8b37055d03be0bc86fb16760ab201ac69b0cda05fc0be890903b62a7c0688ab51116240413d86db0ab21eb4142850109c613942658517006a2fac0778797067a28f437d8713108a184453142858d3605fc0be890904f61eb441e86db0cda012c4458285084a137422e828311ca160c48642858d36034455a86db0f5a00d44a582848573241424d848c855b266c5da428396520ff448081790df62cec50e8bb484f71a6c33681db153e025c48081ad02fe05f4025890901a22ad42f280ed034a035c14140358d36034455a81db153e24040d68097166e18f401a80d7055e185201ac90903f60edc34d817f02fa1eb436d866d01a22ad4445890103f20ab44b783c3096a192c48588e50f2e16e423480350df613b413d840d0c220eb206dc6130491012e480869b1212076c54f84cd0ca624140688ab50cca025c0d280dd01ae05e459483fd0df62cec5a18a67141e287404c801f1762036c0bf817d099e263414186db00960edc15c404b92162dc41db81fb006a012c15688930e1a1cfc39542b983f60ae2142c0d1156a2cd451e871314c22432141c0d1156a240453c810103f2252c0008a3d1636243204cc17f02fa18f40ed8a9f01a22ad411089df03f20a0c04c847d050a242a31ec3d712be18f2369c3b707e2225234dc75102f219bc157464591ca1912169c4a513550abe2bd85e510ae240a089c7bf13fd012e00f8bb1169a240c1db890903f6092415c82ad055e012c485864b02260b4c3e5869b0da523ce5fa890a90a3242c1fb822e81bf0fdc06f401d80460074474890a9067243434e8833134d16f60b085bc8d5b1a5c4d345af943a266c49386ad1055167e2d7859f16762d3c5da4179920a2edc4f986a88203179425b8101120624144288750820312dc0bc8a8c81ff03fc08082b682f305e44794bb59686299a236ca9508da27cc5da49a7934e2432601c90b07e224da23dc08308ee11ec47f830b12dd19b6068849d15690b461e782d08b8319b42e04c018e1a09e41d242098046007410448c382ee2a8a217c895085e23fa381c8c30e0622a2364c5170d912fee3f687d515752e1e5c3890c9657243c1e7817905a11aae2148b2a891b2414338848c8d271aac349848497ef2e5c5d64bf5921e0edc135839e8993132427e4bf38da22bd22dfc53d0b7d2fc648781770771116e47f867708b52fbe5a68b4f0ba2175c48d48298fa6222c4144bed85fa0aec4a045c59202057402285c497d7239407745f788ba17da58bc88b162d2fa6449890a97c729245eec92710552f5e368865e87070e0c284843e89eb13d447f42098aa207ac10449cd90e6110a1e9c3df07a6096c4e64bcf8f421e5210cc219121d2f3648783b70d052f264878abb12e61a0a5e1c90d0fa6249c1e0869d177105ee0fa817a886310c44bf48499092243a5c7c90903ee2e3a2c7c58f12012da60e981cd12fd18ae1e089e308ea18aa1dcc90f07721a0a357c3ad039e1aba4d3c809134e20124e8c79313a21e42527c5390b311bc636888730de126be4d788fe9163243427f8501149e22c44bf4acd91162f9a49ac909041a24d22aec7b50ab92a7643f85391539163e214858e954b107c59244158db210524eccacd1219158e0fe81fb154901ce485807316d105be0b78144867f158c19f489b8fca01fa3a4c83717710ae61358551057108661db8748825704ac10c84d0846f189c11b861e8fd318a444d86208b6f24042148a408a7f170c21985b6860b070c1b38304816f240405b87b2852727641498a86853317940bb8962827f1fa429f40b38396071450540af816602bc14c403d813e00f402c413d827e04f41b089da978315a4445886693e705dc479c90316ea23ca3d9c9010ad217d44f9475d8eba1eca170c901121a14e443a8bbd0ada0b82504c1cb0cde1852416c8cf0a922a1a35cc7ab0f3e27fa357caef140d165635c8475119a15242ca8a090782249c357882c83e70edc13581f2879b243c25b839c861f0c3c1e646eb937e1baa090c83d02412efe41989e28dcb1e8c3724bbd921a14e443a8938836721d40d94b2d920a2bf426f49bb91fe072c23e84f09093230c59689bb10910e76487839d07412c1e0fd830b05712a662b4896494f702d405c82989047233c1db882293eb09c404c49d7875e27d203dc3bb00f5046e0ed811a81532a64054890092b3240401f8aa091bf23fc24e87c30dc5232e33286530ec5)) (q (ReplayFast.packedGroup 6 0x1ad22c6c8c113dd07fe1d483a083cb07fc0f2858c8d6b164435a458f920214e42c74371921a22dc38583f70b460dc2173c53905cd1bb651e86ec8eab243c1db831b11211d460cc81d103aa12ca253c5f3094d19fe38488a8894f2cec5598a9f0a0e129c33f42e386361fec486420784e20b8c10345d796b22a442eb4451884e1142395c8e3154d014e0ae805300cd1c4e1d783a9073d1bee1348b7713a9190e01686428ddb0eb457786b112591b6e45388b7115a23ca36ac17f13491b4e62487b68d9f07943744671839619c40cd46cd97fa0db235ec8c50d791b1e386870907350d3e43f88d911661eac1a746c591b622245b046b78aca22fc0788a04867b229c19e45718ae22b44480467f91fe2acc44b867e87db0fb448445998d5216620f3c1db03ce2ca21dfc1fb077e0c2c5d445f3967617ca35ac5d70d53314c62d469f807a0e62223c8ff00ae111a34dc6650ca21d8a349c1cb0ce6066a2aec1cf0aba0eb2347c139004d19fe4608a730abd063e2f28177031e240a336c5391219163e480887f0b1d196e27d89af0d89076e0ed8a671512256c025464b8c96240a112cac1044a0502325c7e5174d191645388ad07410b2e5338a8101a1022e4c0808b15a50b1648f82c505962daa321c05b0b61048e1db81fb024518f63f089ca87d30fa43ad8759078118e6225801f12cd18d632e85b68c3f1084520444580b6111230ac6a10f461bb2309c90f04d61b4c1d5889088af128422b4611920611a445b820281a303445338a8912b62d722f9c4d916862a240f38b2916b9179e48586a1116e265c11741a791a6069a26ec5750afa235413484dc87a70f4c48444318daa10c21f7c4d907dd175e63b8a968b3f31dc54d459998ee23d201acb3d0069164659e8c608b0f2adc01a458597561aa21ffc3ff1705160e1ff8b8480170ffc005409b81362e0a2bec09b170915d604d800a815302a43ce456581521e922afc0a91701076e0ed87688a3b076c28e40d181a21da2275c1d109d507e64a081f888871a4c1d6433f8bce110a157c523067d04f61ea82ae81b71fc406d411d823a04f2202c40512050b3e167890a8573087c15c43118e120c42168c2d1121d1556322890485a70b4c482453391862412187c1c9061d14be0e289ba807b084401e4521877620b2179c97712090826514890e82cf059c487409185e602420c6c1f1041104fe367813e830b06140c642ad83320ab227ec5650bea293a276c6cd0e26281a275c5f50a661662274c7d50a9d13963cf86b689c7237436887ad00520e920d3c8d5034d08860d6822089bb2a5420941a7834e104a26cc0d10a3909a65c587e517ed05ee134817a887310d421c44d58fce2c82267c6c7130d13363d684a513a1132e486887313790a0638482808707196c34042e987061c7a167c8b7059d0b2616482e90c51131e485826b11d107ae48081eb06ae19fa141c283121d051e0a3890e8967243445687d513d60f044df870e847b10a411e449b85ae0902246c64b168a243a243c4b1094a066a242c90f04f22c4a19fc3ad0a5e0cfa007c017001e004c48784e71655114e2c28c530f91113618580c6888715d450c43e791fe1f0c22d412d873200fc09643958f7a2f3a1bcc7d30d690d6e41783e6867b22b41ce431191ba17ca17fc80f0ffd0ae61ec8a5e856b294426c42b38cca194432142af860e029c13882dc855b075431c429b91ba2afa142c395070a0a6a141c31b077109ee6298909006a23c42c88ab684df242c137802480b3144401dc399107a00ec02c426f8e7e0de20fbc90903ea07da110c1270d15087625b83d1113d07e615a88950106233c30f41f7843a091a0f3cb3b0b8e2ed20d3c9d515290656439869705fd063e226890e82cf0e844be855e824b06f40d340398f5a00e208dc7011205040645388ad074503fe35087a30f820902077c11b0f4903ae1dd80ea81db0dcc4ed40eb84d622aa074c57b111621aa06ec90d0f6a1a8449e84d505ae0f02008c0170022243c18e852081b715dc46e844281af2f6448640d58af623945bd40998d621212048c1af07920d6c1ee407984d60e6425b8b52806b23bc6298c5e800b001455980d10ea205e447f8673055d00160028ab501a21d440bc866f055d00765ba89d4802b242c0f3801c800b0014006801502010016002800f002e0402002c5e5000a0f5c4af8754800b240c2f2803501322e2c33b8b2907fa026c00589010fca24ac46b80050bca126c32980ec800b24145db81790ea22dd406881db05061bec5c18a9f16762e5c0d6809716862eb45338b4d169e266c2eb858701aa16042cf81a501ba24245a7859d0b0217944b1867712562d342c380791336076c54f84c70a9219b406b8d230aee15fc07482d514ae088461e86db0f5a036c0488cc50afe266c002801f17620b34684847709d6103418886b70f2e16bc6a287070c9633f4648890b19460acc137816714ce27ca048c6290c6a0244485846107ee1034188868e81d319dc1cc80c7000220b423b855481ab222c06a40db8cee1524467882d110e11dc18840d780f22de406388cf10aa221a06ac0970bca258c484830b01d601e433b85490b761e6c229802d09d2138c07486290c3e20b40c78635119202444858461018e295c5bc86db01aa21dc208875d13fd03561888864818f0e6428f869e8133) (ReplayFast.packedGroup 6 0x15ac648829d02620f4418d82b90646059c5298d09198a14445a083b3075e072c0e281bb03422dd45938ab30362026c0688b0304d22dfc4788a95042e199c3ac8c4711f2316c58289f9122a325c5a8823117a6346c2728d191a1633fc5178ca7194613b452c8110853b2434368823280e31b44486811300e20c841194071825e2424089890b04d61c04482829d064601c40b3429d921a1b441194111919e20cc3e1847d055213dc1fc893b126e0f0439f85090a160dec39c407192160bd4288869f022201c4153829c825f1c0448286d1121a044c0bf812f013e139c119412f921a1b44089812f064208ca097c701120a2424486817d02fe1794368887502261fb44198095096e08cc1a48059025e012433b892b0f6508ce2b4843a846315ac58e84a9198a329c46182ab0221044e48688750fa61c04482811302ee1fbc5e04113812a154c08987e7118a178c486853910ea296c46e8abd095a1b642b9841910d623d457641138e02241408983d1121a1f4c43a8bc08227242c380890504d6025448687d304620e8c1cd8101119e222c4798a53121a1f4c43a8539100e20bc5de867d0aa60d3c4f48a5906f207140e584770bc208cc089862486f3159c1d64231921a21d429c87d312161c044828095121219f42a9826b0bca05f40bf8231121a1f4c46788751066179404a837900c202521bcc6770a9210e41c042318256230c1cf88a713d21004368834f1006296439f882f1062203447980e7013e17fc1bc856d08ee222449384270c5a24a4205866b0b3e08c449887bf0f2d222631886c588b2102a073c34f0da221d433e88ef124e109c073862d08ee1b2a33ec67d0f8a1b12365c6cb125120361a786d110ea22244068811150a249c21380e708ee188c316c62d082224c437348f590222a12479c13113d923be318892b0d971b2c59b48e981522e9a471c2fd056d235e1e483ab07410c260e3830891ab242c1f882ef053d234e37f8a7485930ff426c8b2713ca2aca119c23305922dba081c4710205230e0ba8a5e846718c411948b98e7e08ea454c219047e150669187a881cf154c597856d01cd0fe62a083f90bca0a4a441c32100b1143e68d850e8a8f12c452c8b370a8e2a1a381c90507aa2cfa2cfc66b0cfa246a272c50f047d0b862108b3884a733fc68d8d0b156208fe32888a8822b2f4c02e88b881cf296452340958e0223fc4f28901012a11fa060c8af0fce17b438140bf8fd6311c2cf8c5b160a27e448a84e51105025638088ff13ca24140e28097018204c41e881a513f619942f280950fce24344808539115a2d7c11f871d0e360b8204ac0c10e02241447f80971216071429483d113f605fc09881a5121220f447f805b06d206c41e88131038a025c4d080ed061602fc04a8ae709ce07d41a683c704a6045407340c18e0223fc48281c5012e24244d080c111fe1c0448687d313ca240444589ec818303040d24877890628bc43b855891772c7451788bb171222e648a88969153156424143ef81a22a041f7464f91ee27f4582864e912f19cc68d8897090521de43b87a8910719cc58e8883090522964ce8558912f1ea42ac488395e6156243bcd1b0eb733fc3ad4491997212423b0c7611a1d1dde56e89168eb72b74687474f995a32fa3a0ccab11f515d62ba88d68017002c46b47138aea2352348c00b11a919ce6a288b88ca335143a745599a8a1d0212fc25f121104ae2ac812a89771a4425d42e38fda0b8a04cc099075913f632884fc80d701ac48744eb801a1dda0eac1d509d5186e2f1861a878f09ac38942e78cba0b9a19fc4a1174904ee339833e823b04ec08e41b7878e06da253c4a711fd1a3e111868e88af1c2c22b40a98abe02a20bdc20b02f500f6006803c8eb31d64484455f83b6157a1f7c3ef14cd0b5e16b836486eb199c47c413586ea22fa04ac05b026a088c04a44bb8eb6201a25cc4bb09720652095c17b0d3d03fe135848d01fe242a01dc87302fa05fc01d87210fa61cfc4c28927134d015602a812a90cb06a41f8444580fa11120dac90102b606d417d486393c6220a42bc73f0bfd126e486893f12161a8445b87a310e6168c1b8849a90ab085c5ba8b7e836f0d540db482d891a08ba2f4c5e917751ffe1ea82668ff71efc3cf879289cb328c27247f1861a0c0406546a98fd2006c5c881330702131416088cf15ad099e180820d04cd139645284e51955167e65188fb11ee32ac2b58c8f0d69146e445849289cb1aa42cf43ed9596146c564410b863e042a029c25b00a60ef2163cbdb05f505be4858901008e05ba03dc07b058e0b12156c7bf09c9008e5d082ad173d0086011802107d91fa60c981991721006e0e981d51721006600c801b07d911b604187e0846708cc304401d8afa007423647e184d61544158448b8c62122a327cb1d1a8a193a1adc88510da0d6a14ac5610781037e14a80de8f9329a449d41e183c225123e0c831105e28e23d2c3b1074d1b3e57787a48403080436747bd8fda1f6c341473b916e1a8416b87a30dfe266439d83648f6f11c43f44103947213da035c06b02051e9631f83ac8f3b27bc325445388a6325a165cb4305951e6e0cc81d112a1133647284cc8a6b24343e985348ed3233c322475d93f2167a342c90d0d421a123adc9a7114e218a266c6d10999186e456861a8eb31fac2eb46b5988e))))) (q (q (q (ReplayFast.packedGroup 6 0xecc08f838f17be0df40b785e314a6072c04a892b121a242446e84b1013e02743f38b99036e22b44bf88730cfa0ebc135851103ea04842ff835109c21cfc1f882fd134e08044c2865b0a1a24c2001c701120a001c0508cc51216242404f8bb7059201c4594890113ca2acc068857d035a14cc1348a9509ba000c684826b0ad6324404a8b75121a33ec5bf805d042e00d43338059076632443808bb7059201c4594890113ca2acc068857d120a06b42998269152a13744858b7516fe085c01a8667000e243402e8cfb078e02846628909000634242b5811f012a314c3ac803b0e0224140388007121a01740018d0919f602846628c91176e0b24594890113ca2acc068857d035a14cc1348a9509ba242c5ba8b7f042e00d4333856b18a61d6447c8b05122a025448488cf013a17940be812b187a01846238c5b0cee25345c8808e80772f7c1d183ab160600ec3e38ca280b3051c1cd817b0bca30f443987d3188e1ad441988f9160a24546298c5b00b2325c4fc80190fd219dc0dd405996a22c745e98d1b09ca34646858cff017628ba01dc8f9160a24540688b7f042e193c4fe8d23163a0be45e98c3d1a36311c2728c5b1a3227e46858c9719fe02ec517400792161c04482890900e224044f281ad0a6609ac08f8095035600bc0d08b37038e17940be817f125604ac003838f0fce24344568b5f016a25fc0db8059024200ec0fa83510eea1db41f887c8816b23745f9400799221c045db82c900e22ca448089e5156603442be8905035a14cc1348a9509ba068400280350cce242c2b5817f121205f40958c3d0d6a23e462388c3198a02542f2811f166e24ac01781c70356000c684826b078e243402e8007121a01740018d0919221c045db82c900e22ca448089e5156603442be8905035a14cc1348a9509ba068400280350cce242c2b5817f121205f40958c3d0d6a23e44618cc519f62c1448a8c47012a179408f8b371256233c4a68b9118a6316c047400791220eac5818c53000e348c3d6803a8163138414588e2811f27e464b8b5101762c74035ca2f17a6094a003cc5b13f2325c5a880bb1175000e3808905121a1f4c00183d707a22fca001c701120a0edc484836f03f601c414e890d0db6044443980070006241448687d3076e242c1358901035a047c0868335106e023c50d8337017202d453d829f07560e245ef83f080071c040388901120a06b429985e3012a000c4858701120a01c448081ad0a66178c13580950aa229a435d40078e0224141db8071120206b4299890d0db6242c13580950736179400189090e022414038836f03f60a7448686db0fa6240408f88730f3606b4485826b076e04441e3809d00d60e6c0c88bf5075602c44b38cfb014233146488bb705922ca44f28ab301a215f42998269152a137442a80350cce15ac1188c3d0d6a23e45828c47012a19f404f805d0a9207bc0038c5318b627e464b8b5101762c74517877719fe1d8468d823f0f52348c2ff873f101206d449889ce83df0254485826b121207ec3808071120224140d68533076e047c1b7829d121a1f4c36d8111078e0274035839b03222fd41d580b10aa229a4439879b12ce33ec0508cc519222edc1648b2913ca2acc068857d04d22a5426e8855006a199c2b58231187a1ad447c8b05188e179404f814700ba12c43198c5318b627e464b8b51163a1ddc05d8a2f19fe1d8468d823f0f52348c090883d0bfe13840f7873f07ca0bf41de881910120adc0fb83df124e18f44c287ab0b3d000e00182a78a5625fa05dcca70f8e328a058c90102b2043419a808f0e920cdc05d80b501621cfc0eb88d4853b24240fd836f12161c0448283b704d601c4480811f13ca02540d5802f039606fc0e382a707ae0f441e4890d0fa61b6c5eb881d103e2a1c041847114d22abc4bf829d144d0a9e380890500e224044858909076e09ac0d6811f012a06842f2817d02fe230c575867d121a1b6c15383eb075606dc44888c511ba0cac5af886f1026207c38d8803128614c44ff8a5905590a9e380890500e2240448481ad034200bc0df85e5121602540e5892b121a1b6c4bf8003038e047c0d581fb06de0edc13582a714ca15441f8810d066e0cd2153c701120a01c44808909035a068401781bf0bca242c0be8095039624ac48686db12fe000c08f88730cfa09ac1db8aeb0462071c0d581fb06de279414e855114d21b2c27989f713ce0d6c35c86e6853b24340868335106e1d2419b88030d2e0fc42988a6914b224ea119c511033908c6482811f025605ec01e809d033905be485826b120206b408f809102de08ac1ac8c0283cb151c49d41bb92560e041e088cd07c211b4262407180e211fa0d8c7c316f904be23e88cd07f1044e335868080e31c04038890502ee1fbc073890c80e30a6c03840e790ea2a62038c90d10ea14e404a8701120a242433e855302261fb41a78071114e0e141bf89e90802201c52c812f02620c8419185110342039c3808905007a1b84380890514a607140e588750a7202540d0819d0d362ce4330856d08b211dc493843f03ca13ea073c0e70bc2148c2b682e0825f2434368823282230dcc1844071921a1b440898071064208ca038c70105921f945c58575176e01c461e86bf025e242c4828909121a0d3c43a853900ba33ec62980950cfa154c08987ed04d6) (q (ReplayFast.packedGroup 6 0x1c448081ad012a1e8c48685b5116e21cc3508999164a2b0429882d7139e050419d803b007a0f5c2c581dd178d00f6001870100e2240400a802f121a21cc3d189990fda22dc3508905035a047c2da8ac1139e052c16b83df123e0c4401d8cc50042050419d8d230c2e1cec67d82c91652279455980d10afa1c4c5db8c3d0d7e09a454a8587012a02bc62385910b3200f404f809d1242314c68480be807b241447785e509bd00ee03889010e0224140d6811f012a02843818b370bca24aa017c0150fda000c380890500e224040d6811f012a011c01781bf02ee1fbc45e8533034a0f5c1e583c9072212c4065830d0f862424029814506ba1762017c701120a00543f68003012a118403d803d07ae0f4401784b10f4e2bec3838790805f1c040388901120a047c01e83d707a206b401d8153005d00f63808bb7059201c4594890113ca2acc068857d04d22a540478c53015e1fac484825d0e022edc1648071165224044f28ab301a213742be8269152a241403d803d002a023c13d8995016202744908d09096202544868003062222dc6298901120a047c01e80191a4605740ac82cd121a01746628cfb008e1fb40d6883f14fa023446988371582328c0a0864f045608a411685d711260934647814f04d606345298129123e0e141c580fd00d102c638080711202023c0a9802e815f01c459487011202279455980d1120a047c0bc815314a5006619083230031023e001870100e22404482811f002a243445b80470fda06b416386a0811b089453e407b8e022414175890880a705740ac815f02b601ea00ac015121a000c36c86d7012a118458d40158e02241400a83d5012a0f5c00183d1121a1f4c3d3805280b307741b84053874a1c1c3858afa807724343e98901008e05141ae85d8802b005436840198466241200ac0030622000c00a8019121a22dc43980fe803300543808071120224140d68003023e279404a8909121a22dc35088730032028404f84610f4612c437289cf11a619f407c87d3170e0f7c41f82fb1582247c0a081f100a624240018701120a005400c87a301f20f7c0388901121a22dc0d6811f0d4221cc4e787d305f6247c0f8861502b209945c38ac1028206d4372809f0a66025446783b3075e016448688b70fa620fc41886a11032118443985e5096e24ac542800110221a140ee844f139a138446c803a80b3294c1d18151029e04644d8824880a722440888147023200041628685056e29940ec87f1132623643e0403b87ca167a00cc0030e0201c44808905035a14cc08f809509be2cdc2f287a3125603e200ac90900061c040388901120a047c3d181ad012a1184023803d05d60054386897304fa09ac600851f033a12dc46c88db07b624342588527138a1a8443987d311461efc5c3842b107e1804301871f05d2058408940158e02241401e800300e224040d6811f008e006448688b70d4221cc3e98b8708562b040a0822b11a204a428884b7002900663808905007a01c44808047000606b408f819d11a2243439f822b116e21cc0a08ac1170d00560a6888c8007000c368400797a6348c44b40038e0201c44808905023e000c0038393072e137c04f809d121a139c46e8b98800f1c04482800707a2000c1eb87ed17e62432003c0030fda242c2b58c910e020b240388b291202279455980d10afa24140d6811f012a2edc29984dd04d219f454a803b0142027c04e84b1198a139c4908d231a12243467d805d10e620cc00a88a7070a1e6c5298b7503962dfc10b80350cce314c3ac864f19461f0c27688cd08fa14bc00381b1052618c449585e10a46288c0f0844f11b2221440883e90205005600187ed0e02241401d809d013e2434439805d19f6248468484e71a4602846628bb7059201c4594890113ca2acc068857d035a14cc1348a9509ba2424485826b0ad6324408f809518a609ec33387c7194600543278a5317be0e840e3816f119e0ebc61e8bc516b2098c00c87e900c20bbc2c44015813a027c67d89211a12139c69180a1198a242c135856b192224040d6811f000a064425b803501da034c00a8667015e29ec49b864f0582248c35a814b187a014c0b7808d03ad00ee3808bb7059201c4594890113ca2acc068857d120a06b42998269152a137448480030fda242c135856b1922047c04a81ab005e068459b81c70bca05f40bf8005070a24ac461803502de33143338c3d188e1ad447c890d19f601744398b05106600ec6918c5318b6001c65186a913fa27e458e8c970eee02ec3398876800f1f0c003403b82fe05f44414007825e13b4466847d03ca0f02001c701120a000c1e883d7121a1f4c5f9400380061c044828071000e24344568901035a14cc2f184b1023e025402c8a53039624ac01d83db157a15fc218403b8e0201c44808905023e24244858007013e02740018059007609ac1d3811107522f7c486861b11ba14440fa8b99024202c42ff40598e0224140388007121a24040d685330006242c484887316be028404a84b1055a237433e87e7115a2da4462809d013e27940be812b00c212cc5cc85ff0e7e269c40c8201130a20c43d5876d0b3e13d201dc0950e0201c44808905035a14cc00185e3023e0e3c52981cb000e2434456892b096200ec1ed8abd0afe10c201dc0711202242c38089e5120a06b429980070006) (ReplayFast.packedGroup 6 0x128c250890511fe0f4418581910a92255409381cb119626e429883f710a20eb40e78b1f04d60b0c10c87d90e6a285c4cf815b031a08e429040f9801e240c0ac80f912d624041e786a1116e1ed423488730da21f4c4cf87250c2a1c0416d89070a920fdc58f835312fe29f44f18239048a17f431440f9879e09e410f83010d421ed4234849f094a12743c5878705ba241447f897112ea2c7c148890102ce255407c88cf0a9208e459841598da205620adc6d110e61a841b88685134e203c34a41338d4222dc3da846910a2191c29883771666202a01cc8350aad003e486815b02de2ae4099800f0f5a240c2e58191024e176c0c180388377152433b886280731b445bd8039081905be48686d1121609ac09983bb120606440ad816f01aa24145e4832306422f2c47f800f024e176c3d687930f8a0c343fd8791158a19141418bfb0a92222c4bf81bb08c613fc31884710cc6125459982c3062e20aa0a0c4e5145605020b7c15b07a2241406a890c82672434099890305b605565bd857f157904ce48686d11206242c0ad800f02aa2edc0b788ff03222dd44828127156a0f440df849f090e27ec0e5826b043233ec662890b19222e2c54f851d0fca15d461e86bf013609a454a85870cce01645bf82170d6a053c582805d1a12245425184a10fb215ac62381d7159e328c047813283af128425187ad10e60b6c2d18b1b15de110c34b892d032a1e644d387450e621d1c51d84bc837f240c0ad800f02aa05bc47f8191120a0f4409389110cca1eb43c8848d0a9208640ddc48d0f5a240c439888b0fa62dec4e08833031a15fc4f1846309ae101c28985230d2e0bdc18189a716ca232459986450f7105be48686d102b6003c0aa89051206064409387ad093a2b141e887fb096a1e4c3e28549043219dc439894b11161f4c0c6816f08c6254c27f892b0676196433181430bf6148c38f86970a7506d65cd895282ab1c04481414982ce0a3415840238f5a0f140ae84e700ae28fa007c15b12060f3c011800f11fe052448680d482932a2c0c8890c81d30f3c48c84e101d104961d483b102cd003e486802302b6240c00785eb120a0c144a5890b04e20f3c3ed819110e6049c0dc80e50f5a0c042ed8125077605540a48bed0dea07f404187e30bda2dec19f840c824b06ec1918321024a2c640da41bb824e0c1410f8271079e06c4270896d123203a617281af07b9003e011890b04e2056c1e78903121a1f4c0c8887301d2241409387ad05a2003c1dd83210c8a2c642ed8ac50f362f0c0dac8cb12a504ee4c18bfe81d3292c09d85e901d106c61d487a4824b24343d683bb130619144a8402382b6242c48180230362049447f41ab884a27044ab86ea824b12040dd83cf043e09c418387ad014e1b4438081b50a9204f417285e3024e049448389551196072448687db115a21cc306856306da07e40d583f1039a0d7c260825083770a6c48041b58c3624320d8c0231206178c33b85490916127456281ab921a21cc4f541a1920a19bc16941918c6a24020b7c90d0736040443988cf00c22542011c15b1216243413883cf04320174684856b0f5a33ec48187e5153e14745c58575192230f4439816f0fa620cc2a4848105b6222c09380d5176e064448386bf11fe2ad419380a71676016436888cb16f62b3c5ba857d0df615fc5948023011e2a543768c470d6a01fc2c38ca313fa2a9c3338c9711ee329c24484a9122a2f4c68d84e5025e33fc24887cd034212840ef86970972314c4d38acb0a8620d431c41a19116240c48688730fa620cc3f28b8b187a2a7c4e0818d03a2118c3968989089608d45d8801f0f9614842a88254832309c41e782191116152448688730f5a252c33b849d158a06344a9848b0bf217ec2918697170d063648687d312fe1da441d416f921a240c480865d0b6d058e2068b7a82bf2404214865d0b1e06542b6415d88ba1a9a0adc90d0fa62fca0acc7d315e9055e1e084630d0d054e54e890082a324841dc414f8ad623e2027c04f121502be4fe84a9015d05363da87dd0fbe0eb45dd8aa4829723fc2838ab3153e2dfc1f784a6828333fc097413380fe27f45538b1d14562f4c67f8d1b025e1392057c489015d04be684805d145903464828b090d4902fe0ca83ac80e32c0c05f402381a22dfc54f8b93174e16140118070825723fc0e280a30889048605284468233026c38941158f6a119427f81428227058c0ab84a30f9d043623986e2820712841da40ff8baa200207ec0a7040d034e0e58642819710342dd408f96762a7c4808b290096023a05dcacb159203c428a8132817300844ee40b5932a166412e8a8e816333fc3b0807b0ce6120c02e88a4815f342408a408f917e29cc047409591fe0f0427c8473093e2c44359408f953e22fc50785650d6e074c396408d90ea156a03dc05d0eed01c6396856480d313fc4c440598a3a079a029c90f0e362272017c7d5005d000e001890f121a1f6c456854e807b222c487890d0fb622b44398b7b01b615fc01489910be217b439a8697121e243457888ad102a210a01dc3ff04d100be45785e3118a19fa00ac90f0e2a23743f3884880070054001890d012a118408b401580061c044828071120206b404a802f002a05dc3f788bd0a660f5c3d183a5121a21cc3508b2500b21bc200ac02f002a1fb40018701120a))) (q (ReplayFast.packedGroup 6 0x201c550814503861c7c48483e50f7e05a423686e280e330f454f851d0f5a23fc24e8903158a006c0078859121a04cc135884f10b60f5c10c813b1652076c2be871301f211245db8a950b0e2acc283855f108e214c4198adf00ba34242b5813f198a328c67d8905024e2e2c10b8071188e32442c885990d6a23dc4fe8b05163a24545e98d1b09ca04bc67f8a2b158601fc5ba8564827f006c00783d704f2086448188ff093a2b143bf81748277243400783d71206197409d823d05ce0a940c6413b885219743558156822724845e640dd921a21cc3d68b250d42107c1b84071921a1f4c439800f07ae240c3da88b7133e181c2da80dd0bf2044a00dc90300361eb4480865d085205740af890c803704ec038801b001e27243d6890507ae240c48688730fa613b44d688330bb62704566843b078215dc2bf86ce827701c400d814d027e1eb4482800f07ae240c1dc831f063a1fb45e5890d11fe21cc144849d0f862b14246833d135a20cc3cd897f036a04ea038c01b029a003c09f89c90f5a331462989091a4624141eb8903033e2f2413588a707560ea43f6890d19f62dd44398071176e30f454f851d029a006c00783d7033e2dd408c86bf01362434439890517921fb4135856b0776328c09f89c90f5a3314629890912060efc0e788ff1566052c6488507093a2b143a68a950b0e199c0c2819f114e2a8c3328b8c830b20cc0738adf165202a45d38c470d6a316c12f81d680e3342402e89ad10661e6c2ed872d138225fc56f807110c224440fe8665168e18641b640719206118c00783d703722edc61e8a9f0a3a046435f809b120a23fc559814b12a629143a6866516522a540d180a90b0e2f140e18ba700e103b6030883a8037240c486801b147a035a010c5f505cd006e482813f0036243443987d3135a05bc6488903106601746848cfb176e30f45c58a9f0a3a1f942ba86bf029a33146298d23001e0f5c651856b00420534135856b1946241409f801b121a21cc3e989ad02de324402e8d0919f62edc61e8b8b153e147448187e50aea1afc00788db11b2331462989091a460f5c5ef8185038a244407681af16ea026c1348a950b0e2f14333864f16b209841318b0313ae07fa010cb3b00b2039c2be8b2904d2012c54a8587178a199c32786b516b2085c01087cb11810616486805d19f630f45c58a9f0a3a1f942ba86bf1a4623fc5598507093a0fbc2be8269152a161c5e286670c9e1ad45ac82170d4606142af416f921a1f4c439800f11b623644e487ad07ae240c59286150d4222dc4cf85b5107e107c208870f0a620dc458681830c3a1274250848711fe1bcc40a840e80372434481801b147a0b6c0b740d785b605ba05ac6ff0169006e5db8c3d17162a7c28e89030fca15d435f814d027e003c1eb8b75013609a454a8587121a27246628c5312122414651856b076e2f3413588d7063e0e741d481cf1922006c6488011176e2a7c28e809b04d22a545e28b8b0fca15d435f8587120a047c5ef8111160626545ac81d713f2316c623821701ae052a00dc667167601645bf8217188e1ad462d81d713f21cac010801b00fe1f2c45f804b01ce2ca20ebc9fd163a33ec47b8b05121a28ac67f876100f60a8445441cf83f6243443987ad164a1a84147841f06e206fe56d82b711fe0c34382414d801e272406089028267240c00789c91216236c46c87ad10e62c9430a822f127e107c3c1814d026504fe09f89030322243209fc90d1206003c3c2822f04e221cc3d6878d0f122704482813f0fa626b446d88d907ae073c05388cb037e25920e7c903001e1e14117827110e61eb43c6878913821dfc09f83d702e906fe2a4888b0fa621cc0c684630c7e262420680d90d59061659488b115c9060e3e98469116e20fc58686070ebe2cca0bac88b120e1524524818c82b31e742e38347165223a209fc90d001e0f5c324831f120a004458c895503961fb44818909027e0edc0fd830110e61eb43c4878d13821dfc3c28271073a0cf416d815902b628f40b7c8730d5e15fc4b2415b850e048c0ba813c82b321cc47f8a49129616e44ec8a5d163504fe3c2822e801f003c48440958326074c04a411588ea18c4580411389fe118c49581cb0ce221040d14103919a1524337862a815f33ec057890c81f32dd44ea40e58cca242c1178469118e1c1c1fb8523065d035e58481c512a903063d6890d1216126c20f84be80eb328c2b587ba801f046c00787b5120611a403a89010cba040c57f815a80eb003c48181150e1201d406b8113027e030206bc075022a03e447e80e511fd01d6481800f01f204544868709162a1ed4234884b04d62c7c16183bb0562020c56c88ff062e1d443ea86a10f6a11a443980750996035c41984970986145c20f85fd0e321a1205ac7b5121a22dc3508873133e053437782d680e302d40384115920a045448680f9001e240c0ac83d1024e176c0b741158da203e41dd8905001e1ed4481848507aa23f413c88a7073623fc48687ed093a2b14350815910e629f416b812706762b0408a40f9801e03e43848903115e2d6a07cc0f91219056e4808185085221ec2ae40f195962b240788515140903e6007890302b603e40b7c6a1116e1ed423488730da2267c39285ab15c6053429885df10162efc304415b82b2240c00788b70f6a11a424f84a5093a) (q (ReplayFast.packedGroup 6 0xce02980230066240a029c903001e014c01185e5012a01b4368888b08d21ed448688b70d4221cc586892f0fa6267c5dc861506ca1d7c053871f0cb2182a053c549119219e444340958046240c36880dc80a7014c4818023014e1b441db81fb0f6a030406e809504d606fa053c053076e07ec481802304f20c0415b80958da2243406080dd05862c32029c0530045023e214865d10f615a40ea406d91b222d2029c8e1121900ce3688a3d0169008e4818033001e008c0cb85e50af61552011c033001e24144af8023120600a2019c0330e02240a019c033121a240c51e802301ad00ce486806d198a025455a8023120a003c0198c91176e30f454f851d16ea046435f890302ee026c1348a950b0e199c3f28b8b1a46050c0738b29000a311c35a8053158601fc2b280bb14da27e2036c90d00da24140078033012a2ad4011890b0f5a32445db8c3d153e14745ba81190d7e240c0bb809b04d22a542c38667194615ac47b8b8b1a4621cc0a1808f0286029c4ef86d1061609ac0be817f0bca0edc0fd815b08be2a0c1cf83c300ae28fc04183f3032a1e343c289b514c1023e07387d312ca001462386b51652240c3f28c3d153e02bc4198ca7192e2b0c03f808f0aca16842b0872c812b2414019894b031901b6482803311fe252c0c640539216058c0a78c91192e01d42778ca3145633ec058890c8067240c01480239206008c00789050bca15ec2aa4023921a008c481800f00a605fc51e803309ce0f0c2768b1a8067014c007817702fa05fc41e8023121a01b44818a3d121621cc3d682db00660f0c02b80a5147e02fa019c275073200040f18033163501b64818a3d001e179447f847d0cee237c1a186d112960b6c28b85a3088500ce39f872480471eb4481890d00462404214865d02ba057a011c90b00a6003c0bb8549024e2434135895f0f5a05f40bf883d1206179436888730fa60b6c445816f106601b40c688ff00660c842738b0900ae28fc0ca8b1b1462008c4e0866513c62824494846f026500ce029890b001e05fc0be890d10e605bc0c68ab511fe15ac6518c91187a2a7c28e8b750232240c0bb809b04d211243808bb7152a161c33388f719f6257c3d68185000a1ad40b1848900ba01b46848915188e060c09387e5107a2e2c1e3803306d20d9c1af808f00fe2a9c64b807517a6346c272812f19fe28ac662813d014e0b9416f852d123100ce485805303060f1c007817f02fa2434439816f031a23fc1858ab50ad6328c6488c3d153e14745ba8119120605dc04d826908921c045db8a950b0e199c47b8cfb12be1eb40c280050d6a058c244805d00da342448a8c471652049c3f2883d17160d341aa835101d20d441aa8d09176e33ec4868ca31922242c04a80f70aca01fc5538c9700ea2f4c68d84e5025e33fc5158cc5027a029c16f8b23006503a6047807f154e325c03a8bd31a3613940978cff1456331409e80a705be14b407489d703920f8a0c6c903121a21cc3e98833001e05dc2f2849d158a19dc4f1892b1252249c23b89a70d2e2982036c00f02ee240c3808183024e2434135817d02fe20f44af831b076e0d8c0fd8a770eaa1b6c1a8818d11fe2b6c1878613051614b4052806c831b240c00785e5093a2b141534185920610a432e814b02ba29ba0c1c90d001e05f40bf890310e605bc0bac2db157905be1e188570e49058e651856b13f9014e029890c82b3072c0de83f103f1014e481800f0bca243c45687d511ba014c326871d02c5055e3f68bdc82871f6c0a14153886a29aa0a6ca9f11fe2acc2838564801f003c481414b90fe1a5c39140f1953e03c2014c90f11ba135446288390fce15dc014820881e30564078879c803715244628493003620ea0a1c8dd17e5003e007890f11ba00f20a0c49d146a121a09fc90f115a13a209dc94b1635006e2f181ba801f003c472801a8267249c41d8827119e2dca092c9830305006e00d88dd001d03be1db807d160d03964e381cb0d9901a6231806880e3261416b401b80e2240c00d800f121a216c0a94071803601c4482800f07ae240c48680e51346029405184e71792242c140822e81cb240c48680e50036003c4298905024e0f5c03889110cca049409f854917c22554466874b1661039609d8ab5121a240c00783d70036049402e8d09120a049c038891101ca15ac1358ca3176e30f454f851d16ea046435f809b04d22a542c387e5171633ec33287ad108e216c42988d911b605bc4198c910cce23dc09f89fb12aa0164059854916fe278c099821703a2118c62386b50e5a2bfc20389fd01de148c244807f0d2e245455389a7192e036403a898917a61e3468d8cc5028104fe00788db11b2214c42c8847121a1eb41eb8903093e029405181ab09ce04044bf846306da2bfc4c4852301b21a5c404413b921a240c00783d700360494482812700e22444072826b0cca1eb424e8ac512a61524099c84f031902560e389da80e3243448180710bce23fc3e1849d158a006c482800f07ae0494135813307762fec2e9890d11fe2b344bf8095131625e2099c90300e21f1c47f4125863608645e6882c80e3243448188ff093a2b143d689050036049c00783d7108e216c42c8853109e236446d813304d6086409d8071024a2aec1dd833b0ba6235c4bf846309fe254c0a182b50cca1964560842d0346) (ReplayFast.packedGroup 6 0x1143f58d0902322c140c78b1d02c62d643ae8c9110ba22dc03f88731066284c396856517e62e2c47383bb15b20a3c5b340ed960a1d7407640b183462432028c05101ce2432028c901120a02c408f800f121a04fc0568065121203cc66280451a122a7c28e8b2903b615f402888dd11ce03e43898bb7152a123c13d8c5311b227243e98cfb093a15ac651888b026621142d081210ac232445548b05031e2c740b1875902f2244456288330cca0682099c90d089d02c6007890d027e24140568065121203cc6628901008a342454f851d1652076c2be805111ba239c07c8713176e2a54247827b18a623644e487d319f612742b58ca30fca2cec02581330b0221140908c9115522c140c78b1d02c61d645d3817901622444419899b0cca01a2099c88b121a113a090c57f121a0b6c3e9867d093a11a43d3846107ee10343cb86990f7e05aa076c163032d0146368890d0fa62bd2022c3b712120244135863700a20112058cb750b1902ae59488ff0a0e2acc5db8a9f16ea133a032c065121a02ac46c87d311fe11f43e18a3d119a19f424e819f11be0434358843f162d02ae032890d015a241430d87d311fe11f400a849d001e222c48482990cee148407b841b01561ffa032c065027e2432032c065121a1f4c4738bf280cb243407380648057243429c865d093a06640e684230a021b2426d87a10f5e0fec25d882f10621c7c2cf89ff00560e0a032c121026602b413588ff035624343e989091116152403288ff093a2b12032c0ed11fe19dc2a4888b015a2a7c28e8ab30a0e02c42be80f90e262edc54a848f04f6314c594846b121a003c12e856b194619f424e80d70fd604640ad87bf00ca18c427f8a4d0b5a169c4b28bd10c750196186888b1a1224343e98cfb015a2f740fe806502760c343e9800f0ef61dfc3be89350b722bec1f086f882b723fc33b8d0919f6003c12e867d093a02b4524815b02773314582818f163a058c5ac8c910c0d04ce0d5890d0fa62424056826b11fe222c2a4813301da23fc33b888b167634240568a9f0a3a2acc28380b10afa03e43898bb7152a123c13d8c53165211ac48687d319f6003c12e856b194612745ba80d70fd6046409d890d026623fc33b854911161f4c33e849d015a056c3df877b0efe1dc43be85b9142221a4206887110da18ec0c489ff070e1964281895303021a0209dccc5160a063c58e816316b21d74648885d08c2133c09d8b4f0b5e2f9422740ed919e0eec076415b8602003c10688ff0cee1524445890d0fa629245f1892703fa019454180830dc61acc2818505005a18ec12789a704b60c544f0413391fe19dc2a4888b0fa619f424e8501086a146453585b30f7e045c10285cf056a18ec3b78868824302b41358a9f0a3a2acc47f8507016215f40d580f90e262edc54a848f04f6314c5948cfb001e242412e856b19461f94482827303f60edc5ba80a9174e1fac08c8121015a09ac1db81ae824306d46628b05024223fc48687d3093a222c33b88731066113c2d085ad0ac206e2090ccc5176e02b454f851d156623fc28380b10afa03e454a87e5120a2dd40548ba70fd624343e9805d19f615ac651849d1676222c33b815b19222d640b18b1d0eee04840c1855902661d6c5178ca7109a21742678b4d169e21cc419844f0b3a29342e641b9949a0f020dac3b704e6099c125817d015506be47f849d0cee1464198815e835724340d1c8dd09aa05d20c2c7770eb606120d0c0690781067e47f845b086e2c6a010c5690041063648a8b1d0319065e58e818e800f2c1400341958f5a2b145c6418f921a33ec02e8777031b2f4c0c2c121026615640c1c48311ce11520b8c8dd0fce1c6c38e878115f5043647f84ff021905be369845280bf037402f400793fa2c74003416b9666269a0b4c5bd0b61057e2808332800f243467d805d000d02b648680dd1216222c056870b081a113a056c90d045d02ae1ea82d9015a02ac490839a82bb240443a8569080503f645980fc82b7243448182db0cee11840a882c3051e0f341e18b1b07ee1a644d441518f4e2994217897b0f29001e48a8006829f09ac3aa407b994e1d3c58e8bd300f60484241855914aa04ca0a1c5f309b20b2a09ecd1b0ca104ce68d8540825f31242c841219a4619ca08ec6670e8104664ca88f682071774081410b82a2243a00cc97d003101461e5805081fb236408c40af87a202ba019c033120503ce1ea80fc8013236c0044067878e243a028c1c902390116484821304e607cc0918adb061607ec57e839905820aec15f810b04b60ef40b48051008a019c12480f306c10026447800881df09ac5e6839d063e2484275828d01dd04663d8887110f103de16d8a3d022e1f0c33b849d08fa27443c7843709921262078c6d70db219bc252856e81d30f5c1e881a081c7105c2198414815f0c6c05740dd921622dc3838bd481af2dd454f8b2903b62dfc48080f11205033625b83c300bd013e48587a70e4e013c3b240bf8f4e240c23489b91466152c2f740b59202242c43a88b7016902ee5a68b4f02d605c204ac65d012902d64858469088203342a640539202197402940b187de0162057c20f10bd01560528054812b170c2118a4e80a715cc20e400f801e2422019c46301c5003e4818701001d008e09088fe801f003c4828033004605dc48787e7031d)))) (q (q (ReplayFast.packedGroup 6 0x6e486890311fe1274445801a80ab004c1918321120a0f4400780551615013e0098903004a1c04482890d026223fc018c88b1216118445b846901ba004c007890106ae152416d840d0cee298c58d842d03b205a429240259206004c074890d004a240c2a4865d00ae17940198031119e0edc3e980748063240c012865d00ae17940198611121609ac01888a7115a01f444840319206009432e80570c22242c29c8107001e26e422e890900621fb43ec817b140100c6481802500ae197429c8909020e05f40bf8013001e016419084e70daa013c584821300da00c202cc0251206041c308890b00ae003c32e85e5006614e40bd84b710ea201c02789270426016203ec7ed0a92004c2b4888b10ea025449382e30b7e1bf44d340598846195a02bc90300b2009408385490026015c46783b700fa04043f683210646020458489090616003c009820f0fda15242b4888b0e022d1c1a0834b03fa091c069819a8103240c47f806100e901f602b87d3004a240c1db88cf0cba14e44dc84630a9201d62b4888b10ea025441d405792060094308890b04d614e4083865d0026003c32289b907f601d45708909041e015c481865d0a721844485826b0c8a26e423180f280af29fc109813900ae01b45744075804a1844485826b1206191403a89030cba14e44dc846301e501d634187ed009d01b621688750cad01660128611121609ac4818539020e1974009800f077605dc5fd864513720fec484805912060094308890b0cba14e413583bb020e05dc32289b908c603ca02ccabb0646013c185808115c2031c1098190809f240c32e85391372118c47f86770ad2222c5de833880970c84191834b01a100964818701121a240400780131212083c48180e9120a222c093804b076e0ecc1d783bb119e1524411882903fa0ca40128091009e23fc185805906420c8c1a08b090a5a095c128402592060b6c4678549105224040078013041e03a4482888b024e0d5c48580dd0f4e11a40628a3111fe084c036890305b60374518890b116e11a43d3882f0fa62404009812701d20094137873f0e160fdc393840d017e038c32c86630436249c053876680db0d3419083230716139c58483c5021e017a02cc905001e084c18580910026049c1d983af041e0d5c0bd834d12da12dc48881a913ae2d8c1f88b4b05da0c6406480cf0335013e41a83290cfa127433b80610a2e249c21a82ff040a173c4a782b48097243448187010095006e47f86770d7a006c0fe851902be0c343a9404b809e09ac48289090026240c0748901001e2bac025830b0426033419084e7096e2b8413f807d0ac60522025c90305b6013c2b58901001e24240098905015e342454f851d16ea026c02c89d5176e2a540d3805d04ba15243f280e916762ca40258ca311fe2acc33e849d0cee035c629827b0fd602b40658cfb01be0c84191834104963314582891500ea17940bb84b709162e2c1e186b700fe21743ae8163163a2f4c09e84830ab2143c68c8a1f145e329c4268c910f4e0fdc036812480eb331400980e911fe032c67d8c530cee12741358aeb0ad624040078905015e342402e820f04ba2cec651864502ce01d433b849d05b61184062828f165e1c1c34a81fd02a101d6648875902c62c745e9813d090615642878d19143e28bc653884d10ba02ac3d68873130620cc00f897f00ea1f2a06fc01319f615ac1358901001e02bc684812700ba083c12e83571652328c0bd834d0d062aec1cf814702fa2e2c1e1824b029a037c662807f19222c1442e875900d50336482800f042609ac57580910026049c107835702f60d344b68147096e0d9c2b1891110ca225203ac2bd07a501ae48a884d02c6329c03a806a819705d42fb81650195013e481890b08d21e9c06e8901001e004c48480e9120a222c093854905b628c402783210646031447f82131612139c1e28b1b019a043a027c90b12060b6c45b84690f4e03744808013120a049c0078909041e03a41ab834d04de1c2c38686c707ee032c02788fe821f2414488819b09a6072c0ec8756818b11840658b1a809f240c48588b708d21794497890501ba0b6c51887a70026224c137873f0e160fdc066840d018a038c0278894820b160c34840f58286160a079c53910ea15a404a8aec8027004c48140ef8f4e1bfc3ca40ed8b1a192a065c88b019502b6651856b1212097408c40138e02004a051c6b5000f33ec1ba800680cb1f4c48588b717ce1532022c90502fe028c0cd401381de243402280090a92222c00a8a3d00ca02b4482800f0fa6186c16d8117121203cc02888e711b2004c5f088ed13861d0c518840d105e20c406c839512ca1c7c4ff8bf901d903be48080e7121903b63fb87f30cd21a0430285cf16d9004e109863704e6044c0778013161101463e988cd16422bec2ec80990d621fd458b40238382008a022c90d01ce011409f890c808b014403287e5015a2edc4828909008a2e9c0028b75001e2404109830b04d62a7c59481db156a02a44e98acb15920fb407a8b8b0a2a02041dd8baf10c222ac0fe801f0b1a222c0258b3b023e04ac0638105021e055c48640b199f615ac651811901d901165db8a9f0a3a2ca40ed857d16ea069c4ea8a95006a003c48280ad00ca24240798cc504ba02c4135890100a22ad42b58ca30fca243467d87d318a6) (q (ReplayFast.packedGroup 6 0xd2c04f86dd16721a2a01bc90d01ce018448688e5006e23fc02a86d105b601a402f80970ad221fc29c8059087a0f0403680b6806f243436882db00d2018401b406990fe242c45b87a30d4219d202fc90d01ce01a447f809700c22374487856911ca243443f853900aa1524035843d00be052c486405f80ea000c2b4884f11ba243c486806911fe025c472805500be0f0401f819080eb0abc291807500da00c203ac90f04d60f044f1846f08b2188c31486f703960d2c43e860e80db02cc51b406b812e15a443f8af9177a1cfc34b8721002601ac157852300da00c45bc819c80db0f044f186c480d721fc1e18421096e2e72034c90d05b61b4443f856700d20184486803701cd01a648588b70f461a84032c3f7048100de00186770ace23742b48055109e152401b85c300ca1a7434b83c10a46122a032c90f04d621fc29c8805009a249a030c7d31219017e2e1853f08660d1202bc90f02ee21fc29c8bc916ce1fb41908323114e254449c8511084e170c27e805680b719dc1fa405988ea074c0c987c70a9213b4466810311fe2cc408a809705e6179429182b30c3d015e43f8539113e29042c985710d3500ee5db8a9516ea00ea026c6770a7224ac02685230fae27a202ac3d711ba243a011c8ff0046025c0e088eb011214a407080bd02e5014e2c08a0c802b28bc653884d01720052026c0611256233c39940458cee1eda01fc6310a92049c0d6889f141217940bf817d0c5208dc495883d0106233c47f8a57089900ce5d18a088063114448040218c5e280c4a1401b92aa2cb40c38408802b226c0b74013827204dc03c400f921e1c243fe40098036004c481800907a20052004c0091206005400d400992060084009800f0636002448640219206003c0098321064600c4584802102ee1c044fd40218036003c3f6801306362434018854906420c8c5848903147a008400d88cd104a222c4d18be7104219bc2bc8102804324040098021009500c6481890d001e1fb4009831b11fe127400d87c3119a15241f38677021a172441284350b4a0a52007c90d0fa600c400d8903147a233400780131212045c16d8009015e240402988750cba15a458d80990b2e1ac401f87f9162d002616d888b003600242a480450fa628f446688ed105220945188b1b081a20bc06c80e31076278c23184750c42125433486c08063004c026854902ee006c4818a3d119a243401887d30c360114141800911160b6c476882914622c6c20680d900a6038c093883b0066118c4c4404f906a16fa026c01b120623fc3e3890d02ee006c48180310c362f22022c66301f900ce3328653122100c600d8031002a240a018c90b1206006c3d38031120219742b486ff016a2432018c909001e004c057890b0f4e006c37f890d003623b44818a3d081a017c018894701c500c6445890b08d2019400dc903003604fc486402b852e2132012c94b10e6036c27140218fa6239407889608037004c48180250e022414486801b0262242443a802b0616016c1b4800f0cba01140bf817d042a008429c81f7096e2ba421686568057006c48689030cba01142f284051922328c018856b0e022edc54f851d16ea026c0108b2703b6069c4ea8a9502f200d45548cfb120a05dc3f28b8b029a01fc097800f121209745ac81630912004c1e8887511fe00cc0be826b0a7201742a980530fa603f433e8abd0056249c01f8805114e1cfc0a787211a12092c48a8cc5163a2f4c09e84830ab2143c68c8a1f145e329c4268c5310b90116010801b1206243400980250e02241409883d1009a071402289fb014a139c080820308c61f4c5de815c809b004c4818701120a0f44486801b121221d4007825d176e2a7c28e8b750136008459381db034e275454a8ab311fe141c05487e5174e00d465180310ad618446488aa904d6017467d865d0aa6014c3e980fd0cfa2af401582191a1200fc453810116ce0c841918b8b049605346628c5300fe2c143f585d710ba01aa01fc90d0fa6240c29c8203177a201c23189248043240c00980250e0224141e8800f0042015417c89088043240c00d88ff093a243432e87d310ea20cc03480208063006c481890d0a72197400980250e02241409883d112161e9c2348405116e179430281410caa152c12185348037003c48080250026240c380890500360f4402a82f91211006e018856b121a017467d8903004a1c045db8a9f0a3a2dd404d8b2903b6069c4ea8a9500360eec3f28b8b13a62e9c01a83b71a12233c009800f1202241409883d1194623fc0a6849d00fe04bc056890904ba0be43e9832106460e341c5824b198a2c1448a8c5310ba1d740b18b1d17a604f424185590a1e346450f8a2f194e213464888b70b6a2b140ca86070bf20392018c013001e240401289030e0224141e8803100aa0be44844031921a240c012870100262414098803111fd006e009800f12020d5c01289030e02241409883d112120be448683210646015447f804f093a006c0bb817f096e04b401f818b0b8a256438881450fc21544560806302c2020c084856100ee021c0268085050a0f7c19283c10cee057a00dc013001e240448180250e0224141e8890905f20154027809104d623fc24e890d015e1fb40888369041e04c45ef864500360e841d48257049a00b4439879b158a20cc1e086771499) (ReplayFast.packedGroup 6 0x3aa005c007007a001c5bd856912020354368888b0cbe002c03783bb04d60f44489805b004a23fa005c9090e022434003803910e6002c18580970da2001c487826b111615243e98b7b17ae156c2c083d11202227c0db8b79146e17940be817f003206740e4883d03ea2d240ac400b800e243401c800b121a001c487826b002900e616d8154802b243c439800311fe19dc368888b0a921f4c5bd865f10660a8c521857f07a2086436d89010f36015c21a81ed0b6629ac113820514c21a5c374400b987a000c59d87e51716002c5db86bf156603d42f986fb152a161c47f86d10ad6328c0038cc51a12222c486805d10e60b6c3e98b7b148615fc4808b2902ea2f1c5ae8c9115522dd44e98ba70d6a058c58e84ef122a314c67d8833144a2f4c09e84550ab2143c68c8015143d00de5ba89d2800f243401b803b0072239401b890100aa00ec46e88db11b22434003805300c1001e02a8037120200ec47288dd00de243c1dd826b00b630f45db8003167606b44758ab30be6041435f80f501f22a542c38b7516ce0ea41d58177121a19143de856b19462ca45ae88ff11b6236443986d1198a10ec4d689691766294c258809f0386042c5818d09000e1b4421d857f0aee30f466287a3107e0fdc3ca883118a61efc5f78bc501da017a003cc91000e2d646298bc4807300e448587a3120221cc36886a1116e214c02580708073242c35087a3116e21cc368843b007215dc2bf806480c306b448788eb11fe1f0c0bb88730da2222c3e984ed087626b4206857712d2294c1e2871708f212ac04f81cb123a1b8c278810b0f3e16a417489c280a7015446e805280bf2894058405b921e05dc110809f14fd014e487891311fe1f0c4848177024e01bc1dd826b179229fc19083230786088c5a08899062600b43578479095d012e48587a3116e257423387090ef21e0c167890f0472091448986e28077015448680371202239446e890f0076012643981ad0fa626b4020c00311161f4c2a487c709da233447f80971222014c50485e50b2900ee486803b009200dc4868873120201042c0812712c9010646e890f04d600ec486887300aa000c44587d30ac220d402083b70f36269c45386db0ba61a5c0a7832d0bca2594206859b0b3a285423d8908808324343e9803b106a155c64880030ac230f459d87e51716002c4728bb70d7e00dc59483fd141e2ed42c186fb152a161c29e853719462374439805516ea274c5d386b5100a07440cc87d3111620ec68488350aae32442b58873198a1cfc003890f04d60f843cd88a70dee131c19d80408093242c01cc7d3007100ee48682db10e61b4401d890b116e1e8c35082410e4a0fda019c003018a00cc4f8403b921a21cc01b89010076160409389648077012464888dd121e2394001890d05b621cc3688037120206b402a804b007633ec5ba843b0fa61524419805b121a1a5c34e805511ba2dd467d804b0092324447286d1006e24040d680030876222c2a4857f081a148c02f806080b715fc4d38817103601a404b809d013e23fc08984b70bca000402d840c80d3152402a8a090ec6179403086270e6a278c3b9898480c30174662856b194630f459d87e51716002c5db86bf07fe09a454a858715522c144878b2914121d8c00286b502c62c740c28a2f194e05bc03f806108de11dc4cd813480c3152461e86290c622e444268c53144900ee0258049192215ac46e8ca3187a000c59d87e51716002c4728bb70d7e00dc48081ad00aa3314684803b012e2acc2f980f50df62a542c380070d6a2e9c5ba89d280bf025c47f867712560f040f68152807734243f28b8b00162edc35f890f00761d8c2c380050145012e429885b11ba243c13588e511b600dc480890d00aa012c484890f04d621cc00189a71066017c1e08057007e027c00c405f90e61b4450589850cd224c202bc5490782278c01f80451745012e42d88dd121e239402a873f0d3a24240018549035a1c8409481cb14160f044f1803f012e027404f88ff09ce0112024c90d10e600dc02b890911ba243c01b8901036e049c42988db11b21b4448688730c2a10443d186a1139e266445b826b11ca01542a485b506ca2b04555833b06a2011447f809716f20bcc185804b0092067202bc0570b02259202bc8db11b21b444398615082224043d186a1139e26640d686a10f4622dc16d88730da210ec3e9854910322e1c4a8857f058e119c1fb872f04721d9c33485d10c5217e413b404b80aa1794320889e804314f44d980210cee2e8a024c1c903ea056201bc08f1212243429c87d30096243401b87d30092039a025c5b51215012646e890f02ee236c46c88e500aa012402f88ff00962f22024c90f02ee15a443f85390046015c1dd806f16ce2f241358a7f114e1004190832306960d24025809f10061a2c349882f106206cc59c8a390d86012436f86dd0f7e2b9c3e8802d0cf5017e29c887f0006015446e890f02ee10f4427856911ca01843e1805511ba243c0bb82830006213c2b488db11b2239429c80690a8a270c2e0882f106224c438f86c11472017c3e8406988e61f0c2b384ed14b201a41d6879f078a243c0bb83bb16ce2f241358a7f114e0d2c025809f10061a4c17484f680d3159c577891c80c30ce405b81cb024e294a02fc90f02ee21fc1dd806f16ce2f241358a7f0802))) (q (q (ReplayFast.packedGroup 5 0x1794002801d16ea2e2c26e892b006a33ec01e807f117e16bc0628c53006100f66848cc5025e02c4629885c806332440064013921e001c008890d003224042a489090026015401840398fa621cc4d6402b921a006448088ff121e002c0158a3d002f045c04b800705b6222c3e9805100aa2424109801710ce21ca015c02b00aa00c6005888b121a2f5a015c90f0032240447f8011000e24342a4890900271f4c015826b012e024402381ad05ea0c2c00981e903ea082c43989ad122206942f281c902b20d6412c823a805705fc0494025921e09cc25b8112803f222c22740198016039c48640119216243445b82db00220064485846914621ca439b80ee8033242c37f86d70d2a1a6439e898e8023000c486890b0022037406240178b022d5c20640118016243400880550049004600389090032243c48088ff003e048c109830b121a002c44583b71216004c00080170022031c2f2808308ae1034227401f96ea2434005801f00aa009200fcbb700062cec55a80f50be6275454a81a7121a01746848cfb00322ca45ae88ff194624040d687e5191e242c005890f000e33144758b8b13a62e9c01a890904ba314c3ac800d023a32cc65a8a21160a1dac502802b00f5003666288f10eb204744fe800c8033002c073890c8027025c10989b6801b2c140c6400b800e007c0058909001a2404487890b07a2004c0bb890d00a600e2009c127035a0f44020890c801b24041ab80471556049c0d6808b12160bd448783d104d6004c19083230032018c2888b41007a0034347810904420e141c5808700e602143f04013841e24041ab8127008e05b44878091035a0bd41e8834d12da05ec03383670252030c12b83f1123208ec17e8aad01f6010c0f5400b803e242c0058007121a243c0bb866d07a22f241dd826b00de2d9c3f683210646016c4d284010a221a6c3708a408017007c4858909121a21fc48783d1000e013c3e988330016013c43f83d10092016405b400b802609ac19083230696144400580b7007a23fc2b3804c8027243443f87d31066013c2a4856907a205ec135803b006202dc4f1804511fe004c03582d5096e040201ec2d500f100ee1e88003035a049c02b8b0f0251002e001854907a206b4093803f1116002c50483c111fe10d4344401f921a1a8445b800708fe2404023835715562b044398b868017084c10e40078da20304005801f000e178c549890c803f007c266800a803f001c005890d121e00941e8801f02ee00e65bd85770afe25a4577809709620bc447f402591162f5a00fc00b121a243c1e88049121a001c48087d3159d002e005890c802b2ec400f80bb05fa) (ReplayFast.packedGroup 4 0x28f4484849d0cee00644808011121e001c44587d30f8e0a6400b841b17e209cc18f8511003500060038011121a002c484801d013a027c4458001004a01545eb400180162434445800100aa2f5a000c003001624340158013002200746298d09000e243c00c8909013e33ec02e89010072097459d8ab30be604145948b5d01ea15ac1358ca301222edc07c8a950826005402e890f000a12dc0068001018a324200aca53003e0eec5b3818703860ea45ba82b1002a0a3c0768030803f2edc0018b3b00262acc2f98105121e004413580f501f22a54209800b121a00ac6298d09000e00644848cfb00ba240401c825d0ad6328c02381ad0fca2e2c00f89c9004e1f4c2a4888b093a19dc45b87a708d2031434c8707058e09b438787950d1a03fc161836b061a233c50b40279922003401b8ba6803f222c5eb401d803224044868039121a002c445801d00aa2f5a00ec011003a004c487826b076e06bc015890903f6001c139890d0fa6006433b8901008e06b417a84df0d1606742f2821109a2009c495802d085e154455088810b110076005890d003a160400f401d921a002c445801d00aa2f5a00ec019120206b44878d09121a002c3e9805d0006222c003802b0026242412e8b3b16522acc5ae85f3002215ac651867707fa1f945db84df0d16)) (q (ReplayFast.packedGroup 3 0x14007890a800b000448482b90051000e48480011202000c23f890a80070ae4073890c80031c04486800100061b640ba40038002068c006800b1202242400088ad0fce001446e800707a2049c0578ac70022002c4808007000a0f444848001001a23740118221096222840098007000a0f4400589011212049c5d9817706ae083c0008ac7069a0d9c0238aab15821f9c048826b0362095c001401392161c2453840118bc62d7c01788c502ea146c5a2890b004215fc0bd803a801b000445687e711ba1c5456a400b8002222c3f388dd011a1b640ba4005827e2432001c8b909950006380890d0056002c00080f700aa) (ReplayFast.packedGroup 2 0x240c000870100122412000c0010e022412000c001000601541ea83d9121e1f9c46281710411000e08d8001000a242417586d1000606b44868873000e277c52f849b121605942bf86e503b200cc3e989ac800f000448686d1000602844b4889f0875001648788dd0bc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008006000008080002000000000000010008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008006000008080002000000000000010008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008006000008080002000000000000010008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 157, 175, 183, 205, 206, 219, 231, 235] 0x88008006000008080002000000000000010008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
