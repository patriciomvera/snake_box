import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd55a3344)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0x10c145) (leaf 0x13f84e)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xffdf825e)) (leaf 0x1822f45c841)) (.fork (leaf 0x1d21e438869) (leaf 0xe21b42884d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xe95cb252)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xc216424819) (leaf 0x14d8ea)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11b62f26e)) (leaf 0x1f236464899)) (.fork (leaf 0xfe1e43b857) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xde5b524c)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1458da)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10ce12266)) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1c43782f) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf4de23c2)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x2b5)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x129e4c496)) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 10 5 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 22 6 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 16 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 13 2 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 19 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(start h 2 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd9dac356)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x142854)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x106605262)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0x1f23a45c8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xefdd8256)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1538f6)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x122e3e272)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43b859) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xe3dc024e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1488e0)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x113e2026a)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xfa5ed25c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12fe584ae)) (leaf 0x1d2394648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 11 7 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 21 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0xd7da834e)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a66d280)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1035ff260)) (leaf 0x19231442845)) (.fork (leaf 0xf61ac3184b) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xecdd2254)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1508f0)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x11f637270)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe0dba24c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xea15429845) (leaf 0x150e9a28c)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x134838)) (leaf 0x1ba35469895)) (.fork (leaf 0xe21b434851) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xf75e725a)) (leaf 0x1f22e454899)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12ce524a2)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(prev h 11 3 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 45 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xdc5b124a)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x145e84286)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x15687c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x126e46274)) (leaf 0x1c23746c861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xe6dc6250)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x15eeb6294)) (leaf 0x1fa3d4768bd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11762726c)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfcdf225c)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21c434867) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13e8cc)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15224444885) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 12 5 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 61 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd65a5348)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xce12423807) (leaf 0x137e6827e)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1015fb260)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xeb5cf252)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x16ced229c)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11de34270)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdfdb824c)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xb215429815) (leaf 0x14685c)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10de14266)) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc34851) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf5de43c6)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x2bd)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12be50278)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 23 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 16 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 53 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 19 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(start h 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xdb5af24a)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x142e7e284)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x108e0a264)) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1c43684d) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xf15db256)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x181efc2a8)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x124e42274)) (leaf 0x1c237c6c861)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xe55c3250)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x157ea854e)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x11562326a)) (leaf 0x1f23646b859)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xfbdf025c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xde19c31847) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x130e5a4b2)) (leaf 0x1e23a454869)) (.fork (leaf 0x12e23c44887) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 15 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 47 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xd8daa352)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13be704de)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x104e02262)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21b43582d) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xee5d5254)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x152874)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x139842)) (leaf 0x1fa3746685d)) (.fork (leaf 0x10c177) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xe1dbc24e)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x153ea028e)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11161b268)) (leaf 0x1be35c69897)) (.fork (leaf 0x1e21c434831) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf8dea25a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea1b432863) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12de544a6)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 11 5 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 14 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xdd5b324a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xe214426811) (leaf 0x148e8a288)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x10ae0e264)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xf3de03be)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x18c7112ae)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x128e4a276)) (leaf 0x20238468861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xe7dc838e)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14c868)) (leaf 0x1fa3745e87d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x13783e)) (leaf 0x1c236464899)) (.fork (leaf 0xea1942a835) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xfddf425e)) (leaf 0x1822fc5e8b1)) (.fork (leaf 0xf21c434865) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13466127c)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15222442809) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 12 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 43 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 62 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd5da4346)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x136e6627e)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x130830)) (leaf 0x1822f458841)) (.fork (leaf 0x1d21c434849) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xea5cd252)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x14e86c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11c63126e)) (leaf 0x1f23644c859)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdedb636a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x14ce9228a)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d613266)) (leaf 0x1e2384688cd)) (.fork (leaf 0x108a0f) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf55e33c4)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x2b9)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13c848)) (leaf 0x1da394718c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 10 6 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 16 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 13 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 44 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 19 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(start h 4 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x12589a)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x141e7c284)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x107607262)) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1c43682d) (leaf 0x1fa3b45e8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf05d93b0)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x154878)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a844)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1f21e43a859) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x128820)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1576a754c)) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x114621440)) (leaf 0x1b235c64899)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xfadee3da)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1a433863) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1306594b0)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 47 6 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xd85a9350)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x13b66f280)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x131832)) (leaf 0x1ca33462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1722dc4c897)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xed5d3254)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x151872)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11fe38270)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12781e)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1478de)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x110619268)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e21c436831) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf7de825a)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xea1a432863) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12d6534a4)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 11 4 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 39 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xdcdb224a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x144858)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xf35df258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x15787e)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x13b8c6)) (leaf 0x1c236468861)) (.fork (leaf 0xfe1f43d85b) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe75c738c)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14b8e6)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11862926c)) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d42a835) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x12f82e)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21a433829) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x133e6027c)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19226444885) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd75a7248)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xa212423809) (leaf 0x140850)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1025fd260)) (leaf 0x19a32462885)) (.fork (leaf 0xf61bc35863) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12a8a4)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x14f8ee)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11ee36270)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe05b924c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x14fe9828c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10e615266)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xe21bc28831) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x12d8aa)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x63e)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12c6514a0)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 11 2 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 45 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(finish h)⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdbdb024a)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1438d6)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10960b264)) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023f4608bd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf1ddc256)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1558fa)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x125e44274)) (leaf 0x1c237c68861)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe5dc4386)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14a864)) (leaf 0x2023f4768bd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13683c)) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21d432835) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfc5f125c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce18c23827) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13165b4b4)) (leaf 0x1f23a464869)) (.fork (leaf 0x14e25c47887) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 12 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 15 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xd95ab354)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13ee764ea)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x105603404)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0x1822e4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12b826)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17aeee2a4)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x121e3c272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc3a859) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xe2dbe24e)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1546a128e)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1358ba)) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf95eb3d4)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xea19431825) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x13d8ca)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14621441803) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 11 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 40 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 57 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 20 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12681c)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xe218428811) (leaf 0x149e8c288)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1338b6)) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1c437867) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xf45e13c0)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x18ff182b0)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12964b276)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1298a2)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x165ec4298)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11a62d26e)) (leaf 0x1f23846c859)) (.fork (leaf 0x108175) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xfedf625e)) (leaf 0x1822fc5e841)) (.fork (leaf 0xf21c434849) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x134e6227c)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x15226444809) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 19 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 63 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd5da4246)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13f8ce)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1005f925e)) (leaf 0x1822f4588a1)) (.fork (leaf 0xe21a424829) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe9dcc252)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1696cb29a)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11be3026e)) (leaf 0x1f236464859)) (.fork (leaf 0xfe1e43b837) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xdedb624c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x14c69128a)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x10ce12422)) (leaf 0x1a233464851)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf55e3258)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x2b7)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12a64d498)) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 10 6 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 22 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 16 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 52 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(start h 3 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x12581a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1428d4)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x106e06262)) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0x1822f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xf05d9256)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x17e6f52a6)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12363f272)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e43a869) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe45c124e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1576a7290)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11462126a)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xfadee25c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xde1a433863) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x13065927a)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 47 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xd85a9248)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13ae6e280)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x103e00260)) (leaf 0x1aa33462885)) (.fork (leaf 0xf61ac3182b) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xecdd23a2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x173ee02a0)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11f63746c)) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xe0dba372)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14785e)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c436851) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xf75e73cc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12d653278)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 11 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 17 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 55 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 13 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 20 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0xdc5b1360)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xe214426849) (leaf 0x146685286)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x109e0c416)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12c828)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x188f0a2ac)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x13b846)) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe75c7250)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14b866)) (leaf 0x1fa3d46e8bd))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x117e2826c)) (leaf 0x1b235464899)) (.fork (leaf 0xfa1d432835) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a433849) (leaf 0xe21b41882d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13365f27c)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226444885) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(prev h 12 5 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 61 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x124898)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13866927e)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x101dfc260)) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x12a824)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x14f86e)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e635270)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1ee1e43b867) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xdfdb836e)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba15429845) (leaf 0x1468dc)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10de14426)) (leaf 0x1e2384688c9)) (.fork (leaf 0xe21bc34831) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x12d82a)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x2bf)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12c651278)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 13 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(start h 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xdb5af35c)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x143856)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x108e0a412)) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1c43682d) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf15db3b4)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x15587a)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x125643274)) (leaf 0x1c237c688a1)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe5dc4250)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x15b6af55c)) (leaf 0x1fa3ec5e87d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x115623444)) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1e43a835) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfbdf03de)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde19c31827) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13165b27a)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x18e23c43883) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 12 3 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 15 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 48 7 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd95ab248)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e6754e8)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x105603262)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1b43584d) (leaf 0x1722dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xeedd63aa)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1528f4)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12163b272)) (leaf 0x1fa3744e85d)) (.fork (leaf 0xf21dc3a869) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xe25bd24e)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x153ea053e)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x111e1c268)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e21c428831) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf8dea3d2)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xea19431845) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13d84a)) (leaf 0x1d239c648a9)) (.fork (leaf 0x14624c42883) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 11 6 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 40 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 46 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 20 6 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xdd5b3364)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xe218428849) (leaf 0x14968b288)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x133836)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xf45e1258)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x158880)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x128e4a492)) (leaf 0x1c234450861)) (.fork (leaf 0xfa1ec3585b) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x129822)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xb215424819) (leaf 0x14c8e8)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1378be)) (leaf 0x1f23846c899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfe5f525e)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0xe21a432849) (leaf 0xe21a428849))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1346614c0)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1922a44c889) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 63 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd65a5246)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13766727e)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1308b0)) (leaf 0x1822f450841)) (.fork (leaf 0xf21a424829) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xeadce252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf216424819) (leaf 0x14e8ec)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x138840)) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xdf5b724c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x14d69328a)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10d613424)) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc36851) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf5de4258)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x2bb)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13c8c8)) (leaf 0x1da394718a5)) (.fork (leaf 0x1fa1f43d875) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 10 7 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 16 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 44 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(start h 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xdadae24a)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x14267d284)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1328b4)) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b42682d) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf0dda256)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1548f8)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a8c4)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1f21e434859) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1288a0)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x157ea8290)) (leaf 0x1fa3ec768bd))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x114e2226a)) (leaf 0x1f23646b899)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xfb5ef25c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xee1bc33863) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x130e5a27a)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 12 2 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 47 7 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xd8daa248)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13be70280)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1318b2)) (leaf 0x19a31442845)) (.fork (leaf 0xfa1c43686b) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xeddd4254)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1776e72a2)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x11fe3846e)) (leaf 0x1fa3746689d)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12789e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x15369f28e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x110e1a268)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xe21a428831) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xf85e925a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd219431825) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12de54278)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 39 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xdcdb2362)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1448d8)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x10a60d418)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1c437867) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1578fe)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x128649276)) (leaf 0x1c236450861)) (.fork (leaf 0xfe1f43d83b) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe7dc8250)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1626bd296)) (leaf 0x1fa3b45e87d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x118e2a26c)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1ea1f43a835) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12f8ae)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21a433849) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x133e604be)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a444885) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 12 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 50 7 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd7da8248)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1408d0)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x102dfe260)) (leaf 0x19a32462845)) (.fork (leaf 0xde1ac3182b) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xec5d1254)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1706d929e)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11ee3646a)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1ee1e43b837) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe05b9370)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xba15429815) (leaf 0x15069928c)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10e615428)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e21c437831) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xf6de625a)) (leaf 0x1f23045c899)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12ce52278)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 11 3 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 17 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 54 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 13 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 45 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 20 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xdbdb035e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x145683286)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x10960b414)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1c43786b) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf1ddc3b6)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1857032aa)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x126645274)) (leaf 0x1c237c50861)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xe65c5250)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14a8e4)) (leaf 0x2023f45e87d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x116e2626c)) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xfc5f13e0)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13e84c)) (leaf 0x1f23a454869)) (.fork (leaf 0x15222443885) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(prev h 12 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 18 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xd9dac248)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13f6774ec)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x105e04262)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xda1ac2682d) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x12b8a6)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x153876)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12263d272)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1f21e43b875) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe35bf24e)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1546a1540)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x11361f26a)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12e8ac)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xca18c22825) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x12fe5827a)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3105209411822042804) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 40 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 46 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x12689c)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x14585a)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10c611266)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1c43784f) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf4de2258)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x2b3)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12964b494)) (leaf 0x1ca38c51863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xe8dca252)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x14d86a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11ae2e26e)) (leaf 0x1c23644c859)) (.fork (leaf 0xfe1e43b867) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xff5f725e)) (leaf 0x1822fc58841)) (.fork (leaf 0xf21c434829) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x134e624c2)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1922a444809) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(start h 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 16 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a592c2c9164a0b32605c08300c609cc04e4c0988c611b45db4c078c3618740c34c0580fa007c0514c03866a0cf45da4c0180c6061a5e1ca011786280a56bc8f5178223da5f8cbed106e2fc456b4bfb810a021c3518bb1085a2f245d94bed97d22fb45fd4bf197da2fc44024be997fe2fa43f14bed97d22fb43f34bff8fb61f745fec0650d42106c034869e97f7200440b881916ce1fea5f4cbe915ba1f4a5f4cbe9177a1f0a5f4cbe517d21eca5f2cbf917ca1e825fcc7990f362fbe02786a1080a012c34f4bf397ce2fcc4444be790f62f1c43e4bf397e62fc45f6887710ca2fdc5f3881b100620143f887e5011a1f6a5f3cbbf17e62f945f48bbd17da2b7443b8bf710f221845fa884d106a2f9c3d087b317de1f0c3e987e697ef219c43286e710152fd64338865107a1bb441f4bef97ca2fa45de8add10ce219441a88371046209440b880117ce1e843d987c30fa61f8c3ed87dd015e10d43504be7904a208c43388650f321e6c05884370d412fce5df8bf310c52efe42a8bbf10ad2fce5f98bed17e22144429883d107e2f9c3f2880515ae20d45f5c8230dd2209256bcad710352f9e41f883d0fb61b8c3ee4bf197da2fc43f54bed97da2b743ea4bed97da2ef43e24bed97d22fb43da4bf397ca2fca5f4cbe517d21e8a5f2cbe517761e3a5f2cbe517722f843bc877b0ee21dcc3b1874f0e921b243a54bf397e62fa45f68bf115ba2ef441d8ad7103620e441288230f461ed43e287d50fd620143f287e70fb61f743e987c30f661e843cc879b016610e43504ad797e22f945dd8be917da2ef456e8b6715ae2f8c3f4877910061e3c40e87a30ffe1ed43f287c50fa92fc65f88add0fad2fc65f88bbd0f8d2fc65f68bf10f6d2fb65f48bed0f4d2fa65f48bbb0f212fa65f28be90efd2f965dc8be50ec92ee63ae8bb90ebd2f8e5f1880a97e72fcc56e8bbd17e22fb45dd8be9103e20844058b6710062b5c3f487d70f8e1edc3d387910efa2f8e3b886cf0ee52b5e40587db0dc21f725b3c80b0fe21b943f94bf397e62fb45f88add177a2eec5f2880710121fc43f98b670f221e9c3db87c70fae1fa43f587db0faa1f143da87a30f1e2b5c3b28779011e1dc256bc75d15ae1d7a5b3cbe917ca1df43bf87730eca2d9c3af4bf397e62b745de8bf117da2eec5f48be517c21fb43f787db0fae1f1c3db87a50f4e1e643c8877d0efe1dc43b3800d0e921d3a5f6cbbb17da1e4a5ddc78717761e225f9cadd17e61f6256ec7cb178a1f325f9cbbd17e61f225dec7bb177a1ef25f9cbf117e61ee25f8cbf117da1ea43d587990f261e1c56e878897e72fcc5f887ac97e72fcc5f1879697e72fcc5f3878497e72fcc5f5876e97e72fcc5f7875a97e72b2c564874697e32f8c5f6879497c72f9c5f1878297cf2fac5f3876c97d72fbc5f5875897df2b24563874497db2f8c5f4878097c72f9c5f1876a97cf2fac5f3875697d72b1c562874297d32f8c5f2876897c72f9c5f1875497cf2b14561874097cb2f8c5f0875297c72b0c560873e97c32b0455f873c97bf2a5c3588a9497ab2f544d14bdd97aa26825edcbd5133d2f665ea899c97af266c5eac6a913312f4e004870d00152f46004870b00152f3e004870900152f360028707000d2f2e0028705000d2f260028703000d2f1e00486ef00152f1600286df000d2f0e00086db00052f0600086d900052efe00086d700052ef600086d500052eee00086d100052ee600086cb00052ede35986ab0d852ed635886a90d812ece35586b30d7d2ec635486b10d792ebe2fb800a975b17d40054bab8be6002a5d4c5f100152e9e2ea800a974b174c0054ba38ba2002a5d0c5cf00152e7e2e6800a973b172c0054b9b8b8e002a5ccc5c500152e5e2e1800a972b002c2e080089727002c2df8008972316240034b8f8b0e001a5c6c55d000d2e2e2ad8006971315640034b878aae001a5c2c555000d2e0e2a880069703153c0034b7f8a9a001a5bec53d00052dee229800a96f311440054b77889e002a5bac44d00152dce225800a96e3103c0034b6f881a001a5b6c40b000d2dae1f6800296d30fac0014b6787d2000a5b2c31300112d8e188800896c30c3c0044b5f861a00225aec30b00112d6e184800896b30bb40044b5785d600225aac2e900112d4e173800896a30b940044b4f85c600225a6c2df00112d2e16e800896930b6c0044b4785b200225a2c2d700112d0e16a800896830024169800a967f0a540024b3d8526001259dc29100092ce61478004966f0a340024b3584ca0012599c26300092cc61308004965f097c0024b2d84ba0012595c25b00092ca612c8004964f095c0024b2584aa0012591c25100092c861278004963f09340024b1d8496001258dc24900092c661238004962f00141228006962b00141218006962700141208006962308ac0004b0f84520002586c22700012c2e11280009613088c0004b0784420002582c15500012c0e0a98000960305440004aff81da002257ec0eb00112bee074800895f3039c0044af781ca002257ac0d100012bce067800095e303340004aef81960002576c05b00092bae02c800495d3015c0024ae780aa0012572c05300012b8e028800095c300f40004adf8076000256ec03900012b6e01b800095b300d40004ad78036000256ac01900012b4e00b800095a300540004acf8026) (ReplayFast.packedGroup 6 0x269a6f3c07700fa1ae26f2cd671a61365e58b8b151626365a6f1c4b70d45378654f83851541377e55b8ab89bbb2a7c63d8aa09bb71adc6918db30d4e13dc0f14dd98d6a0a0c1d54dd186fe37426ebc1c10d4937565768bb09b73018c6dc4dd38212041435c4dd18716369a6e7c2090d71373609c81811a39372e0ae80f3029537260af8dc7864a052a6d9cdb30d6d371607c80470299370e1b08b4f06b9370644e846b113d36760268d9c9b7f0c0418286b50bda1ab26dec6af0a6a1cbc2994dbb852e0a745d84db98052025a6dbc3df0d3d36d60e481c503961adc3518db38c4a369a6d8c6b71a72369a6d7c6351b4d36b610886c718b936ae5dd8bf89b531ad414183ac9b031a840238d809b4f1a1c35b4da584fe0b22658c5131961368e0b58d489b43269428b89a69b3f26cc4da820504161ae26cec6af17de011c29b8d9b8a1a1a7a6ccc16b0315365e3508d5f1762017c0624d9584d20b2a6bac2cd059209d46b24d779aee35d26c9c6a502ea029c0e14d918d4a357c5d881750375363e0a0813906c1363602f806d1ac9362e3508d1d018601b46af4d89883a108c5d94d878c4a1a226c2c1470de605326c1cbef009a35d26c0c06b1a3935fe13482751abd35f63118cb49af7058424c86a69af3059419281489aef1abc388853a9aeb14d43574d738d061ada6b8cd1d1adf01ac34f4d518e3214226aacd551aa135b61b0835d16be35ae5a78bb49ad317bc2f283649acf139c27786a502d61a8a6b2c2ab055e2ec26b1c6a309721c542584d6187f617ac23f4c7785fa31dc3564d5f814e02ac5d84d5d8d6a15ec63d864a9ab704340838bb49ab305ac0c44d578a4614ac35d4d5583aa13a43524d53839e076c3538d5189e21a8a6a7c04d017d35362b285731765352e35380df03c13526079818a9a8f07fc1a2837c9a7334e431986a29a8b08743574d43822a2ed26a0c659078a1ada69fc6b50bca31ec3264d3d843e1aba69dc64d0d6934e663d838f0d6934de06386a09a6b1ad42c18d1e9a67191435a4d31834a1a8a697c5e90bca34b61d586b49a5706fc3524d2981ea0512693c0f901fa1a7c692c3f308fd348e35b86930c4a13bc3434d218ad6157c5d94d1f8d6a178c3224d1d817e1a8268dc3270289346635785fb175e14ea68bc6b70cae139c34786869a2b083c3564d13839207a2688c60d0c162eda687c1a30d4534363078611176d32362308c8c9a171a7c2018d098a1a0f7a683c1c903c934160af832506b9340e67083649a03057c192814499ff160c14586ac981f1ad43488c0e99fb1ab428683f70bd614fc28c4cf799ee28ba67dccf7146133e667b8a3299eb33d453b4cf794562f2c5164cf594e62f4453a4cc39986290a679ccc3148933c66618a4699df294c15a8a5499db2a2c1a18a8c99d71ad434b864519d3186c30e818299cf057c0f34cdb98f6189466d86b699cb0d9c6708ce3979e0b82670c337065e2ed266fc1a90d4533761b5818299b72f2c66d4cb98d6e0f4465c83371769336e157826699b308543564cd78d5a084c37d821699ab084c3564cd384f609c45d84cd185021ab2667c27904da2ec260ec6a50d46127460e4ccd88d6044c3514ccb82520c7c0a34cc9829a06cc0c54cc78b16163c5d94cc582d6062a661ca3f179a2902660c3f3197f11542444cbd89aa04a43524c63891a318a65dc6a701c2078265cc3d116be0f5265bc4db09aa061c0b586a4996b192c35a4cb38d3e019c07c800e996318642ca8552995f1a1435b4cad8af6329a655c0470d3d32a632487350c89329e2c085850d5a329611d82c896432b9c64d8b2105912e4635b868117221a1a651cb571769324e27084db192532862018530993f15c42b18bb2993b00941fc869e990f15846434c9b85960b245978b37176132660af80e109b60782647c2fd191d321e35b868b0ada321a64bc60906521aba5aecb5d16c20d9264ac3650e020d7a649c6a101be0782648c59d1765323e11d835e991b11a45db4c8b884e12da644c6b70cf616943424c8797661674642c6550d09320e2ec85df176d32061928c7f82ba0d7263ec3e50d3d31ee31686270d460e5435b4c7980c6060a63bc2ff06020fec23f4c75804231ce033809698e304040a24c6f8772198435b4c6d829631ae0918129176931a62be857b0aee025c01486ac98cf01343574c6587ae1ada631c48f024a2edc5e88bb498c309dc1358bb098bf0f5435b4c5d84321ab262dcabd15992f0e5e18a0a98b32f0c5044c579786281a62acbc314092b5e56b890298a72b5c4804c5195ae23fa627cad711f9313656b88fa98972b5c47c4bf397e6226a5f3cbe7110d31265f38884988f2f9c4414c4597ce2202621cbe710fd2efe5df886098832efc42f4c3f977e217261ecbbf10b530ee5df885897e32fc44274c3997e221325f6cbed106530de5f6883097d32fa43fe4c3597d21fea5ffcbff0fc130ce5ff87de95bb2b743e84c3195ba1f3a5decbbd0f8130be5de87be97cb2f943d84bf997f21e7a616cbf90f392eee5dd878c98572eec3c54bb997721d8a614cbb90ec12f865f08750984f2f843a74c25957e1cea611c6b1072d308635481fc983f1aa40fd4c1d8d6205e260dc1a70d45306611d832502be0d7260bc1c5034d30562ef864c98271ac435a861d06f5304635a84c5181f18943234c0d83ca)) (q (ReplayFast.packedGroup 6 0x39ce4b08e729ceb257c73a4e67929e399a728c94d1ccd39a64a58e6899ef25247344e6b928e39aa67dc9451cd539de4a18e7699f3250473b4e79927e39e2617c92b185e2462661cc2f12392b5e4788ad699e723cc56b4c5391de314a678c8ed18a531464758c50989b23a46284c4f91ce313a700ce011899381e4718c4c985f30bc7034e0191ca30be61788ce9caf234c617cc2f1169395645c8c2f985e22826ffc8a5185f30bc4474c45985e224a624c8711891311e4378c4699eb33d46224c4390d63112617cc2f188533d6617886c9883212c6204c3d9092310261fc847187d37f66fe8c3c9877210c61e4c2f985e30ea6fec845185f30bc4134be3985e20aa5f4cbe917c530d661a8be2985f30bc4064de1902230be61787f49b5730bc3fc4bb9977236aa62dcabb18b530a639b8c2897bf1ce46144ddd9bba2f7c6f04dfb9bf637f467a8a6b1bfd396672c8e549cb7396c72b4e039c06380272cce5919e1396e72d8cf29c07380c6614e599cb228f272dce5b1475380e7018a389cb3396467c4e5b9cb633ea701ce0319ed396650f8e589cb7287472d4e039436380a730ce611ca1398e7318e5c9ccb399472f4e739ce639c273ace751c092b5e56b8e5298a7314c7364c5198a239ba627cc4f1cf531366268e7c9c0f381c4708c4a988721a46214c3b908230ea5f2cbe517fd30be6178c3297cb2f9456e4c2f985e30c25f2cbe5177930be61787af185a1dd46154c29985230943a64df99a8237e2718c4db1c6138ee0ca8e3a9c9300a47244d71881235c270bc1c91c2d39063008e409c570fec7154d2781e6349a658cbc9196135466a886a69a0f341c3534ed997a60c5276bc1c30d493b560de86a49da70f4435b4ed18a121a9a767c2110d593b361d486b49d971a0435b4ec989661a8a763c6470d693b1632786b49d8712e43514ec1896a1a8a611cc7b18453afe29c86ae9d7b14cc3574bfb80ea2fea75dc51d0d593ae61e986b69d6f06ec3524eb587b21ada759c5370d5d3ac65e785c89d5f079c3534ead875e1ad2654cca90d693aae0f086a69d5307943534ea787ce1a7a752c3e30d3d3a8e06186a09d4303143504e9f9792094a74ec0c10d413a6e007869e9d33146c3564e978a3e1ab274ac5190d59318e0968c629d2705c424e86a29d23122466083f9012d3a3e07c8144968b05240a2812902462d145da4e8d846a0d72745c07500ba0272744c5310d5d3a1e0338023012d31be6a08c6f0d493a162f085db176d3a0e0398083176134e65e4855298f731ec69c4e8197a20bba5e0cbc102ad39fe11a82c897732ee43bb4e079c0e242273ece07121539ee703890c9cf325444a94e7792a2255273ac96d12dd39ce4b689709c0b38144be4e719c0a25fa701ce03144938067008a4c9cdf381c4874e6d9c0e2442735c95112ad39a64a889589ccf25444ad4e6592da25ca731c96d12e939864b689769cbf38144c04e5d9c0a260a72dce03144d39667018a289caf38045274e559c0229426ffcdff14e137f66fe8a7c9bf737ec5414e539c0e244a728ce05130937de6fb8aae97cf2f9c44c4de19bc22a726eecddd15452fce5f988b09c9f18146334e4d966a2c9c04e4c7b870a31ec35a4e4b824e00fc6c24e49804600b465f869e9c8f1ad42bd84c50c9539165f7804d008e1abc34f850d0b2214c2721c6030bfe319c0a34e418c0617fc63381449c7f00a401585189c7b013419681449c771a9404181991c73357c0df4e3786ee0dac3224e358d420a6c05580c49c67060c66e83770c8938c635084dd09aa371435280f9008e06140d980c69c5f0eb435a4e2d9802018c0c7809c9c570fdc1ff869f1c53018404b4e2789022dcc23f4e258bca388e24b847e9ae31a845f784071ae1388631286b69c3f32345db84550905305e60b86a29c3b07140f34e1b8bca17bc1ae4e1981aa027457981e89c2f07140e586b70d4618943424e1581c20b22652c0df1949384e35b8e11876e1a92707c6a30936107426084b69c1b0364705c063012d382666e8afb030d34962608d24987303e434f4bf187c21a7a613c1cd09ee1a8a5f0c6b5060e0ea25fbc6a3176e323424f84b8977f116c22b8182977705ac0bb86a3098618945fccc8d09712fd66b286b697c72f8c4094bf397e62f9e5f38bf517d22ffc56e8bbd17ca2fe45dd8bb90eee1dc45df887310ca30d404887f097eb2fd45f68bbf10e62fdc4094bf5977e21d4620887317ea21225f1cbe316ce30d440a4be397c62ee43bb8bbb17f22f945de8add17fe2d9c3fb4bb997722f8461287390e6e309c3a486c50e952efe5df8bf1186e20944118c39107a1ba441f4e07920a35ec4834e059c0a1a9470386a712f6072c4bc4e059c0a1adc4bd84f512f1381e4bd8d5512f138164bd8d5312f1380e5108bc91445380670086a114960a8c5244e019496166c5244dff94da2f3c5374dfd94f636fc53c4dfb94fe2f4c5404df795562ab46fb8df98cbe1a926fbcaad1a822aaa6f0ca991bc21ad41b88a9a9bc32a6430e8a9a9bbb2a7c5508ddd1a7334e435b4ddd9bba378435a4df5976a338417a835e9be705cc0c24b8b8c8e2e2c28e4df1899e352a6f7c41117652c6e6708c649ad70d740a58361168a03c46b54b258d42030c05f86dd05920b345928b1b167a2ec26f6cc7b0c4a317a6f5c11102161ae26f4c9a50a1e) (q (ReplayFast.packedGroup 6 0x3b3c37b8cd4983f1abc34f8517183d3ea607981829eef00a47bb4fa7835e34da7d2c5d70bba2eda7d1c89f181222727d0c9b5040e26ca7cfc6a702d23aaa7cec6a702be3aaa7cdcc8d0d453e6674386ac9f2f1c4c2444f959b7e3e3a614c9b913952fee2138bfa97bf2f7c1ee8c289f27357c7c44f91887e34727c7c4850e3611fa7c6cb6117693e2e79b83669f1334dc3698ea09f0f109c5d94f85891211fc2ee8c8c9f07122438f84829f0300fc0548d369eff3cc40d58dc49efb3d942c885931a9e1aba7bdc2870d593de61fb8c9d0d5a3dde14380969eeb0a641528bb09e7719743298f3a969b072435b4cd79c92025a58ecb3317612b5603f8ad517622c7466b4f2b804e3caa587c6ad045e0d8c79b8b0f169a31727b9ce8301393dc658f8d5e9edf11545db4f6d8d463a0c698839317613dae395867a9ed31ab47b3c6af0a7e3d0264ccc991b953d962cd85990d420a7c3574db38d6e194c6d94f638cae194c5dd86a49917322c3514e8f808e3a3a7b0ccfd0d5d3d7e6048bd319993d567aa86b49ebb2f2c5d94f5b8c5234ea762cd330e4e3b127acc02919a6025a7abcc91195d3d5665a87211d89309e61386b69ea7169c6574b778d3e14345bb8d0a9ea3130c6468f289e9f144474a4f4d87ee1ab27a5c5e509862dc47944f49882610645d94f47965a34c2639cf2909021a7c64e8c729e8b1ad435b86a30c4a32d469d8c870b4e17642ef8caf17ef194c5fb4f4394a6295415682b117613d062868e88960f0a046dc4ae18d4e038479c4d3d9a7a35145708b070d713cfe04e8f351a6a1ab279ec04d0b221aba645c4a11915326664c81ab1a913cee35b81c90d493ce6353815f1d553cde19c833117693cd604e86cd01413cce041827101393cc603380f903153cbe0e286a49e5b1a9c0af80e11d5536ce5d48db29e57007c35c4f29890e1c3c2404f2788be3232792c6a502e6048c6eb4b718bf217f46464ec99d922dc47614f23934a07c44d34f21919a04ac4654ee38bd63b8a78fc0670d3d2e26351862b17123b2278ec6a11abe3a8278dc23f1de53c662738d670d4a075460d4f1799c2300c6914f1583da338a789c16703d12cd60af81e895cf07ac74f4dad9b5a1ab266fc6b71aa63b4a6acc6a3077e05ac6ac818b06e60dd46ad8cdf18362b9c59a8bb09e230c0c11d8c809e1f02540c14f0d864a08ec6e14f0b951a300c5454c7d93ba276c63e85250d75350e44f810f1139373e1018dce9923167c6484ccd999a350a784cbc71a193c0e0788f031e0f2d4c5da4ef584763bd2782c5eb1dc6386a781c0f11946306a780ce9d02623b5a77fc0931a613bf641280ad104531f64ee852f13b52bde57b8d4296e71adc35a869d0c4a348c3098d3a96eb2dd45b98ec296ef2ddc63e4efb96f23b225f8c69f17e21c447534ef98c4a378a77bcc8d09013bd611f82350d5e3bce35683f50a1a3a52778c2c9059a2cec6304eef82da062a776cbfd00d636da775c16d031137be20b8dee9dd30bc417c8bb49dcf2cb45d84ee597de01340238ee49a13342434f4b9d9a662e7465a4ee59b6e14343574ee384761ab2684c3f51a113b762d18edc9dc30fcc7124edf8a262eca6f5c1f519c5374e6e98deb17693b762d08bb297cb277429489da985b27044df8bbd185937f63108d3a99eb357c76b4c2d93a6273c4f389e31cde39b450a8a13185a30cc5318c4a9c2713942778e1296ff1adc27386a4964b08d45924da584763692759ce891d662dfc5c78bb2988b2fbc7444be39aca31841674dff851215f435a4e558d5e16442a48e8896bb2d7418c814a9caf117c6924e019392278273bc9a9136d2f5e4d489ba9ceb39d45eb4c2f985e39da73cc9291cf1381e703891a998722dc4684c439122228a61dcc3b188530be6178cc31c02395c72a8dff17c63112718c4df1c612f8e5f18cf4994f15ec6534be397c637f270ece1d0d4d2ee65dc8be4986b2ee461a4be997722fa256ecbb915b930be5dc8c2e99872ee46614e019772380272bcbb91cad39565dc8e549bff2ee46ff4c459772311267acbb919e937f65dc8dfc9b572ee46d54de1977237825f1cbb917c53b6e0ee8398984b07741004c2b868a00c25f6c34503fd2fa65f48bec95bb2fa44164c35986a2b726d5cdab105137866f0882897cb2f944144add97ca20ba5f1cbe517c537de6fb8ab29bbb2a3c6ee4dfb9bf62a22625cc4b1511396672c8adc9cfb39f456e4c2d9cb229725e1c9ed178539ee4f68e7a977b27ac73d4c319386275a730c9c313b12f565ea89b09ca7394c4d84e679cce398272fce671cbd39467288e5e987b249449c4ad791ba2b5a679c8dd19e52fce5f988c898832fcc4634c37986e31025f6cbed187936ae6d5880e97cb2f944074de197ca37825ffcab5157130a63a48c2897bf1d245ef4e5b9cb62ffa56ece5b14bd30ce72d8a589c07380c52b4bff9c06296a5f2cbe50fed2fa65f28be89b572f946d54df7955237da6eeca931bb937ee5348dfa9897299c6fd4e599432396273eca171cb12f0e4ff8bc29cf727f45e14c5993f63162737c9f918b1315e4fb8c569cdb27d462b4c5593e631525eac99717a9394e4ca8bd497bb264c5ee4e0593222f725edc98f17b539c64c68bda97b3262c5ec4bd793122f5a730c96b1cc1397e4b48e609cc7259c7314e6592ca399272ec9631cc9) (ReplayFast.packedGroup 6 0x53418c8bb515fe324c0c44c0d81be3ce42828c0c9f3f037c1d18f9f1ade303606f83a3074e36fc17e82ff0d5a38ac23f84d1099a3032816c15f05fe40b406f83a700c6025c64e8dbf1a96133481780fd0a0a11fa817d02f05fe352c26683a7205a018c70c80df03d20bf404b809d159e32741d18dbf031a060c575845d08fe3e7c7b08e1506a208c411e8b029ec31ab42bb8cfd1ec240ac357502fa05a0e9c1d18dbf05fe018c817845d1fd540be06f8063012e32746068e2d899a3892606c0df00c6025c64e8d4b181a05a423f8f8f099238b43514e1581be326c14e8e14a05b057c2688dbf205a349c1d182ff07e611fc22e8063030540b62828d4aa0570c9c02681491a3603c47ec4da986e231ec31b8da89fb33f641ae50298d5e100c7b35027899e3a4c0b58d670d4618946c48de2a04b18741b886b49e0f2d7c7834c178996133426384bb1c5e1a8c0318c01032e0272604cc8d1812305a7f4c6ad0a1a3fa2581c14502962b6c58186b8a047018c7504b6f8a82150c1ae4c6598f618946324db78a4e148435d4af395e63caa753c69f0b3a167c6f78ea71b6e10cc2898b6f19213d8611a823b1ec140861798bb499471adc3128eca9e9f1ab41fb8f4e96c32d84651501f93ba14b44ed4c3787662ed25f5c6a701b23aaa6f5c2fb1bd52fce57c8bb49d2705dc74986a498832f9c62088b317e62274378889e97d33eb45f4883f107a2fac61b4fb193de3ec44f8501d946a0a1451b501b950e325c5424be797ce2e0644580fd11193eb63b98fad0d5a0ffc3b84fad8ee600b43b84bf3915a2fca61bcadd186d3c8e7918fad0d593e7e2498f9e97072e0c5c08db69f232fbc7c85019850e34b280bc2831cfd318e7908c630d493ed635a84d11c4e12047da8d3a9a7b01f403b8e83164634f280ac6251c8d2efe22a8e90972f05bc5cb4db582be36d26b7c4591ade2efa809c9a503ee269a808c1f50206338a807cc8d173138e671c86a4a01b12bc5cccf5f18352b6668e8ad91d413e2e1178f8a972f01cc6984c679abe3b5264cc61d1c4e327404b8cff074a34ca776cf7b1d993b9604b80a116522bac5d84b1b96361ada797c06b030530e602683f318720fec35683f30d3e01ac1fe83f31d1f1a7c74dc1ef1d353bbe0788eee995b30242434b6d9d4a2db46db4db59b6a32b43018eab03d2180472085f91fea3a3c07e869f09960fcc24b8f8509aa3cba779c4551dc132b63928cac9a9b0a1473f4cad995a07a27cec2a1194d401e57f8184995b0cac747869f1b6a32b48038f9d200a1ab46a680f305fe05141ae804d047e1abc77980f3028a0134357850d17de0fd423c8ee51dda105464c84d50d4935366da832b1d1e1a7c80390050d5a3e742658d4d0d46319c6df8b9706ba08d435785fb191a3a142828cc098cf35346da832b1d1e1a7c80390050d5a0fd47ce84cb195a319c5e78b991c9e181474a814502921abc11b900b81e23e366e18f8d06c1319e3518db506563a3c34f8f9d0a0a319a6a6cf9d038a1354352500986c20cbc6b55007a00e36d46568eab2012072426a86a4a0131a8c35a832b0d6e3c146085007838a3aac26a86a4995b3e7465681c909aa1a92656c32b195a0a146da90050d5a15e473f86af0bf618142c08f9d0d6e401c80480f305fe0d946968ecd18f62d4c1b68c6d1e12345c35250098d461adc2c0832b0996309c8048c8d1b7e0d946968ecd18f60db47648f091722353273fc29f1cfd4026351832b1d1e1a7c2828c679e52349c64681450bf6319a803c1c509aa1a92802c2fd1bb708ec1ae4cad850a36d435a8cad1be215ec2c0829f0d5a1abc11d90030c0a0d741658dbf05f60f3435b8f091bb61a8c8028eaa9bb71adc35a86251bb6198c69d5005838a1354352500386c21bec1b250018afe15e476682fd0d593ffe356853f1de53ff635b8ec91ead3fee34f8def19622fc41ed8bb29ff32f1c6704ff78d6a39341398d2c9feb03cc7204ff399fe025a7f8cd3b0e6632d27f7cf97090e1ab46df8fc89fdb35b41e54feb81fa060a5cdc0f10315309e6a98c269fd30fdc74a4fc79e6a02742be8cfc9b6b1c946da4f7f8552353a6dac0630cce36d435a8eab03d2140426d84d50a0a13f43528f7f0d3e07a464b8c9901fa03cc0e286a303923de4244847f08d211846df8b97176e2ea41418fc69933062c0d5814a9b6b199c33880631d5607a428084db09aa141427e86a50392385c0e28db51efe1adc3518ba90cfe1a7c64b8c991fd23de4782847f17363d427f4c6a31a7632d45cb8c8319fe32345ba8e909fcf33fc2bb82ca9fcb0c7c09481489fc706ac0c54fe181f63f7e0788ce09fbb048c078814c9f2f3e5c2434fdb9b7e0d9a797cf2f0d453f666e1836105f23e327ebc6171ec6301a7eacf2b1a293f4e1ae835f06460c647834fd188be14547584ad195a21ae27e7c3871a593bae0788eea9f9b0bdc7e5c37f1a59339e67386a69f87177c7e14fc984660c9c1ae4fc79b6236d46964fc596420262784cf0918053f0e26186250c2e19427e0c9b50df226ca7dfc9a503f2269a7dec05d03162bac04e4f1f993a0fdc78f80969f7707147544c63919a318c4654fb9828e332c0918bb49f6f0ae415b8bb09f2b060c76680fd1f293ed65d28bb69f671fc404287f29f63277437f89da9f5f049c02081489f5b269428889a69f57)))) (q (q (ReplayFast.packedGroup 6 0x3c407d8bb519c20bc41b250818d421354352804d21013f5e18b83211769353e507823f1419324e63d86251a5941165978bb09eab3d5407090451e71430e7638ceb094a3aa607e8486a08b057c26a8d130d49309e07e84a303053d560af85b90b5a3d54613904501c23aac75486a521863b2c26f8c931a9e1abc2a2853f0d5a4014647832318062e6e0b98b9a9a9f1a8414f8d4e9ad731ac6b550c38d6e3d540708eab03d23aa435281c50d460a0c63d86251a5a140428284dd09be1a8417e8f1f0d5a03f429f908fa1321aba754c0e109aa3aaa613c0e1184e13f47544f559eaa057c65d4f559eaa1a8c84784d50d49423e070815f206d2b5e56b86b69eab1ad435b8625208a16b42da85b901c23d5484786a515af13cc56b508f8d6e423c8618fd6a11f1adc3128e17211e32ba861cc27211f13bc7544d4f9a9e1a82822c063208a2b82805c23f02be0c9c805908e97132e247648bb2a14f1ad425f90a6960f036c5834d598e52384c35290a51ab14076266901ca18326e473689d113c53eee7dd86a6a17f0e740cd809ca1771a9c35a8e1d1d5e1a8c0e490bb0d6d42f65e68b1ca1771a4480a50b98d4e057c75550b78d6a1a5485ac57b1a653fce836842f193a3fca859c1d70d7142c614280db059d42ae06d90ab013942be1408e869ab71a8c60d8d5b199a121a84dc43121353fc67f886b4a15b1adc2728d5320b62ba469550ab8d420a847508ae9059d3d6e35a85d91eb5371e6bd84931b8d42a611d828105420b2271fc32520052ba659e8b2f15d1415e69d84a5090d33fe04e8d3119fe415a667cccf013a41c674190711c7d2bce79a8af3012d429e35a86250d2632d2852c1d51aa61a8c27b86b6a1471a9435b83b721433c9458d4e29850638a284fc021012d3fe66df8c831ff20d9a819c5630ad2159c6dc86ac9f0f0a1406d82c8971b02145c68f870d453aee75d86ac9d7337e475c509d81b642746dd826d2065427616682c904f2359284dccff013942660268d1aa12f1ad41838d2ca12b00a404d509399c22c6c5968eb8a08f411c3535091876a1ada847c15f1a35423606c8eaaa1173b5c5b28d2aa113375c59f8ed69f83271c7e089c4a10f3d7c7c150858d42018c13e8f1ca10705740798d1aa1031a846c58f75054a017c7c94f1f9b7e0bfc17e847f0d5a0a0c78f507f9b76362a83ec47f1af6125c755507b8d4e038c82350799c9a09cc7174f699ed21a7a83bd0770d452dfe1da83bf16fd41de2168de2a0eb0fdc712501d9dc240725d5cbab195d38fe5d88e83010e3be26cdcd9b1c7d41ce0b38eaa9ea718947a9507180ea3be2837cc9d08fd30de7698eb9072230da5f3cbe711893e7e5f388c297d32fa47cf4bfb8fe21fcc7d98bfb0d4541b606e86a1088a038c3534b8b8ac62e2a806cc7b20192b560388ad49ab30ef46ac4f0396963c0a7e2c3f31f8940062bd90009e3313bc78c4c499b7e3122827d04f0d693bce2678ef29e3f0fec78f4f7987e63de27e6cfcd0d693b862678ee09c8718047214bb98c3a2ee2835c7250cf53e267c486a097bf2f7c34f50699d8e12b4241506787760f2a832c38d176130666df85e51831418e6fc867aa0ab272c4e69055138d418614182851951417e2948ed8993f327c3284b859d2e2e1474a4de99f7e37a4357505d8d6a17ac2668d32a0b71adc6a98c5ea02b405435a5059922a3a4c48b4f939f261a82594c09716520282820c6a302d6410282bcc7b074232d282ac9c51f8239da81ad0351b760b2416682ab18c1414e6fc8b1aa0a30d0435c4ebb9d761cbc74c4b258d420a7c350804d16493bee35186251df63be262bcf170d45316662c8c33142639b462b8fb113bd413e311856719694136158904c9df33be4351504d855a3b745e28bb09e8f2cbc7a34c7f864e31fa825c6b505063b32650c6af0a1a3282574cae91761412611d82810591406680c86b497432e845d18da6a08f056c755504589be1a82821c23f05912c9e7668b271d59303665c8b3b1635408e35080d92045396611982fd06cd2ef65de89e71cde28544f18e6d142639644ef8c551422396c6fd8e0394ca33bc7014c47988e30327e5c2f11f9541067418d30a0330bf480c4c4b919a122c4654c33942a39646198c4a9f8b32741fb86ad05023f1404b503f8ac215b45d94f2381b236d27dfcfbf1e461a7a625ca6318953d5e35b86571ead38a60108e28a07b0a142bb8d2c9d8b3b1435a503b88ca119c6ab8c8ca07318146464ced952233b46ee4be184fe2f8281bc1c503d140d61359033855e0b2a818c6b504d60e046964feb97de347270acd130d6d3d866468482a05f0a7c68e4fed864a3fb26b7c6b50bd616046994fd99a36052457c8fd8a017052407d900a985f325c1ae4dbd8d5e108420f8d890d76163420085271b792d860d68ea095fb2bf45b04c498bd63b8c68a4bb99b7e0e8c6994ad78cae32ba616c2ab059d407604b8c9d1c493cbe07c8f2ea037406c80e8c2c9cb7407472d4c4198822b5a679cc4119e53eb67d68bb8986b3eb461a4dab9f5a36aa6f0cfad1bc12fa65f48c4895bb3eb456e4e7da03a39f25c0cb811f5a30ba72cd01d1cb137ee80d8dfa98872e046214c4ba036312a619d01d1865380e80e8e02981b2e0444a4f9f9702225a5f3cbe7115d40b6816869f1f3e011c1d182f105f2057c60680fd18e2) (ReplayFast.packedGroup 6 0x310e0798c78a213111c88450f9850e430487c86ac9bd344c433d4e6797ce33c4751893519e633dc7338e5320362b7461f9013114e230446b8c4d21b624c467d8e5d1ce2403c4e08e611176235462790e1125a33e47398bd921be26fc61989d51bd239d473c8e071986310c61d8fad0fe21fcc214842b18f944ce32985f90cf544c62fd8605176d44be0a48dd7225b325c8314faba08242240998faaa2573d2c1b78bfd198a1a9c7b9843d2253302c6af816b1e3a34dc59c813309aa3ada893c4dd0d4d38e66df811d1c4537f65db8c831bf933fe85284ef2236020c67f511b9bae446c71c51258152049c76b51238bd615dc328512181f60dcc0c14d7d8d6a2ecc81f8d7c961f117c34f4deb81fe37aa7b6c5e707ee3e3a5cbc6a302d6074c7a58d3118362e5c1b78e3b07863db2866c04d21994476635911d17692f0635686b702d6074c77780971de63f1c6028027169601cc03b819f03422cfc5d88b1f1a3a2b640a081331bae2f041e086b9176a0bcc5874fd18bbe18147e8511f82d6074c7798fc7025e37340399089163e2ec25dec0d3177944761e08dd6988f03e46234fb38aee1ab41428c6901e6425418180291b96035c0698e4b06c6047c090822f15a61ae282ccbe719e23a8c80d8add187e404c45388c111ae313486d8937101636ac61d8c43117a235462790e1126639a47318e051812330c703892f1cd63974738900f1866437c5ec8e7319f241647d9893aa2372c7c0998d1ca23305ac0e98ef3026a375a88bd03b1aed445607c81852227011c69b81b31b0944462ff8b710d5e3a3e2438f29090203f434f8c9d00923a3a887c2331a8944366bd80f9188d3a6e0118e9a967f2cdc62f8b3f16723a8259bcb37167a3a825cbcb970d45442e353906d22131ca476851078bfe390c35781b31f11441661f9012a1ef1ad425f90f6a207272c6a7510189aa368c35250ff999234da7dbc6b702ea06ac7db8c5e985330a46a750fd9eca3a227acce351eb143ee0908bc0995b32b435a50f98a963e2469b86af0bfe391287bc6251fe135ce35b8d731d9619543188bb2a18309cc13e8d5e985b0a5c6164d9b81b60acc0378dbb059d3f5e7eb8d02a13f427c6cd80969cdb39b486050f59876310a879d06d088e3aaa7cfcf9f1bb943c62c586550cf543be5748d30a1db0e341378d2c9eaf1adc3468f56a1bb0a142bd8d2c98cf0dfc1c08c6b18cd34a60238d28a153036c8544c59867e08c41b34de997ae27446f489e917863162694c15d1a51315662a90dca1a343446ef50eb9ce2403a63fc23518fd43a62bc853f0b79439e62790e0a1cb2c6c1bf8bb4a1c72f6486f4c3d8dea3ad274ecd370dd63a725c0cc6b176a0c640a44bbd814a34da623c04702892f865f086b4a0ab1ad413f90969bd337a482a5013a026311a6a7cd4f177930ee8098c3a97ab37a45ea4e779bd239da73ecd4f1cf92f5e6f48bd6a0b341648098b809ca737a47294e07a0b2381a679ccf320b230f2870d059123d437e6f489aaa1bb353c5084be797ce23625f4cbe911553dd65f388daa1b741644904ea3a0b2248a807cde9135930266f489aea183353c5094fc19a9e285280dcbe911513e7e4f48f9ea18f1adc05390c69867353c4e089bf13aa279c7378bc31866406c5098fc12181426e836909a999b05ac779c0630315368682e85770d693e5e6aa8ed09e9705ac6004de5871a302c041906d1da235546f24cad8aee347a6a1c66d09ba19c426f84db09aa3104352804d024e32f4090814501fa03cc07d80f918d61a7c6a18497195a1a8c7a58f970d6932b63528497195a1adc2fc8bd10bfa2edc0b58da109963bcc66086b5199a0e24604900f1e3206bc768906d053e3a8a6d0c6a502d6125c65686b70bf22f442fe8bb700c630046d08b71199a436c1c4900f1a1e06bc04180731ee9436e03186b5099a179464c8d3f20da036478c8ed09b43125c6d086b5099a17947944da18d4a018c24b8f9707120dbc7d581af01b63e227d5c0630d4a05ac60d8d31208238ec59c80ab1d3932b6656837f1f2e1a8c0b581d31a62018c600808300e60dbc6af8f759eea3a727cbc5f917a217f45db8b7109762e4c7cb8f290d5a36fc0318c9d050e3de47d580d701a6373a660c4cb198132b62fe85f90d6a13342f28f4b1a7e32b4351816b03a6306a6a1c4d50d4a1374620804d028a03ec09182351f193e7e4e58c599a9e3162625c07b01021ae2620c04d0291399607990989c1f1a8c35b8ad709e6383c6484c3597d2404c82c8de91a9e22a445f88d7189a24844988cfb186a30fc62388a711762354627891f125a33e47328e71135a1a944ae8efd1ce63eb45ec8c3b1356310c4df8cc3139e381c4f48e79178639d45eb89cb18b3279462c4d758d4a05d435280a71a5536566ca8dbb1ae936561578d949f7f2fe43514fab9f561ab2679cbe719e63efc3528c411896237a7dfcbe71e4233ca5f3cbe917ce22a47df86a31f3e350c4594fbf97d22f9c6e088a89bd337a43568fbf1b421aba679c8d919e52e4e5ca8b93191a3e0a86cc4d50d4d2be60a2814915f23e325f4cbe92027219c83688649b433684809869ea1af11ac74050d59b7e17947e450d385420322868cced1bed433e5d78bad1b4d3f6619382351fb1433614f8d1ca1970dfc35b50c99d0a3d82863c0ab1aca2ec41c08c5ea18b)) (q (ReplayFast.packedGroup 6 0x36c14190371ee644ac6859128a1db1a947a583a50d4a018c66280db16b12ce603184930e3a35ec59c84d50d463bbc84084470d4a05ac662818701fa03e41b7869f07e643bc8768dad1bfa1aba6d6c5911b5943b635285790d5a0bf487690dd1abe0e245c08c6b176a050475b8b5f200536b634f86a305063c0c3568fff21d236fc7538d2d17de0e245c04f0385fa406411d8fd2a1df0dbc35186a502d61adc1c18ce103a63b4c8778f029673124c6bd84d50af61a8c77790810d4a05ac662818701f20dbc1d1839f0d3e37f43578cfd191e376c18c84df176a2ce45ab8d0ea09f018c26a904ea2bb3cdc35c833b22b937f611a8bd8a09f036c35a9139092635ec35186a502d638146668eef180e03ec6d086ad1e6a3ccc039904f0df60bcc86d8b81176a3cdc01f80430666379a827c6a51b76376c0a084df1b1538163528f7d1e961ad42bd871d1af640945dc8da1216e357426f86ad08f611d42ef90d50d5e3c1464b8319064619ec6fc8e05209e43c43298dfd178e3fec11d8bb51b020d7c5aa82c11b59381635286b703a6428286fcc9720052f66026832715f1436e1af8d8f05e62e02751c2f306bd3c0605d8f00a0a73f740a28c970646414c33d513980c644e2807cc6b1b093a6e74d869e9ebf40946df863f1d5944e626a9138a10303ec1b68182a273036c35191390d4a05ac6628187181242047af5141826634da7afc28316b13c0e35186a502d63c0c8458ee8a17f1a94351816b030e0dbc6058d5f198a03e434f8f7901f603f423f84891b7e3c0c85f84df16b244a41438e830d5a343c2f08f5ea103132c2238ed109be3554840507f9aaa2c6a840c36f0d4a42043514b978d460e0c5cb50819f560e6c1c68cff9abe3c0e35186a502d63b5c8458135025e3c0c1b24b998d460e7c7e88b98a27313543519139204a3d2c352513981b644e46d086ad0d4633fc799908099ff368435686b5099a42dc86a815f189e40ba89cc4d501b61a8c35291391813057c81b51399b421a8c35a84cd01b63df489c86ad1e6a30243528f4b00e63ccc6278af70d6e33fc6dd85b720fe373469981411e0933fe35a86af01f21a7c7e886a30d4a3d2c0b58f3500e63ccc2668ed119fe37e433d8c970bf608ec6dd91411b9a386a57bc6a50d46074c57b4c09999a135435251398d6a133435184470af642dc65a85df09aa1a940b59139199933c66c28d37024606e458d4c5386ce04ec1af513981fa03e407d869f07e6122489c8f9720193c0605880b91dae3c0409b8f049bf71ad425f8cac9cfb39f46fd4f759eea314a5f3cbe719e12fa65f488bea037406c45f4bdd97ba30225edcbdb201d314e6298ea299e333c47514c5198a2436a626cc4d21b5444e88986a0a20f441c35050ad89de42b2855d0ab0d4145ae8b586a0a273071489c4dfd9bfa1ad288ed11d0d4930de61b86b697172e2c35a507fa0fe1a826cdc0791b35424e84986b6a10b09cc8424ad5959e2b52781c17d1e05438626a86a6a05f40bc3504c4f89be1a9a7ccc57b1f3144fe836913e977b2ef435050cda19a1a82876d0ed0d69420626f90809f0f15dc7c34fc38d163f0a658c417196137ae1918deaa24b4494352510189b6440274ece9d0d41350e64b8d42a0e741cc3534fcb9f961ad27bfcf7f0d41404e87b86b6987f25743528efd15ba30fc80988a71176235462790e1125a33e47398bd921be406c45f8f7511ae314c751893519ee398c7028c09189a436c4988cfb1cba39c480789c113a633cc7288e53186230d25cbcb970d493d1635b86a309de1ad42668f4517823b4271dcd551e3238ec6984b5980c632dc1b784d50d4a137c8948f729783189426690a71a76321c2378ec897ef43c433d8bf7207d447e35286ad0d6e018c7998f4b03a605ac79a9081167e3cc403986af19a61a7c88f8bc09b9f129c1c88489193a025c04d80d701a6067c6e78e809f7301341938fb895ef1a9435680630d463d2c6d1816b1dde3bcc07e80fb223a2d04179839118363eac57b8b5916322c8c2448c9d19a945ae6dd8f1ca2d303cc036836f030543ee3298d22a2b719548ad4dcf9b9e056487d4b398d4a05ac7418093010602ac78e8d371672459e0998eb69f571a940b58faaa2cb17748b1c45f08fd421e07e80f91a4e1a7c2ee83f3210d2fc622a83db17e1458664b867aa21f1abc0268327221d457e60f8c5c99831184660515d86662ed28adc58d0cf545667b2867a996315d46584eff8d6a133c6aa8d671dfd4556031804722aa3cc28abc5dd1ebd45560d68d36a2a736fc17f8e22a2a341b406c8ed0a22f1abc88b8f28a29f1294794502f809a40ba5fdc27117f545366b38c0097571adc3128bab1945452e0da86a49df33a4c6b38ef89bc303f407984829f6f06d47db511580d64452642c6b7083a36246488c849f833a4c0c98fbe9cdf39bc7e04b679c0a30226b1ce931ac536ae6d58b671bc145266c98bb0a28f03bc0b9818a9f6341b42218f331e392f0e0e88de69cf739ec5e18fb113cd3bfe6008eff204a35728a1c4ef22861a8a8a2cf790d3d450e1c4810d1e31450635a80631e96409464c8dfc97f7021c04f4c35986a30cc5f28bfaa27f09fc7434f99850a15dc7cc513d9d263be289dc6b51a66349c674513982d640327c8cf651f2144de26a86a6a26b03f47c14fd18c2e3f4261dc4dd0d4d) (q (ReplayFast.packedGroup 6 0x1bcc0b181590d4a1abc11d8367067e32ac5f781311b2645842fd9131191a392468a8ecf013e07cc599916aa2c31abc356867b1aee3a245d78517191a2edc7248d149957036c3568bbd1d3a347479586b901562b5656a809e9893008c0fa8c48a0c71ab47ad86b70d4a418c6df82f320ae34ec07e84a5201e3ca465550638d5a1a94831804d04660d9c8b08ce0a0c71ab4357906319c208ec1b34fb99b421ab489c84bb1eb630ec0af86b509ba3b446aa84ed09d61adc5528ab118b6377c6fb8ced189e261c379816302b244b449d8cb51a6631ec31584a9094a36fc2ef8fb919b23d942c886af03da443a66cc83f0d6e137446f80fb00c61a9472589c70d5a3c8477e895d124e08ec1b3833f19b21a7c568804d03da2ef479582811a292b463f988b31b82406c46b8add220a229c45d88d518a224c467d8e5d21d6439c4968cf91ce6438c4df89cf1eea24d467b8e6316ce27044ea8cf31ca22f5473084bb0d5e27bc568880b1f5a43d46618e071cf239d45eb89cb1a9e407c5db845509120fbc1f88c7c95a312ec66083f322622edc219867b0cb637ba66cc6ad008e008c0fa8bbd19b22b440084fb99b7e1adc3529139214237e47dc85910d5e013411983671e2e458619b80f1201d3ee66df867b04760d9c7fc8f17066e17ec0788fb90d5d30ee61d850722c138c627786b50c4a12ec7ad8f4517ee0d0c3338d86a2c330ec2db9160a11f3ca434f5161a2c20c8c07d86b5211e40948939099028a311c33886af17de1a7c67e82fb06ba338c28b8e54a11f44e435a84bb1e0a34ca8b0c0630d4a44e48b0908f1c6130a664b8d68a11f16dc61d4e318d6a12ec8538c0f204a19946df85eb1be63c5c1af823b0d592e2681d8b88a2c3261c61d844300c641b47be844908821a9435a913909761adc89385b722c207640eb8e3112ba44b449d8927116644e46e0901b0d4a3c8446b8f75126a33dc7318efd15ba20fc88288a711762354628893119f639745ee90eb1382237c873892d19f239cc87189bf13aa1adc5528ab118b6377c6fb8ced19e639445ea8e610d6a12ec6d08f5b1a661ab44e38dbf0bbe43544e786af13de423c5e380f11fba2edc7258043203e367c614508f8d6e338411d835ea2c344e425d8c3b0886018c8368f7d0892110435286b521be38c681286170ce219946f98e311e2e1a7c8b08d138b7640bc88b51619b7e17ac1af823b0d59437e35b86b5097636847ad8d33196a1ab486a8c7b0d5e42848318df919c2437c33d4c3b8d6a018c61d80fb19d23684356832303062d0c11d835c98771a9461d8063173644b435a91390976458406c8f231a2607a47be86b71aaa18948478285190e02747648c8b08d2301c60a8bf6a11f1ad425d90a7181e199478b8e16a2c344e425d8ed11aaa13bc26e86a50d6e018c35a91610aee1ab42d890b7204a37cc6709003063208ec75150b79eb642dc0789063211d42de35686b719c242dc80186fb1c8f0c647515063978e3c948989062a16f1ab435b8ce104760d7a8b0c6b70d4a1ad48b090251be6338470b8ec7094a31942438f2901fa1a7c0c281b51b89385e6df85eb06be2d3611d86aca2c31ad46998cb521aa31ec35790a10b2237e48b08f0498771a9435a9139097615ec031913b0bbe30ec5a680d90c32301c31a8d1303d21adc6aa8fc11e76385c2ce902698771ad4223857b227212ec031913b1e0a0c8c3528b9b1da230ec6aa84ef216e391c8128f2f0d3d2d363529015169a42da723c6b70d6a15ec3528dfd1c8e1abc1e08cfd04763a8a6f9c0f11be53a8e6708ea31769391e35a90a11e4a31ec7638dbf0bd63f4c11d86aca16f1ad425d9015216e357486a86af0b223c1464b83230cf637e4850512d89aa1ad489c84bb0d4a05ac8968d7b02be313c7238063199a3d2c7778c0701fa03ec09c8da10d5a3fbc142912522a23ccc69b8f711a39449635284bb1aaa13bc82b91250d6e36fc6708dcf22393fbe352816b1c8e018c35a8c071b42333407d8eef0976313c65a90a718f612ac35b915119c2447a723c6b50976111c0318e471da144b689c86a5225a3fbc3574e478956301c7234fef809a0c9c7f7849321323f740a480fb046a3e327f7c6b521aa05ac25d8063199a301c07e8d3b095e3fba86ac5eb21aa1ab2896c5910d4a05ac35a9139225a38140318ccd1e62301c34f8da10d5a446435b8f01092616440a08135225e067406d8fc69e0312ec35a86251e0a34ea88cc6a5199a03ec0318eef19c2400c64b90632231381689685910d4a05ac35a913900c6381460390149c0b44e425d86b500c6381424986a502d61adc0e9818b180e42dc7828f01026a44ba896c5910d4a05ac35a9139097644b4277908100c633347a58f3122a2301c07e869f18123f1c7ad90a71da235440ce80831fe6446c2448df908c237a2840d139225a13bc35284bb088e42040e28ed0a25b1a940b586b50d6e074c0318ccd1dde301c07d8da119c244743568391200644b458d50818d4a05ac35a9139097615ec031913b0316301c7828141026a050c897513989aa44e2827c53f1fd144e689c84930d46413c0318eef210235ec352816b16721abc026832720563104116823917023ebc09082f10712379c64a8afd1a1d2ce689c86a3209e2ce46bd86a521da05ac798869f1e960dbc0318cc501fa3bbc78186ad07ee) (ReplayFast.packedGroup 6 0x18c6f990b70d5a2f1c64b83270d5e164467e853f0b7a1a7c72282b501f23a7476981ad03092f1e2498d7b221a0d8434f8cfd046a1aba85bd0b706320c8c11d8ea2a16f400c6d082fb04760d726d0c3371fbe31b267bc6b512ba44b449d89271876124c46f86a51e4222cc89c8dc11dfa2b7441f9105114e22ec46a90e7125a33e47398cf700c6368435684bb1eb61adc6bd85b101b635ac64b8319064e0c8c33d86af216e33c434f823b1fa23a8c5e38bb7175e16d46bb4d6b9af61a948018337065e376c11d82fb1ad533de4ae912d1276249c45991391b82406c3528f2111ae3dd449a8cf71cc630ec24988df189a24c467d8e5d17ba2f6c4e08da1138e274c35684bb1eb633cc7288bd51cc21adc5528ab118b6377c6fb8ced1af61ad469985df21aa1abc4f785911e0a08ec70b831906463a8c1a090df178e03c47ee850503b22edc7258043130e367c80f90e3137a26e44e7910298771a9489686b5227212ec61d815902c61bcc0af8c4f1e1e18942778ed1224e41b4220844900c63df47c08ba9204a185c33886651be6445434f8e490aee169c2d9863d0d5a32bc6c391171ea20d0c1198bd306ce0bec8104e498d4a44e425d8c3b02be3c3c2778ed120da1ad46279127225a05640b186f300c63df47c08ba9204a199433886190c2e18946078e490b5e32ba724c5eb0d5a36fc352906d222a1a7c0318f7d089211042778625097639241a183cf1bfe361c07d8f150b5616743578b891aed39262f586ad1b7e08ec1b34ba9897613bc768844720da1ad43128da11eb6429c69d86ad0afa169c6df85df1c622fdc1b38667046608bc6c386af175244c46468efb1c92312c04f4f0f9e1e3ee435b9139187644b462884dd01f61a942238063204a37cc35a861720da3df422484410976057c62786f302c6056488a902f1c961a7c1a5833f069a3394689869f0d4a4094031818502ea3a4c30b906d0d5a3c540f986af22d616ec140851719562fbc7448ebf0bf640ec7a88c830c6a39245fd8ec098a31a9403190251be61adc0af86f319c21374817c6b50c2e409483680631efa112422084bb189e1a9488a869f205e344e2f586711a2540be352906d222a1a7c0318f7d0d5a16ec817823b0d5e0d9c6df91170bf63d42787cfb90b6e368489c84bb1eb63ee422386b7154a2ac462d8ddf1bee33b435a8c3b225a24ec4598cb51a663c3c26e80fb0bbe36fc4ae89271b82406c3528f2111ae3dd449a8cf71cc6057c4c38b6719e639445ea8efd15ba313c41f9105114e22ec46a8c51126233ec72e90eb138239844e389d31cf61ab4031906d0d6e058c0ac88df1c96439c4968cf91ce6438c4df89cf13d22cfc0ec8cf11f4e367c02689b90d5e27bc4e58e6f13ca353c736901f19062f7c6d590f51986381c73c8e751cee380462a8e5b1c0639f259fc0fb18f61ab483680631efa057c62786f302b21a9459f90110d3e2ef45f7804d02621abc6c98cd31bda0d342dd91610bf644c46468e49013e345476781f3163937b6356823b06cd2ef672586ad00c62ef469b8d85014e06e40d98cd31bda31940c28b11069a2d247ea501181f6018c0239011004634dc6c28379014e06e45d88cd31bda2cbc04f4f0fa27212ec65a8c7b1a6636847dc906d088e1adc5528ab118b6377c6fb8ced0d6a30ec0af8c4f225a24ec45991271b7e1ab403186b70de6058c0ac86a51e1e07647fc80f102723e2c68e8d37014e02ac0548cd31e562b5435c4ff98d4a018c35b81d9138e057c4c3895d124e370480d8f2111ae3bf456e883f220a229c45d88d518a224c467d8e5d21d6237c873892d19f239cc87189bf139e3dd449a8cf71cc62d9c4e089d30d5a33cc7288bd51cc21bcc0b181591c96367c4dc89cb1f4e013435789ef1a9e407c11d8ff899e303e40238fa79f4e3612787cdbf00c63df435b86a5214237e433d8f0f009a08cc6788fdf06cd3c3e35785fb04763fe2831c0f9008e33c27dcc6b7154a2ac462d8ddf1bee33b489c84bb0d6a30ec0af8c4f0de6058c0ac86a5225a3b446aa84dd1f72409430b86190ce619c4831857b0aee15f431e86ad00c63c3c07d82fb19c637ac7258f150d3e1abc28b85b518b231146554f0f8d4a018c6f98dff1e1e0bcc5da8bd3191a3d44243869f01fa011c8074f0f84760d9a831d0250976057c7688d55130e1bcc0b181590d4a1ad4831834b067e37fc7878ec7094a3ca434f80db22293c3e35280fb1c964094671895d1276249c4598dc120363c8446b8f75126a33dc7318b671dfa2b7441f9105114e22ec46a8c51126233ec72e90eb1382237c873892d19f239cc87189bf13aa13b42758cf31ca22f5473084bb0bd6176431a86ad138e37ac78a81f3139e1a7c35789ef0a2e018c0c28e9302ea3c3c06d8281195645ac5f78bcb1f423a2475e89b90a8e272c81d8d4f1d822f9463e842517653c3e0c28175137e273c4e089d519823c3c5db901f1a9e272c4dc8fa122d5418e35a8b4d1d8e129463284871e5203f434f804700d636140da8184969b36fc2f58b4d06cd37fe3528ce1066e03c40b981231be6403c0598ed69f7330ec0af86b509ba44e425d8ed11aaa1adc62786f31b423d6c3568fb90af637fc2d89063179e011c01181f5189232cc8a78d3a979f1a9407d8e4b00c61ab42d88dff0b6a036c81780db0d3e1ab417d8bcf00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4e89686b50d4a44e47a6836f088e41b404b809d08863e0467b8b9b097613bc7c986ad05fa40647fb8c930342357c69b8f8b1e053e4e89c912d0d6a1a947a6906d09de111c04b8c9d06de110c67b8b9b09763e4c5878dbf05e23ba423f8c6b063203f40a54b0f8d4a2e6c7fb8d2d1fa60b0c78e4f93812e327435a8f4d06de33dc5cd86f31f2636fc1788ee918e611fc6358bd301fa051c6468047161d3e4e04e8ff71a5a324c6af8f93034234dc35781390a7e062c7228e930bf618145fc503d80c640f4142912d0d6a44e425d86a5173633dc6c786b71f962ed463583c11e9a0dbc76a8d53039216dc7684ed58d4a3b548498d5e9e9b1ad47978ecd1f2a1a7c17e8f4c9b1f13742db8d8e9f17056437981391f16062c7958e9300f6378a6c7d1390d4a13bc25d903d09be44b4768815f22a2363c35685792199363e5cd8f030d692e5635a8b950d5e2e6c67b8fcb1afa2ed46358b8117a60c646e2814b1b1e400c1b2869f047e1ab46df83f7207140f689686b50d4a2e6c6bd903d0af23c0c356503da27212ec896849301b61a9461d86ad1af6137c866c731050a025c64e86b519ee2e6c86686af207a36fc1788ee918d62e045e98319029640e672290391bc140f635a8ff7207a412c7e9836f05863c7261dc6a517361ad46bd8f02a25b44b461d80630aee1ab489c86a50c76190c32082fd173633dc66f913f1af6323c06d85770d5a3f2435784ef0af615f425d80971d0e327434f8fd119120d9478b8f630ca6062c6468de09913325c18c8c89176a194c5e88e1e991f35f4647513fa27e44e42bd857d0aee1ab43208cdf09de190c31d806309763b448a88c73181236d47068f7d1d0e11a464e869f22c62fda89fd13919be13bc0318cf71736169c89f8c031afa328a66fc6b70aee1ab42bd864300c615f46be913f19be35ec6474cdfa27212ec06d86b700c635f467b8b9b013a025c5a68c9d1da211fc85280fd03063ef41b7839f19be3034822513f8aee1ab417e91390a0615dc356857b227e1a7c0318ff3213641b467b8b9b0c8618ec2be84bb18e611fc713846b08d203f422f8bb709f633140c1818b1f7a2f4c1b7839f19162ed474090bd207d30ee26e9139187644b48918fc39af612ec03184ef1f8618943528b9b19ee332470b8651180e2eec7b18bd31e2e3ba4163835e9c2f1a940318cf7173635ec2778fc31b7e17ac3568e171e0a08ec78b8f3706323d8c6fc8bb5030e062c5aa833b074a04d47678eb715de02a47954cc98d4a12ec0318cc919ee2e6c6bd84ef1f8618947be90d50ca240946038f2f17763d8c34f8bd31b66433c78b8ee906be325411f8d76a1ab018c3528f7d199233dc5cd8d7b09de3f0c312863f08f611d42f590d51c2e3c1435686af18063c5c79b83191722328c7b18653176a167c0c3818b1906137c19d83a501f204d40a08ffb1f022bcc8975123a27212ec8918c3b09de44b43529151227212ec2778ed102be137c0318fc30c4a3df46048db503d2401c33d8f3b19e219447b18c83191a1a7c0c38b75074a3a42891cc3b225a1a940318b9b0a06111c0318cf720da3df489c862509764514328912319ae1ab4329867b1e2e325c2fd8e58987744b435286b71876018c664cd7b09262e5435784df092635ec5cd90b719fa1a7c07c804719923a725cac04d064e3f948629098987744b489c84bb0d4a137c26e8c3b20da111c031914519ee2e543288c7b223e1a7c8aa9062a23f1a9435b80631afa33dc5cd8f291ef211ac23f80fd08be060c8508f51074a2ee46c28bd3012e01345da86af1d0233f41068367027e0d7a5cac6a50d6e137422380631afa33dc5cd906d1efa13ec224844109be12ec6df85d90bd618e466b86ad172a2f4c13f913f1e6a2ed404b869f06fe327488f83b106de435c7de818b21423a4c6458d851bc63b0c83b8bef009a2dac04384650d5e355c5d891311d7a2f3476f50d781fa314c244820d21ad30ee26e912d227212ec35280631876423c6638ffd0ca142863528cf7031606d40d590a09ffb31ec8a88b9b19ee42942528b1b090e3ca407e869f0316011c0da8d84998f44b403186b70d4a35f470b4e599cb21aba847d139225a30ec25d84dd09be423c3524d7d973633dc670508f80c61adc5cd8cf719c2385c3288c7b169a3b4485284a520c6423a5a6c15f1f19385e70b86f3169933de07d836d030530ee06d900780c6451266bd06d097617ac2ef8c830d5a323413f8cd6a28b409431f8ce91e5e03f48a28f8e9f1b07240f4512d89aa44b2804c35d20120bec7c680f1200d44b68968503187544b689691390d4a30ec35a84bb19ee18942778d7d204a185c6638ffd190e3b2464685a917553ff635a86190c4a303c23786651ff93d567aa85bc998f13bc35a84931af612ec66385770d5a018c6f98ce306320c8c11d8ea299c7124c6bd910d20061a7c6d080fb05f642640a2818519c60d743578bef1776145c2fd8e54998f1ad460780630bd637cc85b86ac9afb13bc35a86251af612ec8538d3b0ada158423785df1d9235f46638c9121e214147188c2899ef137c61d913919ee1ad481286a509261adc6bd8ec70aee1ab40318d6b1be60c64191823b1d453b1e81286b7092635ec35a84bb00c637cc85b86ad0bd63b1c5e38ce101f60c8c84c910d0d5e33f434f4bc798f635ec24986b7204a) (ReplayFast.packedGroup 6 0x3b5e06d8f5f0d6a130c89685e50d4a3b5c7968d7b1d3603f46748d3b1efa2ca433d84df1bf20d3c0af915518c93a6e352912d1af63d7c35a8ed71e5a130c2f2847f01b62ca664e86b50986179404b8b29050a33ac07c81390d3e0fdc356827b1abe137c69b4ed79ebe1ad4261912d0bca35ec2bd913a9ebf35ec8968f5f1e5a12ec76b85ff16e217e4357804d1d36036c64e8283012d3a6e7c2848101fa179c7d286ad08aa3a6a76bc0db1dae40940c180fd1af644b48a28f2f0d3e3de47b68f7b1f293b5e06d8ed69e7b33dc3528b9b225a062c0c1836f1e793b5e0af86a5225a35ec7af8f2d0976137467b8b9b1efa19ec26f90f9012e327483e80fd198a062c74991551dae13bc3298d7b06b2444c649869f22ca3efa8aac0fd031612ec6aa81ad22aa3b4469b8f890d3e110422486af22ca11542a291171f4a2ebc6c1507da0fa3e146978bd32266432c5da4f5f9af644b435284c11ebe111c0af8c911da242942778b9b19ee441c1f98c390d3e1abc07c8f2f0bfe062c812836f1e79441e0af8c910d4a3d7c2608d7b09be111c76884ef19ee2e6c852912d220e03f40c581831daa390c0d981311d393b561b79025225a3cf6352835521ca35040da867b1e7a051a883c4ef0d6e3e147c78e2517a6179c5da86ad050e3f3265ec4df225a1a9465e8b711f0603f4883818a997b1a947be84ef214a137c8968ed70cf640948a290f91f293b5e3528cf7173644b46fc8ed7184e0dbc8724c6798ce1a92872c6b721ca32f476a4ed78d6e3e145e990e49ebf057c3534db18d6e3e1483e860b22663cec6d88f5ea25b018c89686a51dae368c3514bf38d462fcc60d4f8d81b23e3276bc6a5225a3b5c7918eaf228e1ad4796913d01e6368c7258ce9187a0a1463480d90aee034c06b86ad060642540148b5d023e3d145698df506460d741b28b0b20a137d66fa822f1ba530f66a486b501e633a47d484bf228e2ee48538cb518f630f4191835d1b9606ac0da82bd18bd30f635b8b5d1bea0af461e513d89ba3cb2757c6b5098a3abc89e85910d5e1374732513d8d6a13148799147227a39940798fa91a921abc67490151aba1adc85b86ad21d20ad461e832306f23edc6e54c3d8d6e338461e8cb8a27b1ad426284dd1d5f1ad43538e1d1d5e44f485d4f2382ba44b276bd12d0d4a3b5c06d8f2296a70a142778c93097645442388ec2a10b03dc1b68c789e473ddc3568f2302ba1a9c8428cf7228e0bfc0798b5d176a3994357853f09be43fc7228c970cce0d9478b8b531bb1421679184dd0d4d2de65bc90709e4703647bb86ad1e46059c06c81e9038e451c17f8f650b26164456c8d1d210a408c35780451c1a06b464a801d030e0db48ae4f2382ce03640f48eab1e4632fc34f8d891cca03cc7b3902917de43fa6c4c4dd1d553b5e352912d228e3b5c6c4815d05fe0a142bd856f200243741b68c7b190a3f2c6708bb506320d92642c6a7097a1adc2778c852202378a6c4c0db225a3b5c35384bd088e057435291471b121adc2778ed109be137473280f31a921abc889869f1f8611f47ff4fc39f863c0a6c4d14705fe137c26e8d7d216e03cc1af83650d5a43fc11f8c971c89324626e86a69daf44b476b8c910b221abc0b384dd1cc9324676b912d02ce1a9417f8c910ade437463d80d9206d34e6352816b17e6366281bc4bd03d240dc0e48d55190a378e6f18e931a91324606c816703d232fc34f83f302ce43cc0f481c90d6e36d465f869f1922355425e84331a7236246428da921e134e60b381e9197e1a7c69c90251f5134e626e8d391cca144c3574c918822105c6488f54997f13747f14ed7a25a059c06c8eaaa25b44b4796500b809a402a89ec1c9214a44f27f1cdc501f23f8a5f9c6a5071a2fca89ec6b70d46189430c8c07190a44f25f9c3891abe422c5f98ed6a25b018c896504f85f2413a896d12d0d6a0a0c65f504f85fa413a65fccbf225a1ad467b86a5173640f489c8f271e9a35ec2498b9518761ad48278d2d058e3f4a5cac4bb092635ec5ca86b70d6a33dc2498d7b1efa37f43578b9b1e061ab482790e91a5a3f4c16184df0d5a0fec68e8d8117de1a7c75384751ffd3d367938cbf225a1ad467b86a5173640f489c84bb1e9a0dbc76c915119e130ee17e8d2d04763f4a678d13909761374768815f172a1adc26f8f4d204a1ad467b8b9b1efa36d40f48dfd0cf633c435786530d3e330478186ad1d0a3ffa793c0db0d4a44b479384931af61ad467b8b9b207a30ec8278ecd17361ad41b78f92a09f1ab46df82f11dd231ac18c8c411b8a1abc827869e9e4f44b435a8cf70d4a2e6c89c84bb1e9a0dbc76c91511e4d3b6635290a509de1adc7e58bb518d60f0476a4f27a25a1ad435291391e9a0dbc65f8cf7173612ec79386b71f962d345da8c6b1da20f048528ed49e4f025c64e8f7d0d6a44e47a6836f204a2e6c25d84ef1da2137c0af8db503d219ec8aa86530d3e3e4c6df8c731e4e11fa7c9c4df1fee34b478e82c31fa532fe28186a5207a44b435a9139197e13747c94cbf888641b425d827f21821ab47c48d370d5e011c29f869f1c8a3fa47bc85fb0c0a3a146468cbe9f27110c352906d1f02111c89686b519ee2e6c89c84bb1e9a027404b836f159e3e4c35b8fcb1afa2e545da8c6b02b2058c37983c11daa3b640ec86b9161a086c75a8e4d1b21)) (q (ReplayFast.packedGroup 6 0x1a9c0af8eaaa1a3434435b512d84fe0bf47664f5f9ebe44b435286a301e63332896cf2d09763d7c89686a30d4a018c6d1512d9ebe44b435280631e5a36e42ff86af009a03cc6a48e430366137c74e4db99e5a44b424b8f5f00c63cb46dc8d630d6a03cc67580db18d1358e3528d631e5a391426f84dd22663b4485284ef1ebe1a940318f2d09ba310c812916901e642148a38f3d21ca426435751339ebe03cc03186a502b603648998f7d21fe3ddc7f18ccb17de3da2722cf5f0d4a358c0318f2d225a41b42218f770d5a152c26e806301e6057472290fe9ac7358c89684971ac634e42bd86b51ebe0a142bc86ad060e3b341b7836d212e1c5c35290371da2429427786b71f9a0e046338c6b0786452281bcf5f0d4a34e4142857b0af21ab484b8d6302b631ec2b7806301be40da6b1cf5f0d4e03648234d399ebe34e48128c429a7344b469c84971ebe44b46b18be102ba3fd25f0cd3917c2455c76884ef0d4a42947af8db9225a3ae4357804d21053ae635b85450b2218542de867b06860ad475c51579ebe03cc6dc8be1225a1a948ab815b1c2a1abc0268d1a9c2b15142c886150b7a19ec06f867d1c29358e26e8d399ebe1a9c06c9046999701347af80f30d4a35240d58327029d2f867af906d088e411a6dccf5f08fa36e2899c15b226541ee8188d5f1d3936e60318db91ebe44b4352907b0bfe3fd43578117009a390c0c584df03663a7283dc6a51ebe44b42f286b5228e36e483d85e70d5a2f8476890a509de137435b80f322d23ea467b902521ca1abc0268ccb176a09fc7e64be19b723d7c89685e50d6a179c35680d91eee3d7c89685e50d6a179c356847317c241541b6836f18f634e427e8d631a91455e0ad8ff49b731a9c7af80d9208d34e635281c51a7141ee89685e70d5a179435a8f5f20da41ec13f84471b7141ee83d8f5fa25a1a947af91570d6a17948a98497099a3e34351816b00c6333460380fd1a7e34cc69d8e25050a3fcc7cb85e5099a125c07e84870d4a1a8c0b5806301f603e426e869f203a356c806908b1fa202c47f286ae9f1b455c35a8f5f225a17948a984cd092e3e347208b711d513e367af9157225a1ad42f29153092e018c2668f8d226632b48128ce91e5e03f434f913b1da2430c14280db203944ee8ab86b51ebe44b42f29153092e44ec0318cad19d203f48128f2f0d3e3db435684cd1c4a32748368281012d32b63528f5f22ae44b435a85e522a6125c7c6913300c613346568d3f1d8a34ec26e86ad0c4a45947f98ed120ae129407e870f1d1e1a7c35780470b22414a8b2d12d22ae1ad42f28f5f22a6133469d84971c4612048b284a51da13e368968f5f22ae1ad48a9849700c613346aa91511f1a40947978c270d3e3db480e82810d593e363528f5f22ae44b435a85e522a6125c89d8063099a35548a88f7d1d8a34ec33d82851f32189426f80970d3e1adc64e901d1f1a455289dc6b5099a15ec031913aa2a71a9c06c8eaaa2af0a0c35291571e5a454c3518ccd01b62d628a9d12d1e5a3d7c8a985ff1a861aba8a9d15300c644d4797869f01b63de289ac6a51ebe455c0318f2d0976454c89a9133193a44b424b902506da0dbc26e8b9b223a43e476884ef21321abc872c5910cf637e487250f9a0da110c87c8096a23b1a948ab8063225a3cb424b8f5f0976454c89a902517360dbc1b68c9d01fa05f407c869f1ef23db48a886ad09de0a1c17e86b7013644741bf90ad1a8219ec2c886af064e08cc6708368a26b44b435280631e5a125c6aa91511ef21a7c26e8fe2a2a7018c79684bb225a454c3528f5f225a018c79684bb226a41f48998497204a0db45cd8f8522ca3b4406d8cbca2cb03f4352912d00c63cb425d8f5f226a137424b906d088611042248f7d21fe19ec02680470d5e1a7c2a2916508aa35dc88b8baf1f493e1625d84971c463e145c98e250bce17745e986ad176a0a1c7e68d2f0d6e13bc68886531ba144d67208b71226941f60318f2d097644b483e9153830603f471191531c4a179c776507da25a1a940318f2d092e12ec6aa91511ebe40941b684dd1fc62e6c7be869f0cf6459426f90f920fa03f48aa84550316072479d86b71f823e943178e1ea2af018c352912d1ebe455c3518e1d092e132c0b58cc5030e2d2c1b79086a2af018c8ab8f5f0d4a36c48998c9109be43cc1f9869f1e62371402381b31d3943ce7af8db12266455c260912d092e43cc76880db197944ce06c81e89b6344b48ab84971ebe130435290f31aaa3b440e481df09ba1adc7f18f7d0d3e0fcc66091651b62309c81291331f4a3bda8abcd4b1ebf018c3528f5f0d4605ac6bd912d0316061c07e90251696455c35a85e5216a3cb42668e251a7e121c6998d3b193a0a147f9809b1c1a025c7cb8c4f15ca356c60d900d025e03e409d81391f56422c58085fd1d62422434f8b1f0a2a34f285ac6b509a242d28abd1571e5a132c3528f5f0d4605ac0c3836f031604e406d8c0b1abe137c69b51579e5a1a947af86a302d6061c1b7818b169635ec896812f01f21a7c8438b970d6e455c7bc906d01b23e5c6f28cf4a2af03f435286a302d635ec23f91570bce2fcc3568d55050e45445ac50878d4a1a8c0b58447210e2fcc7cbc1c51f2d455e23f91571f053d7e0318d7b225a3d7c35a85e509863b5c5b89111090e1ab407e8ce91959) (q (ReplayFast.packedGroup 6 0xc9435b905b1af642d4823857b1ebe35a42498bea9ad335ec623869f00c62fac24b8fdf1ad23bd41b0505b9ebe0c9482d904709a2018c85a815f1e0a442282dd04709a2416c85190b50d4e4534768505ba08e111c83690b8a1471adc85a904709a23d7c03190a302be44247ef8d68a213349c0c150a38d6e428c85a904709a23d7c3538ed12212355435283b70cea0f2c6ba829b054e2ec482d83811ab9428e823844720da42e285acf5f064a411c2bd84d11ebe38dc85a8d7b1e0942d685a80d9208e13447af836b204a428c80a90b520da1a9c77f8ed09ddf359c6aa86a31dde3c646988ad322b9428e7af8325208e15ec2688f5f1c6e428c6bd8f04a14742d406c90b520da411c26890251ebe0dac6ae83730d4e3b448858d55214542d685c90471ebe0dac81290b50d5a15ec2688e370bca2ee460c8d7b064a376a60ccf5f208e15ec60c90a70d461344223836b204a35741ba84d50d4a302476886a30d4a05ac5bf8e3a9833411c268857b1ebe38dc60c8d7b064a3c1260cd0471ebe111c1b59025216a1ab42688d5d0af638dc1b98c191da244246aa90a2a08f036c82386a702be2faa7efc18322423f7a823d04715b235ec7af83251e092b667af8ad9186e453482385eb0d5a17943908dbf00c60c9483883cb18de384459a815f0306061c8908f35031e0d940788c569c233d7c1e580631aa244dc75086a5036e061a838cf5f15b230dc8a690470bd61ab4390806305360a9c0c390711e6930de7af83250d6e2b6461b83cb09aa384261bc2a11ebd317e7268b2f18bd2b667af8375208e17ac35685e51b7e018c56c8d55166a30dc27384ef0d4a1a8c6668f3319fd30de6aa837506e6018c61b86a31c2613943528f251aea313c71a9092986f1adc1ba83731dde3cd46708c371d06313c59b5093a1262ec256ccf5f208e17ac3568c1915b241047af8375208e17ac356872100c63b443358af71f621a8c7a990a69f633ec489b86a495ef411c3908d511ebe3b4456c85eb15ee16dc8534ad98d6e2b645a684d50d492b6682090470e4235447af90470bd60c9435685e51b7e2b6411d836695b33d7c0318d1d00862b6482386b706ea0dcc2f586ad067e33841a083c721c21a947928f1d03b23caa57bc4d515ed41061e48f5ea08f036c8234b7f9aaa384c5bf9040a08f411c8398d7b0a0a2faa839d04720e6018c6d18f5f18021a8c77282850aee3e647068c730d5a1a7c64e801f004e11ac23f80fd08b2117c6808dc9030633740c58f51007e04c409b902506e62bfc59a8bd31c3234ec5818bb522ba31ec10182f31d013b9660086a3208e41cc0318da31ebe38dc719818701fa11fc64e8e0d01422bac7728063064a3cbc1e5869f07ee3de43568c0f2122334a772c06305360a9c7724c01a08e41cc0318da318020a14706809d193a11fc07e8ef3031e2cd2600d04720e6018c6d18f5f1c6e38cc60080fd08fe3274050818f1669411e83980631ebe1a9c82386af1e9635ec2498497064a311c34f906f16be0a142bb86ad1c7e2b7c60286a31af21a946d083cb076e321c35b4da1864a40941b583731a7636847104d7989aa1a9a602ceef012e30148908f35004e01dc8ae4adf807e032456f8d7896bf41bc3538f4b09263d7c6bd8325188e1a7c24b90470d5e41cc0318e3719fa0f2c71f8c6f1fa22d7c3518d2304764022691c0630d6e348c6078cf71e112d7e71f8b5f1dde44847868bb4990f1a8c27786251fa2321c7648461191a343487d506f85423d7a838ce9320e13cae1388f2b0d7201fc04f4f4ba08e1a9c83980631b463d7c1928f4b0d4641bc8608f290796384c7be8c4f1b02445c34f4f29a18241bc7a586a31ebe411c353907300c6368c812836b06e634ec63d862521c2428c6aa8f7d189e3b446c08441089216cc794869ea1830a847af51178d4e3b4422084490b663ca6794846108d21abc7e89131222d41be7af832520e6018c71b906f0796313c87086751d421a9469986511be60ef477490c118f60ec2837d0731ebe018c6d1829b054e3b9671b8e33030e3b9407e906e9e9741cc0318da31e960a1404b8c9d08fe03f466691370d493d2e7af90731c6e3d2c89b86a4a08f3d7c0318c4f1efd41ce26686a702be2faa82dc6b71aaa416c6ba8d64a16b17ac85a4da39b461a9c06c90729b4703cc63c8da31ebe411c267857b1c6e2ee47718c809b4703cc823857b1ebe133c03185e51c65411e079904701b21a9c7af80631b461a948a38cdd18f2062c6cc902506e60dd474981750d4612fc69f91511c262c6a69fcd3f1b461a940318d990d463d7c0c58e9318f20dcc82380d90d4e451c6bd8723064a340c7d98c6d19c22d3c5a986b696371a8c25f84ef1aaa2c6c8498c7b176232d469d8ff1179a0a14356903f212a109c2398ec09a7f411c06c86a71b461a940318d990d4612fc7af8c79204a33748368d3f18de35641db8b731da134fe7af8c79204a411c06c86a71b461a940318d990d4612fc66e8373228e179424b8d3f1a764544312907ea08f411c07980631ebe368c3528cdd18f2062c6cc86a302ba0c947af8da30d4a018c634902502ea0dcc8a38dfb1a053d666a88ea09bf737ec35684df1eb1429e812836b214d3d765b68f5c9a0712fc812836b1772429c68186b69b47368c06c84d5208d368e26a86a69ebf3d7c26a86a701b2) (ReplayFast.packedGroup 6 0x5ac2fd86a31f6a330464150afa1c236d47b54b9d993232c42678d6f0d5a08ec6998b9d1c36057c87086a51b2a05ac8988cc10d4536567b68d9499332eb43574b6f9eda133c6b786ad04760c0c694815d01e60d7434f8e651e0a05147fa86af1a6632c46538f65017a3dac0c586a51b2b05d47af8d949e5b3cb434b8ae09e5b3cb426e9025175a1abc5b784cd1eda036c031901319321adc26a86a520c21ab479a90af209208ec140869f1eca0a5c14e8fd11f8a326c7418fbd1d161a8c07e8f5b09de122477d8c8d2262194c33d5061899a036c2f590f720c21a8c7158ccd01fa11fa64cd02516de404c7b680db00c632643568f35215e412411d82810d3e0a5c14e909d1f8a3a0c7de86a301fa3f847ed8f8e9933316c8128b6f202622cc46f8bad13de1abc2668f6d01b6018c5528ab10bd641747f88c99050a027404b8e2b185a31cc6cd8acf08fe2e9407e91311f7a427411e823b138a3dbc351893b1b8243dc25684a521a230fc8588b2f0112022c615802f008e31c46c0815f1aa130fe7b68cef01b6202c53089271eca3dac26f86a5107e2d347908987187d3dbe66684d50d49404e7b680db00c62c1c6e5815d01e61ab40a2905d007e010c142809d012e2b3c08e835d06ca08c45828de70d721a8c6cd9012975b3db406d829f1a9a412482e86ac96df133406d8063204a179479f8d331a7613747b680db00c60a1404b8c9d1a9a1abc2f284cd16de32642408e2d174a03f47de8bad05922e7e14e8c9a975b17fc2f2823f06b608ec30a8c47028a1ab434f8d9d1fa22eb45db4b6f8d5e17fc06d8063050a025c64e8b870bca2c1c63a811902360474356869f028a2dbc2868fd117de18547598d9d173e2db45d68f6e9b2b365435b4f5f89aa456c813d0270d49423684e86b69eeb235c7ba4f6d9eda1a6c353815f21193db60318f6d1ebe416c35a836b1c122c9c85186a519ee0f2c1de8ee899ef0c5c77450a389ae428a593c2a11ebd428e03190a320b61ad47af836b1c123db41928ee9077a2c9c1e550a3a0b61ad414190a2a11b423435350a38d4a2c9c8518d7b1ebe416c35a836b030603f467b8e09030e3cbc34f8f6d221238bc63d8b51176a0c7483383cb07662d9435b8c4102921abc5f790d920f20fcc5e490650d46383c2608ad70ade3a9a5e4cf5f20b61ad41b58f2f0d3e0fcc67b8e091eda38bc5a88bb5063a0f2c1d990d918f6060c07e8bc91d3e383c28b8ce716da13fc7ab50798d6a0dac0c380d920f202745758fde964f0a847af506582de4192851cf5f20b61ad41b5818301fa061c797869f1eda36fc8518b2702d61a8c7c783f705fa1ab2593cf5f20b61ad41b5818301fa3cbc34f8f6d1b7e428c5938ecd1a4e349426586a30d4e339c14286fd0d5a3ffc19286af009a35147a7854b201535161628d4499cf3d7c82d86b506d6061c717819119cd3b363528b271ebe416c35a836b030603f40c38f2f0d3e3db46df90a31d9a30747ef8b13162e3ab260ed05b05061ad27efc6b519ee0dac70481871c5e2d445da831d07960ecc7ef8c1d18463b6c0bd4fdf832e027406c8cb70d4d2c9e1508f5e9d5b1ad47668bb102de2bac3518f8f07ee3274356828701353b3635a827320f238bc06c838d0d4e442c25d86a29edb018c7b68f5f064a416c35a836b1d9a3ab40c18e0919ee2c9c1e58f07058a314a593d05b0d6a33dc7af836b1c12061c0c18f6d1d9a3ab463d8b2705360a9c1628bb11a0a314c0ba86a71fbe300c68b86a49edb018c7b65067863a419a7b6cf6d1af6125c6a54f6d9ebe416c35a836b030603f467b8e09030e3cbc34f8ecd05422c9c75690a3050a0dac143827d0d5a3db42a585e70d463fa40b783890d5e42e45d850a380c63d7c82d86b506d63ea285ccbb50636419a884d06d1ebe416c35a836b221242e48518eab0886110422480631efe060c0c38cf720f23cbc35780fd1baa1a7c5f781411ef2164471c912d0d5a14fc2868f671d7e3a945b686691fae36fc74a8e970506348460b8b6908fe12446db4fd78d6a0dac0318e091d5a0d9463d8fd718061adc8a68da69c733d7c82d86b506d642e48518063030641b47558f2f0d3e3de407e82831d9a305c71c8e0aa17342e4223815f0d4d42e68368f5f20b61ad41b580630306061c09c90791baa110c85c4dd59a3a34dc14d82a71ba941e683c86b49eff3d7c836806308763dfa7ebc37f1fad44267af905b0d6a0dac621505ba0b635ec884849317d5442682d8d7b22121a9c06f8eaaa2133d7c82d8d7b064a311c34f9109208e15ec24b8d690d5e401467e4d699ebe0c948848d6920b635ec823857b00c642d46f9904f092e3a32884d10920b635ec2498beaa213411c2bd80631ad2416c6bd90b51ebe0c946f98c470d3e442435b8e3d0d5e33f4782823b18221a8c0c18e1d01f6125c6ae51099ebe0c946b490b5076e0a841e54d69a0b635ec6b4910909262faa884d0470af63d7c82d8d7b00c642d41928c470d3e44247048cf71fb21abc67e823b1ab93f6682d8d7b221201347ec50a3a0da111c7554d699ad21a9482d8d7b2146124c5f550a39ebe411c82d8d7b216a13442bd8325188e1a7c86c8e3d0d5e33f48518f050476303c68286a305f63bac6aecd6d05420f2a851d10920b538f67af905b1af60c940268e3d01f608d457c91099af6125c5f54d699ebe)))) (q (q (ReplayFast.packedGroup 6 0xb2c590903506ce02f46dd86b71e1236141588afd1a1e13bc6514d7d9eda3cb41d28e7f0d5e2b3c267869706de40940c58d7d1dea0b241658f651b2a3dac35686a50b0217ac66281750ca21a8c6dd8c9b1656336a77ac18b1afa3db479683a51cfe1abc567869706de0db41cf9025047e08ec77186ad0b020fec77a8e950d3e142c0238f5f1b0a1adc5d68aff19c135f67b68f2d074a39fc3578acf0746409464b85ff0bf618146948e9906ce13543528d7d0d6e359c5dd4e99992e133c34b823f04763b8c356858107f63fa43288e990d3e2e8c8868e27226134a664b815d1a5230bc8028f050d3e1ab42c08f1a975b062c5d6817509aa1a92770c0fd01e603e4770869e959f1a5c79683a506de40947b6806301b6027404b8c9d09ba2b3c0be8b991a320b241658f6515d23dac33d84df1bf2459c74e4d199eda036c80b86af204a0dbc34b806301f21a7c7e880f301fa38b407884cd06da08fc11d8ee31fd21ab46f0847f0ac614348708e9717de3e442018ba71ed619ec68c8d1d1c3e2edc27c90ef052e2de25cccf6d01b6405c35780f90d3e3f441d28063012e327407980fd1c5a133404e83a306de325c2fd8b9906ba326c6bd80731f3612225cccf6d01b6405c35785fb192e03e434f8fd1074a018c04b8c9d01e603f4716817d01e2133404e869707460dbc1b6823f04763b8c7f486ad1bc211fc31d8571191a35ec3518b9906ca302c0398d551fc2300c6dd86b71d9641341674acf9eda3cb41d280db00c602741b78fbd19363b8c11e8231047e062c5c386ad202e1abc2668097159e327434b83a306da0e7c8128e29226e1354352816b1c961a8c5828c47068e2eb46b3862522b6322c64f4c4780c6062c352816b0d5a3db406d90170d5e1334623814502961a7c5f78d9d214214347f48e89171e3be474b857117192c167b680db193608f4118869702b20d3435c8bad00f63be289bce931eda036c80b86af099a1a5c64b8db50bfe17ec30291371af644340a2814b06ca1a7c01f8aff19c22c147f48de70d6e18ec6b38fbea26f036c0318481191a44dc85f4e299eda3cb41d280db00c602741b78fbd19363b8c11e823f03162e1c35690170d5e133404b8acf193a1a5c1d1836d073e4094714811b213e1a7c31d90330ae2143474b8adb09aa44046e58347175a3be48ad8b8c9b971a940c58dcb028a31b48508bef2286322c7594adb992e17fc6e58365028a2bfc56d8ce122ba1adc03d80771df12eb67b686b7175a30b45f14f2d9e5a3cfc3798d4a9e7f036c03184dd1e7d365634b8f651ed6137c352823b0d2e365279fcf2d064e0c6479f84cf0d2e2d1c8128f6d160e03f407980f101f22ed434f8d6f1dc21ab411d904905020bcc629829d16aa2d2462e4b079e5a0c9c3578f3f099e1a5c64b90251eda062c6b786ad047641247b28f6b09be1a946cacd95222632c434f4f3f89ba3db406d80630d2e3cb464b90251e7e04d458386ad1e6a08ec824828105963d9414b829d165e3dac33d8df91b212c1e5838f2d064e1abc79f80f90d3e3f4407e8063099a036c4058697204a17ac82e83f708fe0a1404e84d516953cfe62d8b0711663cb403184cd204a1a5c79f832713de1abc46f8f6d01b6325c5528ab103163334351893b1b822e1c35689c51fe2417487b82850d6e434404e80971f7a30b484e8d9b159e2b8c61f8231068e347c63284d50d4a392c8594d1f89aa347a5c3cf6d01b6018c79a823b20920a045758b9e999b333426a86a4960f3cb403186f3099a409434b83270d5e3db406d8c97160e03cc356818b1fe231ec82e8285170e31d47de8e2b0d3e143488086a321ee1adc84e823f068e2eb469a847721c22fbc2018d1ca1c32db47594d358d4634d48708b4d09aa1a92870cd550d2e43846a88b610d4934d60f48c6521c2347e35284df036e3a8279fcf6d01b6018c1a984cd1e7e347c2f28d33050a025c1648c9d053a388c64d80fd1f79347e7b680db00c63cfc58380f30d5a062c68f8d3515d62e7c7c34bad9eca0aec33d8df91d693cb68128f2d1af6352c34b8bad1be235bc24b8f0509261ab4699823b1bb6370c5a18af9194e02c405b84d51a8d329e11d8ddb16862be46e18d4b194e02f405a84d51a8f1a945cd8c6d18d635b4809c17d1d6d2eb67b68f2d1af6352c34b90251016018c06d84971e0a13342498bad1a66404c62386af050a1a7c7e8809d012e32745678d470d4a2e6c5a586ad0476376c80180270596370c5a18af5170200fc8ae4b4b98b6249c7b68d7b1a96124c46f86a51e422f9c49a8efd15ba257445990251a660a145d689ef0d5e34ec2488495092e2a945588a610a0a137c4c3883f220a2fa446b8c4d126239a47318b6716961a8c49d8dc121ee1adc8688cef1ccd2d2e0318f6d01b63e040398083199a05ac6dd8d8b169637841648043201a08c45e14d479af613546a54f2d9e5a1a5c353815f1a953cb679686a702be352a796c0db1e59307e6aa8f6d1afe357c16882af0d6e359c2778f469e5b13740318f2c96932d2460f8d4718253cb68128f2d1eda133c6b786ad04762dbc5a58d2701f236fc70d813909be2c946e68d3709aa0a743528c131afe357c1be82cb16562fb48af4b6f96de062c64c869f188e057c26f90e122261a9264ccc99099e35bc356823b07e632c47e88b9d194e3d9485786a51b2a) (ReplayFast.packedGroup 6 0x41d47b68c5b1e821ccc85486ac9e833d0487b849301b643dc7a09075064a44347b682a1193a316c8588d8d16760a141648d4d1f3a08fc11d823d0d5a018c2668c430ac63a7c0c28dc709aa452a74fc6af0d3e1ab428683f71d2e03f407d8de1174e3a7c35184612262352c7f590e09d3f1ab434f83f70d5e143404b8f731d3e0274610807d184a00cc0174c9da0ea0f1c6c6d0f720ea0a846c68325079543de7a08d7b1975363606d8d8d0d6e1a4c83a836b06ea409462d8f6d054242c414282c91a9a3e7411f823b0d5e1ab4031856321ee1a8c04b8f73193a2f3459b8b3d21a62fbc2668d3b0c42011c2cb869f19423d245bb91309b1b036c62d8f6d20ea0a848588d8d050a0b246a6823f047636043564f4181b6018c7a08ae096133ef45d84f419e823db462d828520ea0a841678b09099a32947ce86ad1c5611fc07e818319ba3ef481283752156359435b869320c2134c3524b099e823db462d828520ea0a8416782c9161208fc8198d4d194a3e7411e8f1302ce1abc3568e0d1c3231d404e802b003a1a7c2868b031f7635c475990e1178a03f463c8cdd031640941ba818f1aca1a8c35b869321ed2c0e079832516053d0603186a71eda316c142907505420b2411f8d4d04761ab46c0c6af054219dc33c84df1a3a36045f78f410d3d3eee30382350d5d316e0318c5b0d4e41d47dd8dbf0bca3b8c6824fbb9f761a8c2618c5b0d4e037c7969075054238dc654866f09c619d476286511b2e38d48168c7b18c20ec2654c4c318b61a9c06f9075204a0dac6548d070d6d38de79684d70d493eee62d86a701be3cb47dd84d70d49316e26e8f2c9aeb35542728d749e5b3cb4353815f19753cb67968c5b01b61a5c7b6907505420b2414084cd1eda41d415086ad0bd638dc797869f1f8a018c0c1912101fa03c423f8e2d1af63fb262dd07501e6133434b8c5b1e2217940318e3298b703cc83a86ad0bd638dc63c4f2d8d2e41d415084d50d4a13347718e371e5a1a7c03580f9008e061406d80c903660c940a34f2d84763b8c11f8fe91e592ffe5ff8c5a9dc30c646364f2d846a1aba80ec29f009a03226a5c6af0b2e328283ad0750d4e037c79c507589ba41d4353815f1a9541d606d806320ea40742678f2d1e5e1a7c0c1818701f603c47708b870d5e32c474c8d611fc2349c6bd8e470d6e409c26a8cb70d4a1a8c78b90da9c8f391c8044fe19dc203c407d86971b7e314c7f08c030d6e3d7c6b390271b5d35867b6901d1e5a3cbc34f8fa90d5e3a6465883f3030603f40c384cf0d5a16046b085eb1d7612542488fe916fa135465b86a50d4605d46de8ef92119409e32a8657204d41d680e8f2d20ea018c5c584cf1e5e1a7c0c183f320da1abc2fd86051d323f42836c18301f603f47d486eb01be133c34b906d009a2f646bd910b09be35843528e9d0d5a35fc5734b8b9dc2018c0c15075a03a3cb403184cf1e5e1a7c0c18ee107e62e1c3578e990bf618147e8c0f101f632dc33386a31e2e32346298dbf1bc12e1e7b684df164940767968063030640745c3813d1a952e1e26e901d81b6407434b8f38a03b036c79c8f2d1e5e1a7c6218063030603ec07e81871eda036c266901d170e1ab42f583f708fe37846bd8bd90d5e3f44286907517160a0c04e8aeb15f6190474a823f173e410a57dc2831e5a3cbc34f8c430d5e3f44031818701b6060c07e84cd203a2e1c35685eb07ee11fc6bd8de115f634cc35184691c3e2f4c77483b118f63f4c328823f0ac6333a699c063196d2e2e7968f6d00c6036c0c180fd18863cbc34f84cd203a061c5c386ad0bd60fdc6f080fb08fe35ec5ec86af1fa241d42868afb171634cc30c8cd10d4611a470f8bd3176a333c11f8dc30282317c84e86b7229a3be45d590691fce3e1c14e904c98bf05d457686a509b23a72667cf2d00c6061c06d818301fa310c797869f099a2e1c35686af0a1a17ac1fb847f1d263fa4870828517de100c04e8d3709aa347457586a5052e0a746dd81b7035a13e46678c5e99a3018c65b4d3398b63cb42668063030e3db406d818301fa310c797869f203a2e1c35683f70bd603ec23f8d7b17b21abc2868b8b154a37844f78fd120ea271445988df156234cc142809d15d63344351893b21ee370435b90d1213a30b461f823f059e135487082af0d4a2fbc2018d8a99a3018c65b507580c617ec6468cb70d452f6611a8bd8a03b407483a8cd09e5b3cb435380df1e713cb606d8f2ca0db1bac06f906d099e1a5c11a8bd9009a35ec88584df1ac23b443528e9d183e1ab2796c4dd1eda3cb41d28e7f0d5e2b3c34b83a306de0db41cf90251afa06040be8ee101e203e434f8e9919620b241658c531eca3f8460186b709aa41343528c2f0cf6137c6fc8dd706ba0c640a08135176a3a748978b5715d235546518d0e9baf133c6bd812f1a4e375c31c8d551d9530be77080f90d3e03cc74c8c531fc21adc0788c031fa20fcc07e84cf0d2e17ec6178d7b02c604e469384df09123a7431c8f81191a2bc47778eca9afb3db479683a51cfe1abc567869707460db41cf90251afa2ff402f806b02fe1a7c65883f31fa234a426a86a51d320b2481a8f65017a36ec35b867b201e2f2c8ad865317a22ecc5f88bb69d3308fc11d8ee31fd216043564d299eda39fc357806b0d3e3f4402f8697192e17fc6948e990592)) (q (ReplayFast.packedGroup 6 0x36fc7748de108fe2d945ad8d7b09262f640a48d6d0d5e2fbc11f850d1d4a2db474b8b7b1fd22e9c898504ba0ea45648254f65a2b23de407c869f01e203ec07e90750d6a3ea460b8c9b1eca0a7c3578f0b1b7e0bf477486ad16ca2d6c1fb850d1bc211fc7118d7b092635b40a4823f17de3a5c7448ea5174e2dec8984f0ba2b241d48254f798306456639690750d6a456407c869f1ef23c2c07e8c9b06d637e41b790251eda19ec26f84d51eca3e445c18b250d4a36943578f1d0d5a16342868f5c9e171cb483a86b522b205f407e836f19363db407980f90d3e3de478584df09aa2c9468e8ea10d4a1abc7278d5f036217ec1358b5d059e36fc7b08f469e1741d435a836d22b203c47858ff515220dac5588aa7192e43145ff8df71bba03e434f8f7901e622cc6da898701fa326c6fc836f204a3db4530892719e63d9414f906b0d5e27bc26f84d511be17ec302883f0d4a25747d18c631dfa406c7ba88d715ba24d462691051cbe24c44538e531cd222ec73188d516ce439c4968e6b1cba43ac4e08e611e86029c69b8bef027204cc8028d6d1b261ab411f82bb057e35542868a531d4a34b46df8ee91d2e2d8c5d089db176e2f7c5bd905909963782696cd2d1e0e0d927a1c92719e603cc4598fa32036318c7ba89351cbe394c4e08e611eda0a7c4f7829720ea1ad407c869f1ef203c407e8a611e8636ec6308ff71b7e3ba45b189db1866438c7398cf9127a3d8625d8f609fef03c435a8ff71a5a0e3478383870d462f4c5da50c5a2b23fd483a86b506de03c464d90750d6a137c26a86a507823ba4862813920f5456639690750d6a326c0c5836b22b236d464b8c7f1d263db45cd86b71ace137c26a8b250d4a1abc6628175036a17ec30286a322d6323425d8ec30c5e449c889814b176e1a7c6bd8bbe973741d435a8c9b09be13543528b9b07823ba47e74c7f8e5a41d435a836b1936456483a86b505fe3fd40ae8c7f0d5e181c26a8ee09feb326c83a86b506d637e48128f6d0d323fd472080fd01f21a7c7bc90170cf63d946d28ae90d5a132c80ec5e71c45405e83a86b51eda17fc80b86ae9c83326c83a86b506d61a647b6818b22b217fc72086af06b60a7c80e8aed1de13fd664d90750d6a0dac34c80f302ba062c7fa91599bf240948ac8d1e99371cb464d4bd397a603f40798c5301f20c6411d869f06ca1ab41f98d7b1f1e33047424c9b81b6018c26e84d50d4a326c83a86b51be63ea460b8d271b7e0be417e82f11dd21ab45e983191e3e35ec24b910d17b22e045a0869f0d5e2fbc07e83f70a1a2db4752848316f6061c35686af0a1a0fdc83a86b51eda05ac0ba86a321924154758861f1fd208fc1b0903518061adc2778d731dba0b34165826b1b753fa635686af0a1a0fdc7f48b851d653c7e83a86b5030603f478f4d27a0ea326c825516b84d609dc8b550558bf618148644c17a0ea1ad41418c169937036c03184dd1936415426a86a520ea1ad41b68b9b1a4e125c5ec8bcb09be1a9483a86b506de2c5c8b54bcb8d5e1a9483a86b506da3db45e5826b20260bf41788ee90d5a31ac5c08b41063237145f780fd02fa1a7c6848eb70a1a37bc05a858d0592410c1a4905f1d7d349e26a86a520ea1ad45cd8c9b099641541b7836d09be2c5c8b590131b7e3ba46938b40a02741d435a8f6d04d61a941b68b5d1a5a0e1c6358bb51702404c5a04c9ba0aa135426e84df20ea1ad47b68283013a1a941b7836d162e45ac64d8ff7165e0d441788b45059e31b46359013816a404a82ac4dd20aa3ef42658d7b09aa1a9477e8add12ba22cc83a86b506d62ac41b7836d154e3db44938cf311be3c845cd815f17ce3c2c4c384df126a20fc72f91051ca62fa446b8c4d126239a47318b67162e45ac13590311e862ffc6fb8c770d4624ec6e08cfb114e397445d90eb11aa27048738e61125a33e473990e3137e275473d8b311a5a36fc17e8ee91a4e1ab45e9818b22260fec72b869e966329845988b2d13660b2c4dc823b06b627444e28a911f3d31de35a8cc5071a03f463b8d2ca06341d435a8f6d206a0d5c8184b17962e2c527decd7b09aa1a9483a86b506de3db4141809d02be3ef460586a309de12ec6ba8d51052e2c545d88c9b06ae3fda605d0750d6a0a0c6058cc51ee6357c09c829701913ef60af8d7b09aa1a9483a86b506de1adc7de8b9701fa05f409c90c709763c7c6a8907a9caf120472b8c8c9f7b1adc83a86b51eda0a0c04e836f1f7a30b464d8d651fee39341a48eb4a0ab036c82a4b5d96ba1ad2770d0750d6a0db407986a516820bfc26f8fce96832d04770505589ba41525aec26b1a5a2cb4167505589aa1a9483a86b505fe41540ae80f316ba137c0318fcf8d6a0dbc1b6818b173605d45da916b04d63f3a616d0750d6a0dbc7b68283185a2c2282ac4dd09aa1a940ae8ff509be415435680631cc9415683a86b506de3db413f8da520aa08ec14b82cb162a3b9a732c15d1cca1abc2a080f320ea1ad41b78d4921fe444c0ba8bef0d3e45ac28690fd1a55431e35290750d6a355427790c695d341d435a836f1eda018c141809d059e2ba426f8ea09aeb41d435a836f1eda018c141809d059e35d45748f58962b1a9483a86b506de2c5402f8175014e36448a0818a9a5741d435a8f6d04d60b3c17f8b2d1a59431e8638d2a9aeb35d42778bf4a0eb) (q (ReplayFast.packedGroup 1 0x45668ac84df0d41456626d91590d4e037c79c515980c6036c8ac8c9b20ea1ad47b68fa9182e3de407e80fb01f203c434f8f651b4a1ab41fb901d2096) (ReplayFast.packedGroup 0 0x4564353815f1976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000200002000000000100020002000000001120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000200002000000000100020002000000001120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000200002000000000100020002000000001120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 60, 97, 113, 128, 169, 189, 253] 0x2000000000000000200002000000000100020002000000001120200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
