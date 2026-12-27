import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61d439853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c62ac51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd259d338)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcad8e240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126645274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf1ddc256)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d89b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12789e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35462855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13625449883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd5da4346)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb6d66234)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e27c4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xced96242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be36c6b8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe6dc638a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5a034)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf5de4258)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b4558a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b9370)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10f18d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x121892)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1be36c678cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe5dc4250)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x120810)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1a2334648c5)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb8d6a236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1cc33857) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe7dc838e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x115195) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12681c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11e80c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x72064)) (.fork (leaf 0x1be27c4d897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc29833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcbd9031e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x128820)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1622a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe24e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3ac728e3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe75c738c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436869) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x6604c)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12d8aa)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc658523e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe0dba372)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3246)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe65c5388)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b124a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5602c)) (.fork (leaf 0x14227c4b81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1161e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf0dda256)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd1d9c244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1298a2)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d639471863)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xee19c2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea5cd252)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xcb58f240)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de39c678c7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe45c1380)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x20238440861)) (.fork (leaf 0x15229c52889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12581a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc5712e0)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x85)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf25dd256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac568ab)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x10716d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd65a5348)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11b806)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xcf597242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239c728e3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c7250)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb2362)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5b036)) (.fork (leaf 0x17e2844f81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12d82a)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f88e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0xe618c29833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235462895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11318d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac678cb)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe65c5250)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee35c63857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234467851)) (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x120890)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd159b244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x129822)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x117195) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12689c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b924c)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c64869)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b839) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c71867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x121812)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ba36c668cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a25449815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234467891)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x10813d) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be36c6989b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239464869)) (.fork (leaf 0x16626c49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb8569236)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x122894)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc8250)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c436851) (leaf 0x110619268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x114195) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdd5b3364)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12781e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x340580a012223846010) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4246)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6565234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xce595242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe6dc6250)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5702e)) (.fork (leaf 0x17e2844f88f) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14585a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba56d236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe95cb252)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414e12b876b13f1414644e8aa91141413e4f5808f209b0e6c082504b91b2226a824c9e90086039a823c2ef1fc941163108623140d3bae7758fe4a0873fbc2b288310ab9410608489eaa07f331c7f98cc8a07b2f2432c8bcaa0771bd437b86f90df63fac4118825140d40e60c389eea06f27ac0828ebb021540d603b80729d8727d415c8ec3058140ce4f686a514e61a8a818cb35166e403e2b889f0a013163404989f2a0172eec7f88bbca0332f5c5ec901582aa27ba808cbf317ea40360b889eea0372f947fc8be6a05b2e9c5d28b79146e2dea813cb8f01ea2e42817d02f17422e3c5c89021205e409480b8ba1204e2d3c5af8b71205e405c8118ba1204e2e8c5c38b8916f22dec5b68b5d205a2d32810cb63146a2d92813cb91171e2d145148b46a05f40bc813901716c240945a9902116864074599901b201a404480a9019201640247468e8b158540268048ad0a017402c56f5019a0322ba280ad01515ed40468088b06a01b403458b501ba0362c92813d017204a408c80e901f16ea2ddc5b18b6516be2d3c5a88b45168e2cfc5968b1f204e404c8078aff16022bec5778f5515d9409e5878b0916160404813502fa02e40948118b8b171a2de45bd902b16e22d7c5a8902d967a2cd45118b36a0572dec5bc8b6314622d92814d02915d63fb45765029a01e2bba813c5f713d5405e5aa8ff716ad409681190211681408e8119025202e404c8078b1116262c2c57f8b0115f62bbc7a98aeca04b407c5905023a03a2cba810d021203e406c5915021a03a2cc280fcb191fea2c6a80ecb271fde2ca280dd00d202e2c52806d011201a2c12808d01520222bd280ad019202a2b9a80cd01920363a2c7448ac0a03740245675019a0162b7280bd00d20262c0a806d011201a2bca808d01520222b9280ad015202e3a247438abea02f40245665015a0162b6a809d00d201e2bc2806d011201a2b8a808d01120263a1c7428abca02740245655011a0162b62807d00d15c2403c8088e831d022ae2808d009158d403e8058ad4a01b40348078e851d062aea807d0091591403656b900b93ca2b4a804c9e11589401e0048a71001540160048a6f0015400e0048a6d001540060048a6b00153ffe0048a6300153ff60048a4b00153fee0028a17000d3fe60028a15000d3fde0028a13000d3fd60028a11000d3fce0008a0f00053fc60008a0d00053fbe0008a0b00053fb60008a0900053fae4f389e314053fa64f289e114013f9e4f189e713fd3f964f089e513f93f8e00589df00113f8600589dd00113f7e4ec800a9fbb275c0054fdb93a6002a7ecc9cb00153f5e4d5800a9fab26a40054fd3934e002a7e8c8f500153f3e479800a9f9b23c40054fcb91de002a7e4c799000d3f1e3cb80069f8b1e540034fc38f26001a7e0c791000d3efe3c780069f7b1e340034fbb8f16001a7dcc789000d3ede3a780029f6b1d340014fb38e96000a7d8c74900053ebe3a380029f5b1d140014fab8e82002a7d4c675000d3e9e33980069f4b19c40034fa38cde001a7d0c66d000d3e7e33580069f3b19a40034f9b8cce001a7ccc665000d3e5e33180069f2b190c0014f938c82000a7c8c63f00053e3e31e80029f1b18ec0014f8b8b3a001a7c4c59b000d3e1e2cc80069f0b165c0034f838b2a001a7c0c593000d3dfe2c880069efb163c0034f7b8ab6000a7bcc55900053dde2ab80029eeb15540014f738aa6000a7b8c55100053dbe2a680069edb152c0034f6b8a92001a7b4c547000d3d9e2a280069ecb150c0034f638a82001a7b0c53f000d3d7e29e80069ebb14ec0034f5b8a1a000a7acc50b00053d5e28480029eab141c0014f538a0a000a7a8c0070a0600127a7c0070a0200127a6c00709fe00127a5c00709fa00127a4c00709f600127a3c00709f200127a2c00309ee00027a1c00309ea00027a0c00309e6000279fc00309e2000279ec00309de000279dc00309da000279cc00909d6002a79bc00909d2002a79ac00909ce002a799c00909ca002a798c4e100113cbe26e80089e5b132c0044f2b89920022794c4c700113c9e23d80089e4b11e40044f2388ee0022790c47500113c7e1d280089e3b0e8c0044f1b84fa001278cc27b00093c5e13c80049e2b09dc0024f1384ea0012788c27300093c3e13880049e1b09bc0024f0b847a0002784c23b00013c1e11c80089e0b08dc0044f03846a0022780c23300113bfe11880089dfb059c0024efb82ca001277cc16300093bde0b080049deb057c0024ef382ba0012778c15b00093bbe0ac80049ddb055c0024eeb827e0002774c13d00013b9e09d80009dcb04e40004ee3826e0002770c0a900093b7e05380049dbb02940024edb8146001276cc0a100093b5e04f80049dab02740024ed381360012768c09900093b3e03880009d9b01bc0004ecb80da0002764c06900093b1e03380049d8b01940024ec380c60012760c06100093afe02f80049d7b01740024ebb80b6001275cc05900093ade01a80009d6b00cc0004eb380620002758c02f00013abe01680009d5b00ac0004eab80520002754c02700013a9e0028025000d3a960028023000d3a8e0028021000d3a86002801f000d3a7e002801d000d3a76002801b000d3a6e000801700053a66000801500053a5e000801300053a56000801100053a4e000800f00053a46000800d0005) (ReplayFast.packedGroup 6 0x1ea48884ea99d7e3aa475589ef226245da8c5c7a51fcd4626440887d1fd53dce4fa87dd1f5a1f528c2c93f1286281a8a1d0cd0fa944ce48389051fcd448e3d387d0a28330a461d510d8afe1bba8bfca790c1d45b608689ea9d5b3aac7568039007644c475f8ec1007a3fd47548fed22da45fc4f489f513da26248869141224627cc4f788b922ee44cc8bd873d228646147f385851ee61bca8c3c86313ed46164fd84b9225227d4877875913ee27e416f918387563e328c0c49d140945fe4f489ed221a27d445c898922fe169c2ef87a90c221f4c3e88a991fd545fe8bb89eea2fb10a4502517b93de444c51d90d2a2f344243e95141a28227b28bbc9eb0446043a8bac64d0c8945ce7be8f830c1545c671e90011c7d45be5208200a2db3b047568ea913de054c10e9112a2d7087488a51698766125a8b3c79f114545966c4834b1b15458e7098e15128e25247f5516193d608b4087515f821e27aa87ecfeb0eba218a8adc2df092545662d389eaa013024480489eaa23b35746b851079ba23ffc6e951539cb2454a898d131007627d401c89e91d7e3aa475589ef13f6441c26c915d11721ea4888515d93d6088c08451079d5600e44f4803b13ea44c445c89ed13de3afc760803d1d5a3aa47fa8fed220e457488e910d22b2088c11389eb201223842d385df1f0627cc4f689f5131244a43d089fb22b6448c8a8914321fa1bcc3758f731fce3ebc3ac90ef114627e44fb84bd05ca0eac246515d93ea27b44c489e911721e843e988070e3a451c7f58f830b66177a8a5d14b13e9456e4fa90cd0f3e1f4a8accea91d5a3b044f791131476434a8abc3bd0919415652f8494a2ab1bcc4f9514f8766123a87ec9f50fa6201c88590fca20f27d44f69133220e088c4f5511d93de087488981b703fd44968928e62a2a74494730512fa25e27da898d13122a600ec4fa803913d244744fd5149926e24d4503513b8b4e177a88bc7a90fa13e3625184969f6f3edc7c65153807227a401d89f5117227b401e898922a63fd47558ead007a00ec01c89e9222e44c489d89f5064227ec4f6898906260cbc4f7810320123a747489149229e3fac8a3910d22aa086410e82272246415404b8019042a454410084931e5e084a8aac9ef1d823ab475491131476434a8a9c7a90fa145464f981b5229a27c28a3c9ed0e3a451a8a7c56913e1451612c9144a29b1bdc379514b8fd21f943e951498ebe1d843ae89f913ee128c18051478cfe3e7a8a2c76913f13e7e4f686a11f3e1a7a89bd13713d9450e4f6867b0c8e1a7a8a0cfa51f421a7289fc5c90b9a182a891d12313d944ce89989e8a27b16842ae513ba26227b401d8039007a27d44f488b9221a441289cc4a30921447626c911ca26f3e9c7d1869ca26b194c7f55133917244348825131944e27aa897c30314a20c12896c9ef08ca434a895ce13082a3852894c9f50fa22a943e7512790fe281a892ce5d2006397a883d10713d1446e88d89eaa2473e5c7cc869ca23b22e42d388e52239448645c9110a23f26243d0867f12e5445e88b89eb007227a480789ed007627d401e88b9221a441288ec7a9113d446e3028a850c0d441688289e8a23316b42ee51179d823ab475489ef044627bc8698a3b222544560d481fea20f22e4883871d21d5444e0c889eea223169c887c8e1113d443639289f0a2173e1c7d08feaa21320244058a06a1df43bc4fa510793d2080c820872f220b177454285daa2073e247f54f8d9f1a3f9a880c7fb154a1fe287fc9e90e3a43aa87ec9ed13ea1a743e98fa5219942e685c89f6a1f7101452b8406a1f31e844b950f78f5225ca87ad003099943ce1118208a1d327b438e867f21d143c624889faa1df1e74876c7570fa143ae4f488b90b661772874c9ed0a3e262434f50e7850e0a047f250e59fd643343bc8800a1c701f42b989f6a1c327e41f383ef1dee10447f450df93de054c2309038a1670a4485950dd82a60ffa86dc6ab0d6242da86ccff10c9619ec32250d78412291410150d586920d147f450d3831627ba868c7210e4e281a867c7fd15462002866c80d100e3faa865c4d7036205d40ff50c993ea147440687d4a18f0eac24c50c58bc227a2861c3bd218312ec24650bf91a2236c50350b790e242da85ec8b11152281a85dc2f705f23f9285ccfc310be42de43a8feaa16b17944f450b385163f92858c0790dad42be4f984bb011206e2856c5690ada425c4fb50ab822604547f450a993e612fc04681b8a14f26f424a50a5897e1232851c82910563f9a850c48d213f0bcc1788fe49f8727dc42d8fc310bd427625386d6a13727a41be909980ee039a84bc9e906fa01f4073509585d20b9c7f2504b904e412a849c2c905963fa2848ce7f1d1d40fe81f8cd2a11f40fc668508da07e333a845d03f1999422681f8ccaa037406c5f85087a0362fba842d01b17d9420e80d8beaa103406c5f45019a0322f8a83fd01917c141f680c8bdea0f740645ee5079a0322f6a805d00b178d41de8058bc4a0eb402c5e15073a0162f02838d00b177d41be8178bb6a0db405c5af506ba02e2d72834d01716b5419e80b8b58a0cb408c59e501da03a2cb2831d01d1655407e80f8b1ea027407c58e5029961e40a48098b00a0c340a457e505f93ce1e1282ec9e30ae9416e4f38536a0b3278c293505793c6149282ac9e50129)) (q (ReplayFast.packedGroup 6 0x27e2965c3e913f14b261f689f8a58f400423e52c5831227ba961cff500d54b067f88644a57f06f44f952bd837e27ca95dc1bb13e54ae60e089f2a56f0afc4fa52b5857627d2959c91b13f14ac648e89f8a55f1a8c4f652ad8d3a27b2955c6a513d94aa634f89eca54f247c4fc52a58fa227d2951d00513a94a863ea89f4a00f401c4ed529f8dae27c294ec91513f14a6e08389eaa53304144f55297891e27ea94ac60b13d54a4e7f7855ca52318144f5528f8c1a27aa946c60713d54a2630489eaa517401c2715223882e1074502502193f226448e091a8a4d7010c4fa852313d941d683a926b175e2ec45d38ba5205a40849358baf205a2e945d38bb10c3227ac5c88b9516fe488c5b180cf16c940864f4811b13d62e3c5ca8b7f244640765b185c116c949ae935901d17222e3c810901d171e4a2c935928924462e045b39067241640c48319013243e418457c8a1b15f54a2e80e8b8f24d627a45bd8b7f2512488a810cb7916fe4084911528996c602d45b251899b1246246c55287867a43541a383430336067c5025285916616cc8285283852a0a6c7f252818986054c8e3527f819603147f2527d93d21c642b790c4a4f7226c55388a0a4f327ac116804f020949de470879f100149d61db8fe4a4e7401c26984e2a4e3042c4f5526f910a222c503521fa43e2c3280ed01d173147368e68e52a4db4734728526ba03a2e6a818d0311671482e9058b48a4d327cc047822d241d499e4f8856d24c549963e989f4a4c727c437c86daa4c3119c22c8a04a4bf34e41668d3aa4bb31c437e8c72a4b727c437b86510dbd49666c488771b15495e7fd8fe8a4ab32b49138caaa4a731fc6408c7118e631945238c5ca4a334e44078d3aa49f221c503524d8dd227ca925c2bd13e949264f480e7145a0392923c26b081149160a984069dc727d41608a1905793b967728ee32071490e4f984c3010e483a8dbd1b70a6a27aa920c98523dd48fe4fa856d118a47ee86691fb1fd548f606684d9041548ee0c789eea47315942b3856113ee27a41b680e6a46f21cc4378a06a46b20b4860d0c113f548ce2b78573246327a40778a1901d548be4fc825309460f9a916c4c3241d48ae28b87d0a45319ec3408fe6a44f088411589f30e7a27aa912c1b303623f92837c58b0c09409e1ac887713ed40ae34186851fcd405e4fc83b308920f9a8e3c46b238d40967f6850ea04727d43d089830fb140be4f886df151e1b6a835c64f0dad41b64f9865f0dee1bb2805c831105e3f9a80cc9eb2082289c087501b868e0d0c5025029913e2abc44d5221a44240a480d901920ee2f54805906d20d640bc8119025202e2edc5d28bb916c640ac8138b6516c62e9c5d28b35166e035c2e389e8a04f2cf45a8902716ca2d8c5d38ba5168a2d1c07885e913d5409e5af8b4d16ba2dcc5c39027173941ae8358b6d20de40b45c1506da0de40b48368b87173e40bc5dc5029a0222ffa910cc011821407e8088bfca0ef41dc80f901d173e48848368b88a03f2ed480e8b99171e2e445d98ba714722e9280ed221170a2e0c8159223a0d22da2910d06920d62dba834d0692442488c80e901f243e40a2911d031167548869058b4aa43f487c4f58b090a6a2c2a90fcb09236e2c2a90eccb91ffa32ea90dccf31ff633d290ccd010f7a340a90bd21713d637141cf8dc2a42f370c4758dc4a42b27b490a89f91c5a265471752159c5a467471751cd93f6393c8e68e4ca0cb39bc8028e70a42739dc8038e78a0db41ac5b9906d241640945a7506ba0d6484c8189064a427482c5a65031966a27c459b903121c627a2908cce704da3392907c1b913e5483632b86d6a4172d148048b46a4132e945d386350c5e3faa903c5130bb93bbe4f781871dde062a902c9f50a3e22e489452039fd63fdc7f4520193ea22e44fa851f0f4a1f428ffc265052a08fa8fec9f91f7e3ee448a51fb8eba1f628fcd1cd092d47de37c86f7219947c67f9828923e147d640187fd1f7e14c47f551e5902247928f9c99d12fe25d28f8c247047d47be4bb8aab12e147b62b486e0a3d71b744f851e98cae1b728f3ce13084e38528f2c8171fd5478e4c28974a3c3168c289850ea3bf1e844c18974a3bb0b5c40789f4a3b7384c20d8e149f2f27c47cd8f970db147664fc891b153e24728ebc85913ed475636a89f0a3a70b641698fe8a3a336246c59165111a27da823c2eb208d473e0e189f2a39b12948e089f8a397124c4fd51c986723c3c19e51c784d60ffa8e2c8ff12023f9a8e1c6a113d947064dd89f0a37f27ac3048f7f237b184c7f54ec393ea0b0476189f907de0f9c78c8ef71fd146ee2f189e8a3731ec43db8fe6a36f015c4f74fdb8822104c7f44fab9f963eac7ed8a06a36b02dc05d8fe4a3670f2c1e48fe4a36327dc42f8a9f10c13dfe4f586091efe18128d7c2010416292438851ad90b627da8d5c4a3076612628d4c91713f1469e3188633140d469649d8937126a24e47f5862b0c5a281a8d1ce13127a38528d0c889111e3faa8cfc96f233e0ec44b7519f920627e28cec44f131627d28cdc485090207fa8ccc9eb0116031c085519784c610448cac4091476100a89cc2df2271464e46988df140d46460878feb231f3fec855518d8c6e18e450351318d6a1ac45034ea98d661ae45034ead807200ec7568ea913ea27ec4f484d91172) (q (ReplayFast.packedGroup 6 0x35a29e5c9f7115e46b29e4c40f096610229e3c9e925c6288496f53c593d204ac9e1c07b26254f066fa8e08a06337946dc9030a77f363c6d1536fa6de35fa9decd651afd4d966b28d78a6db34fc6aa5219a43234a2844cd151a51486e68a8d2ea43b487490d508598ee322a845cc7719214dc66258c60a6ef312c6335071a0e230ea808d01118394de66038c1ca6f7404460b5375980e305a9bed21726fa381290bd21726ea4dec6f35217a42e37da9bad37520624de46dd5375a6ea4ddc6d25375a6e64dd46c85373a6de4dcc6bd536fa6de4dc46b3536fa4aa4dbc6ab5255a42249546a05211a43248446955219a432422c842908919b9486690c8d16a1174dac845936d19454dae9b4936b19194da69b3936918f14d9e90f936718c5487e90f93651899487e838921f187941c683c9071185541e68089079183140d67f78e97212a40d2808d081202230229ddcfef016e01dc0d38072a4070b6440a881d05a6480a802c727200a23044cb89b713a94ee639f857aa76f23b42bc53b5934a14aa9d9c9d10f0d47364e886bca0cb274429c5215939e233a834c47308a541d683a9068a41741d45ca920b242a2eb2840d075210241945cb5171a2e247329c1d17127054e069c09382a763384471053af9c1e38829d6ce111c3d4eae7078e1ea75337b470053a79bda37fa9d2cdaf20254e8e6c38d9ca74336146ce539f9b0e366a9cecd851b354e6e6ae8d72a73334d46a553979a6e352a9cacd351a994e4e69b8d4ca72341cc690503f992e40fa9c7cc99207d4e366378c82a71731b4641538998de321283bcc4318ad48869108c32a0d32e548405075a0ea41a45b5507596ce2e02848ce67212141fe7329090a10f399c735501f9cca39aa9c3d387183d48869c392211841420e8418c0aa70f4e1c80f908720fe41d483b8bd2a70f420c6075385a1063032848ce692121449672d9124a39b392c8e653839c924732936ce4724d945c67159170a70338a48b850619c4e41829bfce2520c14df66f99217a6f6378a809cdc12025418e6df9062a20f36f488392171b95441e8838dd8a6f74de49bd8db7242e371a9bdd1071ba94de66d093779b1a4dd66bb93739ac64dc66a9936f9a7a49566939211a432344a839cce320e541ee670907aa0fb337c83e521b99b6421290cd0892432486c66c921119d1486e90d8cf6a4334864682503f995240fa847cca7211d4236652908ca43b32848455089a6da422490e8c9f24aa32ba90ed21d19794db6644936b98ea4da662f936798924d9661c921f984e41c660a9079a0223012840cbab2415404690a9011210241e45e68ba920e140468088bf6a42b2e4c832cb6716f9419e57d9066a4272be48335091a122484c8328e74a427484c73e5091a12248548328e72a42b484c73d5171a2e238ec90a8e32a2e345c47215061a0c238e490a8e30a0c345c47205013a026485c6e75013a20e3772831d063242e3732831d1071bb540c681892171b9140c68838dd6a0e741cc818921119e140c690d8cfea0e74864686507ba0f641cc9088ceea0e7486c67e507ba432342a83ed07d20f64844676507ba43633ea83ed2191a114216842907d242233aa83ed21b19f1421690c8d06a07f40fc8429255196d421690e8cc4a11f423c84292551969421690e8cc2a11b423484292551965421690e8cc0a117422c84292551961421690e8cbea107420c842907517a241f2841d01117f5482e905908320f641cc5e7520ba0222fe2833d067241640c4831901320c2487a9b1c65b13e14d86290926b13d14d7e6da8db326be36cc1bf8db4a6bf22d44fb535d91d60e7c4f551918b1627ac80485832321478691491b91fce14cc8f050a193f612e4850535b93f612fc850524f9fe205ac0a78140a3a336246c591d1249d4d667f987af0efe1d4287cc98921f1491e25c9246a3ff3fcc8ff53579fde02b40448072a2d327ec2519168a27327ec16f84a32272291424b5355a27227ea8d2cfed23c145d67f89174a34f24d449b91a723494d4e7f98247075a08fa9a8cfef00ee0b840394f739fe205a40a881409f633ec47b9513d9fde44f289fd13f13d545460d49150a69f25fc4cd8974a69b27ec17a90a4a187430c4fd534b867a295c19f53498b861b24821534793d63b1475e810ea68b3b4476f833aa6870d04513833aa16b27a42ef8a7d21694d0644e8a8911494cfe1008a3d04094cf64f886df14fe1b7299dc9fb092e29142485173a2e627aa99ccff701554cde24a89faa66b12344fd5333892e27ea998c6f113e54cbe37689f2a65b1b6c4f8532b8db227c2994c6df13e14c9e37789f2a64b1bac4f953239ffa1d0a990c6a713d94c7e17f89f6a63b3fcc3a8531ba00226b298cc91913f1400e80189cca62f3fec3cd5315a00a137a989c0eb13d14c462ee89e8a61f176c4f4530d8bbe27a2985cff70b3d4c2643089f6a60f21744fb53059fe608fa981c85f13ed4c067fa854ea5ff3ffc47b52fd8fb227d297dc7d713e94be61f389f8a5ef3fc40a052f585fa27da979c30113ed4bc618189f6a5df0c1c4fb52ed9ffe0e9a975c30513ed4ba67fc8676a5cf3fbc03952e581ca27a2971c0ef13d14b8607389e8a5bf03a44f452dd81da27a296dc2b913e94b667f68036a5af06344f752d5856e27d2969cffb04fd4b461f789f8a59f0f944fc52cd87d6) (ReplayFast.packedGroup 6 0x46b62b791acaadb29f48c34fc79f8e3f04983505daac629ec82e51bf93d63fac29891beaad727ac308857f252955a6756804725b1559e2308440aacb06140c18406a27b161489e505d93e21bdc82e556393e21bdc32a91eaaac3264caafd19d13f155769328fc12549556e4f7805313de11ac0a9816d2071556639289ec9f434a7c7d0932ca8ff27c4392947eaaaf099c982555593f2092c12291a9130627d2aa9d55311960dfc4fa5553919227daaa8cf6d1ed24c3aaa7c081296d5536257954b89361262aa4c61d0c36281aaa3c22313d552964fa90cd294a3faaaa2c3ff080e098c77d8fe8a9ab27d486694d4aa8727d48668feb0ebe4bf297dd2fb25f953ae4fa880d29d53e0625d84989efb3df47c0902caa83110c50254af843a52ba7c0cf811f0e4a32a9fc311061e4652a9ed12b1c3554ee3a9931c9efb3e0c7be928caa73381c70b55379846068461255358296104c87d553398e21bfc639553198264dd2a97c9f10df215b4816552d93e21c8437a933caa5743647f355299ad2482e6be8d92a05b27c49958a8b265944364f990cd23ee443283ad075205a482aa93c3dd080d549630f92deaa4749ac28f92e0aa43157c99554d3a9a627c2a8fcd191a59547661186af1849546e98992e1268a3afc7f455199c26256470a5517a6263afc970551593ee01ec1a4912eaa2736241aa8d8aaa23100c52a8406a8ef1474a3b9484a99b27c44f68211299a19447d292aaaa1f27b432886af255554366fc8e06aa1727ac0479298aa13311c6275507901a5212a82c2230405535e91494d6aa07295c2024f8598e21c0463951a19b1246846c54f8b9f163e149814f9ba64e3e6c9265501931225c2a7fc26907fd53f63ab931ca9f711b44f754f98966103c20154f7a0a651baa7ac29905263f92a79c1a5034e3f92a78c083267153be3fe8aa10ffd53b629887fca9d727d428e8999290553a63258fe6a9cf27c437b94cca9cb012496254e39c0644ac9d58e0b1c36525aa70ccd5228a335aa6fcdb327ae36d2a6eccd520a6335aa4ac40f2929536e3b28920a9b3083c1068a04a9af191c96054bb8dea52eaa6acfeb23f61d7497dca7725f550ee4f986f72875534e32b89eca9a327b410891e913e1533e871856f25c153364f8821123d619444f654cb974e2e9409594c982623fa2a63c269232953167d191eaa97b52f44f554c3844a5306234928aa97f3fac85b877910d952f61119298a9771bec50354b99b02365aa5bc07525cd52d66cb8daaa9673354a238cd6a963088ca57c16f03fd52b67b28f5d251952ae10f9114a95343347f587791005529e37c932aa94b1d7c95054a3a5523d9c95554a1a45225c2a4fcdfb293b382c70d549b8f0626844015027a04e3fa2a4cce3508da38daa4bd38126fe4494936901f22a641faa4ac40d1409524e7b18f6d251952463be875911fe4c72a47c6f91fd5523637c930aa91708945025489989e3192a43c6b7255952164fa851d1312520e9328a9b254152064fa90cd1fd61d7c811547f8ca24a7aa3ec40d08b6101aa3dc6f90b064c9aa2bc9e913ea146c93294571eda29ec8dd54798a3a4994a3bcf6f238551d67d48f9d266151ce4fa898328e31d94a37d2a51ed24bf287ec9f7217242dc2b690fca82727e44c188f9282551b64fb8765137246b2a35c9f50a3e264495254698b0e4a4aa33c455088151964f488c30a3e518e4f4856f0e4a4c42a30c20d0432435aa2fc9f30986054c934545d9fd63f247e0929ca8b726f48e089f6a8b327dc2b69418a8af3db47b4930ca8ab4a7c7c291eaa8a7206c40c8a06a8a327a430885692189504e4fc93fb2825513e4fc89ed0cae26549585421a19e5082a02d40513e5513699a84bf13e5512e05c80bd1fc9512638b942b0e21511e829825513ed51164ce897d12f1510e4fc92b127f63d94a20cf6b255950fe0d781ad27a950f632a8959253950ee32f9330a873268c803543784da21ac19c543593ee09441a292eea86704d40998a04a86327a48d393fb0a3242d2a17c7550ee64c72a16c39301660d9aa15c67d0cf23f9aa14c5172049509e1d783ad1fc950961e389faa847054497b542182a6130c94088010ffa09b423683fea83f4ad452792b6a83b27dc2b289b92831506e7c08f87252950664fb87652795505e4f4856b0c2243128a6c9f30cbe4532a0acfeb219a1dec401541393f24a9c958875f0caa3faaa08d2b11f8a46a2a07c8ab116e452282ec65526554fde4fb93f720b9503647d88fd1fcd502e3ac931ca8131c5c33f8710a3f747ec4fa540793ee15b49968f8b260550162bf86f9280745545489326a8031d5c9ac53f191f64fc29ffcec11d8a4b729fec195033643529fdc93927f324ec7f553f780fa403e80789e8a39f27cc95c8a2b239d4fd633f898512f54fce14680bd27b54fc63ad9358a4eb0ed493a53ef848a4c12773c2692609460e8c189fa9dd33ba47739334a7db1c440d4873713e54fae4fd84bf266a4fa60d781ad1fc94f9e0a792f6a7cb0f141e18fe4a7c703341c98366a7c319fc4c491eea7bf128c24c53dd8f921f348d451c1a38212ac4fc52418cfe49029edc03f02e64b629ecc5b525254f5e1c188c513ed4f5614e829f1fc94f4e3be931ca7a31eec44d53cfa79e22d41bf89f6a79f22ec4fa5053a0a61d9c4fa53cd9b2e36648b28d7d1abe)))) (q (q (ReplayFast.packedGroup 6 0x5a964f588e125215a8e341890712dd5a86470969f9166229ab4ec11b0c5e27a2a2dd45b13e15a6e4f5821f24e15a662d685610d8659cab4bc657130a46a28e0c9f1238217442e6909d2d2b2a548ea569385be27dc4199284ad235254094812f1fb55a3e4f6851f0e5e4aa2b46cf171fd15a2e4f98c5b24ba5a266328c7aabab27b428f95d4ad0f11842028a572c8940f64f48b7b20795a169bf949fabfa527ab41ce1b26fd5a0647089eaacff22bc4fa567d914a2a1c44d51ada35a27daa78d0ab29e159ee1ff8f11080d59e64f8872524b559de4f886f7205959d641a88371fcd59ce41b8589252559c61739557848a0a04aab566f82ee3a44148966d807e5992911c1170232488c8555541888e5502929cc8124a6316c63251ab85be12fc8d5566b840e28bc0ff566993d21c94b305667877e3b9ab32cfe5236a4b627c2c513204954cea998f851fd5598e2108a04acc327a445c851f2619597e459889ca2fb030cb2c51e79c2638548f3917cacbb31c4af88c72acb719644f6565981164b9ab2bc0ad015e3f92b2ac3791409594e6cb8e1b1b56382c8319651abfa37eab27c26b268559362329038ac971c6c4c692a2ac932934978564788c20ffab22c461080d590e2e285c31fcd59064fb82512c754a6e94c8a2d2535508e0b59422ac7f4f3c45792f0ac7b1c5c94f536393f24d8c94e5053867a294c19d5447a88e414c4fa563b93ee4bbc51092f2ac733ffc5035637a79e2272b15d62b13f158d6047833cac6719447f55631811e27aab17c71913e1403e38c856f2621438e871900eac5b56947fa8fe8ac3358644f7562ba6322a3495356299fea0d447f4562782a20ffab12cff51fd5588e3c0931ca57f27cc95c8a25257d58864f792d7143a48eab0fd4470eb64c7a75cd4552b493b067608eb925ad58769e788af263d586e9139330ac33012481bc22d207143fe4f4851f21fd3b468208ed125313b5e76b903723923fa2b0bcd251a8635149288d11211151a62db9468ab7756ec0d589f29daf27ac089808524e14b869708ed725bd519e2219466ac2b27ec0d490a4ac270b6c05f838f2b1146f630891bcac2327ac9448a81251d583e3cf960d9172227ab05c11702322812b04c14725ed581e16e826927dd581678d8fe8ac0727b432b898525514df60469350a29f27ec251914ea07b41d48409593171d419e2999428a42727e43ac90209dff27d496a8a59256d4bd64fb92f514ba4c7a782cf051dfe434aa71cff91fd555b64fb956d260d5266a4c94e2a92f5264a4b535fa6be484c83394dd207a4df29d2d35f274940c6909935f2061485e81e921326be419ca6e92171c11441e9af9106a70b40f49c2521da9ba487283ed4dd20f94da681e906726d2324283dd4dd20f54e46a6e9390a10740f48415011a0ce40f48085387a07a4e1a908d03d29ba419c9085219a0ce40f4a6e9218a6cf40f48339366a6e7419ca6e903d26e54956833903d29ba49546aa537ba0ce40f49bd536ba07a419c9b55601a0ce40f49b48c8aa0e340f48339070a0f340f48339078a10340f48339080a0eb40f48339074a43f40f4833921f18cd41dead79076a6df40f4a6e906726dd4e06a4c9380a2e352648b85383a9324e0a830d49920c14dfea4c937ea753484c9d453a7a4264e9a831d35f20c5404e9af8db1202557fe9098de8abfb484c6f551458b5616bc7f35053a0a645144fb55fb9fca411cafcc269067157de0b4816d1fc957d60a992b8abe7494c6228c4eabe31c1c3828feaabdf10fc71155ed93e21afcaf5c6f9205d53f63bf94fcabd34c1c54d9302abcf11840a89038abcb27ac0599270a2274b1451f9112abc734e49018d3aa35b22cc8d6541f93ea00fca0f50e3a1c627c2af0c289051e3f92aefcba70c322e92a94c9f71ac24594a9455dd82de087410355db9c3638748d18e031c0d57663b18feaabaf27b428995d58e4a4aa2ae9ce132b4a3852ae8d067207a304c83855cf916616c444e55cd91b2229aae5c7ab115e2272ae4c52d0a224092ae3c9ef043a054c91d55c5a4be34b46878d18ab87308c35989ecab835264706953d27624e0c9bf95bfa24a49b48a995b0a49b4c9454a924cab7b1e743d18fe6ab771b144f855b993125282adbc6f90afe4cbaadac7a112e9537e2e085a7278d53864c18978a9671c5c4f852218eb646a2ad7d03d180256bc91052139bbe50946f0503d93da40f44f85499a93227ba833c9ed20ce4d8490954dda9ba27dca5994e113e94d7e6da8db32b664d7ca6f89f4ab67554c4f455b19cda4242ad7d083270d56b62db8585252556ae22f8440ab530844a69929eab4f27ec25c9182ab4b25644ab8feaab4711b42308972ab430684026917aab3f0ddc1c08a04ab3b05bc0b88970ab370e1c1b35435a79e0db49a05515aa2a50d47f45599a012162c19d543da87a27e2acbc46d08c225e2acac263068a4d0aac9cba702362e92ac8c04f11c227aaac7c9f913ea1d7c97e958d9f924a72ac5c9f10abe498aac4c36d06cd561e4fc86550eb246a27b8cf711eaa3f9aac2c26b071e0d02ac1c9eb2b0316dc2dd8fe6aaff3f9c899866121b153de4fa88af29ed55f606e80d9263d51eea3d89f2aaf727b47f392290c96528aabccf611ed64a32abbd3cf06da228aabac64b255155ce7aa8f53252155c694a8f5f252155be30a8617140d) (q (ReplayFast.packedGroup 6 0x4bdc84f90f0ad3727ac047969aaf9b0b8c41989f69d9f3b2c767920eaf97198480a964713dd5f261a08ed506715f1e1b582db06cd5f164f488c30a3e4c42be1c9eb00aa52f2be0c5a50e321c42bdfc9012e0d56c66b48d8327464e949d59381224a56c48a9926d26fe386c70596512e32365c9e692591ae9542663f925324ba5422bdec90124815eee4f891f72679586e4f58055203145be101916f2c355ee6a8991a11fea3f6abdbc9f5219a47ec28e9482af6b108c2128fe8af6757c44f855ddabba28bca5757b198461adc61257af9a72207469d57ad98fa31149b8562d884a58b2b64d4a32d924aaaab0c44b2ac227d2bd5c8af0f3e2292bd4d32114ee4aaabd3d2f92cb7596c4f857a58e2a1c7c50357a3a1c64caabd0cffb1fd558b6211962c9def3bdc968575193ee21c4ba8579f843e483abcec1532c8d459e46c9166af3753ec4d0976caf3305c48b55797a02a4b02b2ac3852ca95e4ebc992c0af2b170c8155793a02a19844f7846b07fd5e463d9904aaf1f11acbb6519da33a27e44c289eca82f27bc10e816f21bd46ee4f491bb14e6505abc6c08f07260ce2bc5c9ed13725be2bc4c9eb072a014496c80db20815e1e37d932eaf0b3274ba18c9aa70f4e1c6098c1aaf0735446a782e3106627dabc0c725253d5dfe2d69042aefb27e432b87652ef74a7455991a8aef33dac7f54f918c3e18947f54f779eee3e447f3563786da58dabbbc36706e20da45024f0f9e1a3c3c97550999e363c54975544b93d23f94a259098aeeb097498257738d7e1b2c4f989fb09760b9426a9156aee327b438b9602aedf27d4224824725b55db625d90dcaed727e498c8a9d25615da62da85b91fcd5d9e2b19292aecb281c37d89b126595d8e4bc8a9312dd5d8626d816f04155d7e8e3846b04d62994200575da44a5bec97b516fa2de080abadc9f7116a4c0ab2fd00b2cbd5d6616f96af2cbe27dababc9c3200d3e867d08feaaeab1d5c805931caea7364c6ca92591aea4d92893c87b224d5d463b1956ca34b3cfc8d2570d93ea1d64a3551bba37627a2986d30d2e1946ee2b5861123755d3e0cb819f21a9469691491a4ae9b08045198206ae9712e41e391c6a9432614a505389935e400a9c6d38d271231c46398c6918ba291c62d507389ae46cc99a53a9adf6128c99d530da61a3e0c988507d937227c2afecf6d1ec64a3aabac9ed1fda4b647f3926b2ae9404e80995fca74f404c9d3508da11a41f29c3d387186157f6afe93a8a9bb57f46fe5107a20e363c6d4507ba0f653748398d22ae9341ec68f55ffa0f63472883d1072bfd418e6d69062ae1f0344b875747819e16a44f55745819e17044f5574393da1ca44f85741819e16fc4f55583ac86030410182232b0551764f889f913da195c4ca9455255647ac7b78fa528b95cfe365867f0e2e4fb2b5ecf432d7953c675294f0a80f501c4f8569385da5a4ab9ec21129a64aaaadbd5b713e553f63ce94fcabcf05acaf3573b8422534c954505da0ba27c2a81c183030a540cab2555584925552a48c7a7292150de2629436a89f1124a27544d93f61b2c35f944ca7b31b242b293d8a80320bca0053db85224f6a7c6c9fb11f224247c689f8a48b12ec92250359d2240d2abfcf452afd59c61e19670ae730a2c1df9606a8d320dca345737902a474c40e94e2acc7384c70a91db2cc5508e1e09422abd357a44fb5113a22627bab9ac6c30abe15f49495483a90627d2b99c3ad05d609a48f857318d8e192c33c92c0a7e320bc9f8572fab76403438681feae5b511c4f1876cab87570c6125379a70a4de2b95d2270e6e435ab94c8b30b4e22829e1d3c313d15bd636196f4a49b49344f957278f761ee47f3572593125572b91c3bf07823f92b90c9fb09ae4a5ab8fd1b326095c76325929eae371d944fa57199b56418ab8bc16d2e2b014c96c571393d200fc96e5711a6c2144c96e570f81a63f92b86d55d1fd55c2e4f480bf26255c264f685132c055c1e32792c0ae0b27ec26c91caae0726dc9514f8183523e02b80c4d92cf95bfeabf8fe6adfb4b7451792e4adf70ee41dd8fe4ad2b27c4b4a929eadf327c439486572d2a56a2b4bc9ed13f25a5cb01868123895bdeb4b89f8a2ef45dc4f556f58aca59ca8bbc04f22ed5bce1ca8366ade327bc02a847121a6068c0ce8a04aaff3d0479e86c12afd5bbe06180c91fc95bb63b2946aa2db27ac9388a1d22d94e969d293a6add749ac97156e99a223462b73c7a913e95b96b5c91dd14095b8e45989f6adc322cc450515f93d649c450f915eadbf23e44d093f4adbb364cb6dd5ff1b4e441ab6cc94f1c293aa66118ea918495b5e61181a318495b5608f861913d545764f5805522b95b4e1958d74ada327a48628a7323755b3e9ae9270ad9b1b3c3668fe6ad97214442991a8ad933e9c7f556c79d4a3a8c5d38ba52996047c4f495df13d5576e4fc8def1bf238349d89381224a56c48a9926d2bb64dfab62c7b311c2226ab55d6af20a222bcb5556c393664a8ab60cd81296b52d483156bf8f6659f28eecd3923ba34eab5ed1c52d771d6c98e56b99a7634e416a96b7a4a227d2818cd3914b634ea9dfd3bf20615ad61918d74ad675474af156af90665abab58d0292d5f0b7c4fb56ad8f7240aab55c2df13ed462e3d5918aad5327ec94b8a61266d59364f7816f2c995a9e2e285c32265) (ReplayFast.packedGroup 6 0x26dc4d88a06a7b3161c9ec58e38eca260c4dc91a8b1c342249b658df8eae588ac6ec0bf01625d14b6289eab1b70bb41b793e29f7b3ef47dc9186b1b34aa47b89694b1af3d5c89958d58e4e4a8ac69c6c10d863f9ac68c8752bd1633e3b18920a80f4a6c4f5581393f60b94c09520d93e226e4906584b98e2612c6394f6b9ed64c3aa3fc9f10e4a51fca038feab19b27ac473858b2529632e042811d069a4ce2bcfd79f13e5514e69c94531a7542d628c8613216963263bb953ab18f0bb41b7942cb18b27b428f89891f3d630e06694b0a14b0bb485258af8d9e62bac60c9bf140d62f6c5e89f0aeb30bb4bac58bfac164062c5ec9b93177195cb4a58b9819a52aac5bc7b3316b23844514f659eca4312835c56f137241aac58d8b113dd62ce9129334b16310cc218842f086a10dcab353d3a3724f4ac57c5892ecd4f4e3ad88ff27a562b63ad93d2b0f315bcc3c58abb0963fa2c54d5131fd2629e6c483511b1562964c187a112f5401e4749006b0d7209cc3558a3aad646fa7a5cf4b237d62868c988a6ac5336246c595132c524682c19c9f90ec660cac48cfbf3121627e46e88a6b13b1dfc3ff589ba906146c8fd58999fee3faab50c7b32d413e2e7e18f8b1fd5625e2999610a82b50547f5554b8962552ac37cead30dd486690c936cb12b36241a78d8a9ebf3d7c98758938b6214549885401920a5002c48c7ff14f2200ac47c9b920b962366b58d7ca27b1b0c89e5159ab22013c8ac88a2b1171d6c8d65889902a3faac43c82711b2228ac42c9fb093612b49995883a2ca357a9afc6f90dee52ec4098feaa2a7427c8ff526da4da454abc2c9fb093612c499b55d18936127c50255b18b4e2374451503d904e2374b94501da03a40f2c26d84d2b61576ec2695daab836134ae05847b08e4074ae85499b09a5262a4bd84d292d5e0ec23901d2f065e149af5217af06611c80e9785242d4db6bc1936ca6d34074c239368a7375e0c9cd511daf064472808d01d2021486680e984724314d9e80e984726cd4dcebc19847203a5e149b9537ba03a4dea9b5d01d308e4daab00d01d308e5802838d01d308e41c283cd01d20f141d680e9074a283611c8a0521fb08e407490f5077b08e41daad7d8472b5e310c62c536faf06611c80e978526dd4496c269124a2a761348a95881af063562c3fd847188161f6c238c3eb0f75e0c6ad5879918651b2c35c7b330d550563bd941514f21ffac3bd17f252961d629987f8af4f40bcbd3587393f6126c2579332b0e3554485b8feb1f824c22c37c04525b161b64fd933314864a5a885cfc32215523e37b948eaf4f4cb499e945b2f4d61ae45985b32b9949562d98710a423611cbc1901d24224db4c279254ab7f61349c195beb0a35ed47fb95a49ffb3ff45025319acb64c6455a9362b0d3261433f8970b0c7618cc34942530a249044f65869ae8202c405f81fd03e661a2bcec4c32f3961a64f589fb09724cd4be696c4b0cf2384c32c7b3113d618e05b80bb13f2509c05889eb017e07cc0fe974113f65aa4251986313ed422e845908cb0c723843d99028b0c326144bb585f9e36617677e8fe8b0b71cdc763c6bf281149d685992749d773aec762917a9dbf3b7c763968cb0b30e64945585787ae102ac2ac51d1fd5614e4f98153239d61461e083bf2369613e8188d24b09b39542628e56a4a731ac92953fda7fa5d3c80d54c59f525312c25c6fd03a227caa74c51329d1442e94f910b265961264fb882711664c0ac23cc352b7630daaf9c9f318ba31a4af9584593f6128c1729296b08727ec17684bf301b27ecc069334b0834f5c4fa583f9d8a3fa2c1ec1c703923fa2c1dcd97302160e6b288e0ab06f1ebc3da8fe6b06b27ec25f9354b06727e449c92a6b06355bc3919660a02f27e41299016b05f4224c16d085243960ae4fc825330554d869b089eca777023417093bab057128c96858298b6222e43d5889eac5727e449c962ab04f0cfc5158340b04b435416f8308b04731c40e68c72b0432e9c5d286290c4e281ac0fd01d13d62e44ac99078b03b3f9cb3a931cb03712fc9345081a03a420481e501d96c62d9480e80cf13d55eb66288c652f59456e25f915ab03322bcc0bd00b26815e7e047979eb02b57fc69851d793ee230c2b791d6b027128c1d9914f14864ccac08d7192d09603e3d387ad1fcd603653391cab0171b1c3648fe6a103420483a95df172160264fb88af230d601e2c5886cb00b5c3c1c797c6ac4f4f941359626b0074f947b958018ad24752bffc68325815ff60b5817321753afe75f8ec72495538e1a8888929c5474e69c91d31a755fee8468c7b191d5fe669c97371a755fde9808feaafeb3be47f457f385be5faabf8d6db1bf15fbeac096c4afdb54a4b6d57eba1aa565419e80851fd15f9e45997e69f43498c7d057e9a36e01443ff4edba63e3b6c97757e78ade2192846d78521194876bc2921ca11f5e14847538faf0a4e3a81fd785207d4846bc29210a4335e1490c5255af0a4952bf2d1b70ffd5a862d396a0afc748944fd57e193ee3fa486a824d25d55f7e2d388b9114d538ea718fe8abe327ac058811b24e15f76bee95f10dee473abeecfeb2be21be48e757db84b64c12becc37d13ed5f5e4d08978a4eb49d4beac44908815f4e10e81feafa3032c02792d8af9f09ac9238ef107fd577626b95dca5ef))) (q (ReplayFast.packedGroup 6 0x67b629890452c2146fe2d391beb3d7135c4fd571bae364a92cf4c7650fb5679e4fa879f0fbe4bf2cf2cd2524a263829afc81126bd678e14698c69ffb362c1a98ffcad17313cb45568181625a02cf0cd2d3239677e045934aa12315fc8aa5125a24a4242ceec7a912e5676e38c9254a96b35a4a5a5761853a0d949129760aca74eac6b494971b06594acecd45b30d963464dc98d0b2bf422ccaf9368b3af423c9c758d18ada6342ceac1b127a9418e6c99062b3a75c3c8b55883b106418ab79c0b32de56746ba48d30b39f36548315357835e4d5ab2cd09f2cb1454e8d99152b39b3e947f559cb95064552b1ac4bf2c695a06ba29680b393193c8d458b58b4e62d2ce3d45b2d515a06b4088a2b24f27cc25f81ad324d671635f99c3a91e4cf2ce0c56f0e325a52cdfd37732e966f635f948f0dc141fe7d290b6a03f407c83f59bbad166452c7ccba71f222e92ab9c9eb0b16239cab998f8b37315b42c1930ab36f29a494b59b585065bca835c9f10d8e1c6483559b391fe62b2cd8d07526e966be69899ad9a8e61facd1c2ed334566ae85d90c0b35327ac7c8948f0a624a32cd3d48f265566965d3943317495ffe48086cd0c921974bff57c18d7e5f02cd1c4b926696686c9898812f5e4224b2e982ca0f7343c83d5973b2e64d0accfc8d92f5566766c18d96b33709b48ca539b811e45b2803c9c5200d41ee90d925132615fde0d790ae9f9f2714a1c5809915e6024984ca7f26114f4e34193d3205542be4f9822d215d60ee6c1983ab15f16acc57590f9c2658b470a55dba9ba576c705912b1c364ec4c8756279d2e3a4cb135789817a0a64bc4575d9d363a5cbae580383623a5cc014fcd91063f344428fcf2fed5d563d28f452ea964ae79d992aacdf3a54749966ea71f4e3c83d503fa07e41ea9c8d38f2721421e81f9390a24b4494843501fa24a407ac3dd87b27354876c3d8d6eb0ff61ec6b65387a70e61fa847cc95211d61f6617987ca8ff3f0ca3f5871b0e227da97bd2f713f545fe8bf89eab00b0a0cc02578daf1a27cac4dd89b13e9636e26c98daa7534ea44fd5073a0e627ea9f6d5bb27d942d685a89e8b15b20a4c565893b12627a2c0dd81b13e5456e8ad89faa34b3cec8d256bd9e7e5af2a78cea329e13ddeba18212b26720c4c99513d8ac244f2c3cd87913ed4c6698c89f8abcf579c4f75883b10654a2c2fcee130bd3d6e7ad8f76b307660c90e5989a2666622966d2cd13f1666645795ccb1eb27acb0598f5140957964f5960b2bc941068559040ac03580490e5905b20a384accbc7b312dd665635f8710b327483c76992b8a11b31ec84554b59b0652d2cbad9752f594da69b4908ca01f403c4f4599193f2260c3b291a8b31f2374450549b91b2526acc6c5ad0b623f9acc5c4a32d515afe46c96beb313603cc6f8fe6b30f45049bb59858b5a5c9acc1cc452c01660645787a9114965fe46e9581114165f608d9018b2f723e44fc520ba416418aca5d94b32713ff6c4a8ffd23a162066a29880b2f346dc8bd594b93061a0c342980f329549fe855916cb1e31364c78578d89720bb44f5978d04d20e4c047981b035a06bc93f92792bf55266b289498b2ef0eac4fd5975b2be31ea82fc26d20bd3b267648340b2e7098c7f45971974e04845d2592f974e2e94c9794cab2df0e6cc94596d870e2812c95cf41325565ae45488d3114965a68559270b21b048cc8659679392658acb2c9f10ade18dc31c9765aeca27c2cb1c9fb05da6032cb0d16f2e864cb2827d04f13d5657e92e8c5cb2bb23e44bb595bacd6435c05d9224b2b34a6c4f558efb1de27aac55c1cd3155655e4fd81a909b2603294dc08f045a4a6acaad7192ca25702ca9c7b332716546a6e8e0ab1e30e3c14198f0a59f52ec817505ba36e416a966d2cd14ce4b3ac44cd391a765ebcc44594f8a625842b0bc9412add3d967b29310a06362048189616b29b34b4c98593fa84a64fac5fd8bf13d5652e8e28978b29322bc3d4889cb28f36246c5834f06a62812ca2c2db20360d02c48cfc93121650e0969690b2833fe47f4593f875653844fc593d9926423ab46ce132f6a38528bfd8a3237a45fa80ed01d26e957e625c8fe5213e57e2764d7c91d925a32c9dcc2d30f964e64b98ab512dd64deaf08ee6b2530bccc945935810e0712c99c5652b5964c66a19880a09f08b4827592f9ff23e42c96c8af2c864142c95c5ad2cbd56b636195aca0871b0c821592981160ce2c4dc8c33135649e0a79268b20b641470a52e98dee4ba2c92d27f2cb1648e8a08c50b24345049b8536dadb6364ca71cd891b16544ca71582fb05e4db2842d085243a4224bfc936cb23f346c69654e3911e538ac8ecd43310235a2c88d6511c8a6442c8dcd69323337e4c8bcd7d2db96456647908cb2270d04be49604b223382c70d990fa6fe56fac86c1251409642e0479278b21309949825907ae1e082a9b5d36b243952769d59651293a525ac82c42b085a3fa2c4dd0cd3135640e28d9264b203384cc288e14b1ff590cbc853c1a0c24f0470b58839ad635f4ba998831b2563f6042916cb1f7013c05793dab1f35da47f38533204963de48294fcb1eb086c8205065a0ca14a2c79c6512679454e8a98fe4b1e30bb41b780bf06cd63be047929ab1db25acb53889cb1d723643d988a4b1d356eca0489f0b1cf22bc3d488a6b1cb) (q (ReplayFast.packedGroup 6 0x11244fa934d329146be2de962b0766119426a867f05da27c438b816f332a02fc9f6871128ce27cc8d792272a960834d02838f2eed45e64fa87a122f14aae33f84d713e2195cb1583b308ca261495589f10cae1194b1583b3130a1c5c95489b9348605bc220844913ea1d9445785170f524bf485794a31f925b242b699bd341e27ca857c921238a159490652ab93d257544fa844902de1102d21c9f12c560ecc23285bd34425cfc1f096a8b437489cd0d5a49815e4b62b15c9fb0cfe0ef44fc89852c5669244f5805513f227c432b8717348656ec35f86c913e608b495590af281a575cc7789e8a15f27cc116805508ca4914bb695f502a654cc13382611da63bf48579a011fd206840c95a4393f227c44dc86570e2e1194a2a94a3344e3fac3b1929d156627c44dc945529465694923562b93f22614d2489eb00aa27e44f889b90cae46a43ad962b0d7e602c4f9822d2bae63bc4f4562b93f227c44dc86572822476438b94552d9169264fd83bd3491665639b9994b49327c42de985b13e64a044fc88f90cfe27e44c29a4913e21c5c4fd85bd30b627cc0d489f913724a04b15865723521d6cc058fed09ae08749ad9a432946053c2b697dd23a96926d2489f113f226e44fd9a470b7a616c4f992812efa27d438b84650e22690439984d72292513cd105a4993e227ec2de985b13e606a426b934cb48f27ec26a83bd13f60bb44f8961513e669162de985ab487528cc195a4193f227c44dc8717241a213cb7b562b93f21d8cb155a3fa37a5b42d1ec08d2a6568b64fc898511f268b2d1dd11d273968e62b196d0b46f08bc9455a3584c20b241635a0980aa0e6cd0454759f52672ca3a5a338aca4832d18d51d2f623faad17c7170cae4aaad16c9f90ca624ec8ec548b8432522abbcd42b294551e6a3c89f4a3871accb104f9f93f227c4c5e8657137215b48ec94112d9159fe3de82852cfe2292b30c26d262d51c6a3889f4af8b27a44fa97c50a3e59842b58f9f23865574bbc513190e644c2b76c9f511865bb44fa5a2b93725df2d14c58b13e5689e4f8865125563e9499e5a258ca2671289ac56f241960ce4fc93fb256260cc89a58edabae3f9ad06d6c92561688ed1189faaefb27e44c8977caf87054cb2259eb82de136c2204f0d83323fa278acf151e1968460b784db2acd53de210841b140944c643790b70a3a44c2786cf0d0801688e33f9a230f7a0a14a7b89f113ea4c24d089a0f052e0ecc14289f5115e1ef49a0883333d65852d08c9f10e2e688c14b828513ea4c244f986bf053611943de94f7342227ac1cd816f0766511c45792fb0162088cb0d97c32012022c941975d21563c5492391f70fc6500c3859028aebb050c0a2975cb4231afc2de87370e2153de4fa88af13e21c5ca2389f91372195c4c8977d2b1e46a4a7b9425338a4a044f95a2389ae688a98ec26d2639687e4709837205155367f4909300960b1ad11c9f1288e688ca1283b313f226e432b8985235163d64f981af02fa05fc8545a23b44627c4a2398f508ca19fcd1189f10e2e511caa69a1f0b7a19fc38b9a21149e0f7c4fa994927da20ccb90554da5025534d0858f5b1ea68340b7944708ca1104ab08a4f13ea22bc98499e7341e27ccabf98ecb1eb119433f89f10e2e27e4d0f89851372195c9409247253a27cc4ab86bf2a5e5b22aa6c6bf13e5688e4f89447344650941d989f91372195c4c291a8b4470e3c17689f10e2e511c232944d0cfe688c23289f10e2e0bb4a2685bd34420e3ca239a11343e293c22189f526124fb405f816f235e08340eb954d340a5ddad11c9eb00aa688c0b794670882111c52783df13ea4c24b7980b306d261cc99984b731e9688e4f5838f13e227e4d0f89851372195c906924728aa4a742b7962d13d202140899a22b41b119492383d13419688e059916cb44305bc2205a1f93f226144dc86572ef568462de928113e61cdc38856f58b865bd283fd33d2556528c83f55399c0644aca9c530993d215bc87f571d8d8e5c7287ed0fd216e4c22c76d22b329263b4d085a0182e66802d0ecef11df6588297dd2fb13e9686e80a9038b4331ab491b5a1793e608b4a995a15832e4b1ad09cc012a615f3e25c97ceb42317142e1964320165c9c98e5a0f93d6015411698eeb41368244fa51a782965912889c14b0332444aa18d431234e15acb685a0d82de1102898d1312385682e992932f152e27cad04c2c70f3e203c97e56d9adb2384aa35c9f5231651aaa0dd57128365692ae4d5c91fcd681e3d996dea45727d455788312016462c9155a05896e6162a99c9f30976054c90755f593e612ecafa5689ad126452a98d3792a6261f2837c73720dd41064f58eef2081589e25c9626af4b052c2099510b1df27ac1cd98eea29324d449b85bd1142235447191492f4a54cad01c9f91e9a3d4432996c9253968060b58fe4aa67263c95153f380a64fcacdfcc45189e66fc4f857af9372193c2b787190dad6706ce089f0a72b34949cc93951a7234ecbd78d31102a57fca9999ff98f6423acfed6fb13f164dec9b8fe4b3f750944b759afabfe66ba7aad06520b555ce8158901238a27ac39b95729ef33de47aa91c4b3f320bc418902b32a5500ea0189f2b03f27a45bd981ea3af2ab48eb59f79a8e61eacfacd5f26c967cec16925d13e167c64fd83ab097243c2cf7d2511a21) (ReplayFast.packedGroup 6 0x59d4bef511fb5560d8ca7989ef06ca5f4c4f78153223e087481c54f3b5560d8c1b294f31d6e3acc14789f513de6ab40a9821d223e40e2a79c36306be53cc7859614a23f53ec88f89ecb55b27bc8b589fab217642c4f5549993f237c4a4c50dda9f6268426190dca7374e6c4f55aab853e0a741b1835f13f60ef49f55aa98986465ad53c26321556026c0489f69dd73c2c75b8eeaadab5b547f4510b9eca442a8fcc4c523f141ee83d89f49e033c044fb5aa5ab76131499a5431a86227a2d51d5711fd55fd691d8ebd2fe960ce4c29832a5471cb49515aa184825f6ad4fd4a334a96a7676d8fe8a28f27b44c4851f228d6a5e4f6922913126a5a76acee11daa4aead4dd447263d409e6c59513204d3c06122931ea4c7498c4f859438096434acd4c6f733515a46b489943024e3f6a798cf311e025a42d4cc9ed0e4a580ad4bc64b2ba9450ea239142a25f4bc489792eb28b627e4a239a8323514d1e08980fb01fe03f407c9346b52b044c9e14f0fa1323c3c20254d78cba535ad49c9f5219a1e84c819480aeeb090cbba5a9194ea4a82931c56924c56a3e4d088f92ec56a363578fea9d7b48ec75e9038b51742ac0e5960ab51316f44709028b50f2684b539996b4a7694c4b95a8586924bc2d41c98513d96a0603b917cb4ff4894b7794b0ae3f5c7c7f2535780ee4d5ad3ec07725d54d4e1339352b2af27ec1769956b4f71ef4c5a5a7993e652ec35f9402aa0319fca805a77906e5afad3ace1b1c165944b8c91651b2d68ced1989f0b4e727dc16e824525d569c63d99762aabf2654aaf5a6fa8b661b2d36d35d0726227a7d1cfa71f4640ca9a3ceef21a64d1c7f45a6b93ee0dec254825325dd69a64f58119071649c2d11d0ab2446688ab15d62b1fd1699e1209774a1c327e47f4824f21c1699690f9914a34f3fa47ed91a6b4c73654b6d5a61924209b420a9194a967438ca59929eb4bf545c86a565793d6595c7f2804f2031440e7b29102b4bb054c11681c4b4b70e2c5025a59a36e1fe2a5bc07f296d3b0e76d8ec2b4af27ac4f9808f045a682476b5a55a8aa53147f557c5af8a27ea88bc9f50eca27d44c19116a86750ccb059610b4a72adc4b85a5193ea1e7cbdb503b93f612e49f2933a9ddb3bb440f903aa3ff0f248ff5817ae4e605ad27d5f72e2959264fb964925e5693662795f318d65422b06c7a92c19692e7518e9d010a435419e58bb93e21c94c5d50c593d215bc45990c4a89f23643d987830ff161868069860b31f169ccc751499fce5604a145a4193d253649e3577d85ba09a49a15339869202140899338b2eb0e3c13597c8a43f42049c28c1b3276314490f997513e1691e70d95bfa6fe56fabeec51f13221aa2c77c36d2de542be4c289709ffb3ff46c45a43ab7a62b2cafd36732bd63f64f5811331f9580662e9600aa97239c2c0886c9e333f949ea97d0b33f343ccf24ef1ad5e12e499952f9a84a0eaccc8593f877a64faa0ec9f710625072abac2d1258d56ce1b995b29e1b27c42b298bcac8f0ef4b235537984630944f795371e1952168048601253168264f9814924d159fe04791c8a5574354b1d55db9c06576ab61c8b12d85603ec0796bd1fcd5b9eb7383bd13f55b9e4fd96e7050a0a5c4fa87bd115e4aac44e967f34121d5c3f192fa9fbf1a3c34692a4b45768ac4fc52abadce0a5414d883325565b9c14b8831105e50ac419828513ea27c480293090e2e0a5414d87bd08ca1afcd04816f20526654388935d09ae4894b9089eb341e489c7ef933528b60154058940704161314a97904134364024a738ffb265e3fac81d9484a55727cc26b93eab41316f4d0485bd13d60154ba09643297a3fc49555a09873627aa776d4bb104240eab55c5bd3329519e4fa89912e354aae0459282af8b12ec87856e7adce27eab15cfdb3447098420451af93d2230c28f930eb3331e7cccc522d93e6054c91653018d6e4c02b73d6e7235e27a44f886c734465b9c4f886bf13e656ecb1584d53085688e45985b328c6144cc0587b92cbd46beb7391af13e21afcd0789f2a35f05bcb73962b076611948d7883305da27c436386c9344627d422484d70881688e457918b268146beb73962b076627c426b944cb313428ccc4589f904e627ab73d62b2dce46bc4f580b10cfe688cb1583b308ca5f14d1192ab13e21c5ca3391af13d601544c496ab235e0e6c4f556aba97a457407b96ab1dd95f164fa844909ae1102b73c9e90e3a16cc0b7867f13d222cc1d9846509ae1104ab084492dce5f12b55d009269222bc02a84652d560c9416382c934121d5cb2195751fe2427ad11d2ab02e605ac84f52aba55627d4b15844908ca0ecc0b784d70881457e4f590ab1fd201fc8af52aba35e27ac0589467235e27ac02a92ab2c56688c23292f902de52f48ae8ef1022e046407b999f1dda097c1638f17059e0d0425b95d09de327ac02a83b308ca52f48ae8117023203dc77890ab3442097c1638f171e320d0496884af096e5502776c9eb00aa1194820599f904e667a778cef125963bcc7768192a5f346bc1cd89ea9def3bdc97c5a21904e667a778cefb1de2064aa33d1af13d601541ca80b322ba05bca5e80f705da58ac1d984d508ca519c4f5811701660e54d0298732eed543ea8790d2b37b1944cde51af89ae46bc2de962b0766119433f89f10e2e6654d1093ed13e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1434196752d7d6c5eb3a96beb2bf3114caf5b1581a2034c9f289fa9d974f947659532b43368641d589faa39f2684ccb57f5afea473a75ac7b320513c2e7858eb51fc95976c1192572cb96c4e4fb90d52c9143b646190ecb62315a47f55b0f93da50acd86c9910cae5752cc5d98b13f56b864c49ae0b613128c8635a19b43227dcd8484a313f556ae22495aaac13050cb045b09b61227ead85c4492acd6c26d0c89f703fa07cc16f90c6a5cb04ac03d92e4b60711242328440a69b1a644f6523d8d124c6a887c79f221d68664f881f303f227ec0f681e3343227ac91e81fd269a27ccd8189e911665d0438c856f201e1afc82896a9105e20c4a2d929f29d227b2d83d71d201562c622498b108816c1628f92a8a69b6c0c4f481f303f227ec0f681e3343227ac91e81fd269a4a129b4cee707aa531a845d847188a4dc48409531337e27c48459369309659747fd9536b4336c0c0fe89fb03e627a44f689f1360219fc17690a5289a27cc39b99daae3b5c744f850dba1b66862d81c0bf016227acd80c7b335116bfe33f89ecb5fb1eec8125afb93224a727b6c9f10e2e68caaedd7192db6404caed5223a446106420f960aa513203c16989f4b3373cec79e983711b21fe2a8ac9f709465452d42c9f700f66a12867c801219e666a7bfcf7f25123db47f55a3db47a27cad7cc22302de02c4d7bc20f04156bd6c279930b5e734b49a5d931269634ead71d84b35c56bc612692b69fa71fe47e98800b5df187c31294a4b5db02ccba0889ab5d727ac473906eb5d35bec7f2909f35cf091cc8450c78972431a86ec9ef04d243728abc4b922ad6a968aa9aa52649519605f80d528c96b960a890faa8cf145ca335ae3a4ba59744f98ff530463fa2a14cf3b231650a2974c65125d166e6a4790b733723faac6fc90531bd6b863d49adeb07f3becc1f54158b0621d4436510da80a50ec8869414b49f02ec01f9a4eb5bf19fcd295addb5b648a4d6c87bb34a56b6e48287b912f16b66914913312ed49864f5858b11ba1cdc2de9294b1335474c4c95369e6f1344d024f399e723cdc9309a04b5af403433f89ef043a0822d6ac1a92d1727c4622968ab5a7083c98a5ad19fce1df4c0e4f2fab764302813d1c527e946268c48ff5204d3cae7818f2b1e5e2812d67d7f502963fa2d66c9ed13f2195c4c29ab524526832d65c8d93593209ccc05ac7898a4152d62d48f13e1565625c82df2b29453e4fd9225229d62968e298a4b58726744d194baa34f0ea4230953513d6465c8d390ab3583012480c59eb851a67aad5fd45b26656af64fd9225336d44be89789faa4e70e749395abb88ae118c5025ab993e215a4af65143901a433a897c3bd09ae0a7414f9225334553b640694ecb50727dc4fa9a8324d63fdc03d912f25d619548a1571b93ea22bcb8d5ab785ca1354d375ab593f2195c4c29410af8b27ec25183ab2f896ace4f4931325ba49acb9d573d930a5cf2d58d5f722d565ee8ce9a5312f61124cbd54978a2214bc8125a75b086578a9d1cd691b064e8c9d293ab34ea525ad14c9eb244e0874d149290b55f26844b75aad87f240e29a5d9313342205469c4eb7a9f61fe2c7ad6db283345946c954298cfa50a2cd9c7b1336566de4fd99b723954b9e4f6942b255149f617298eea21727dc4f485b311661c642b7910b24f956468db95910ff16a464fa9a9125f96aae1c8928a9dd73d3c7a6959331f227aa9bec65312b22482ca2c3932f8d4cc69c38c012105487e4fb89e913ea0df4466593793ee0b8c41d56bb93da557c228505793d249ac82b505993d249ac82c57af8d8e5eba898d13113d955ce47f9572ad5b5ab4b5d5149a3164522cafd95f13e13e7e7cf89eca1fb43f44fb5047a08e64dabb0c29f2ec14da68389368a9af3d04a6b534781e64d1a838d071243d693e74a9a4e9e33680478c5a65a0e26992d13da2713d951e6a3c89ecb407680c4f659c5b38a27c2d4bcf45352d51d67ce9474b333209cccc575d9d265d72837d06f13d5668ecd189fab1a363444fb5681817e5a02be0c7372f81637e41498dea0ab27ec82a9334a6af0ba49ab535385024d4aa5bc0ad296d4ce603d9338aa9f0bcc0d980b72a9d672e4f999cb266147fe17891fea90b489ca4250078e76401ac57c82b315d4f6641593d8b0073a4cc0157559e7e5d52813d0271b1165b6cb69944a7d73a8474e9536b0873a9c7519536a23f4be492254f386ca0d7c1b189ef29e6447c4fa828f0512610c9f589f926fa3bac3de94f306c6610c4fc911f13ea0a3c1af828927d66aaca12986913d93baebe9933f043a3bacba1808d25ce27b487198bd24595aee342902b0d06402cb5d537d86c60d7ca7989fb097e472ca2d911f13ea0a3c14493eb308627e44f7836513ee054c9f2808d25ce4df487189e9043a483cc5d89eca23f447c4f589ef06ca0d74116808f25324e6ca799aab06c60d7c3de89fb308612fc4fc933523963c2ca2d94192fa64cfcafb98f513da4b9c87180d9317627a2a0cd4252a0227b288fd4f3355627bc1b1835f06ca1ef488f84c313f64cd4c21942513f2260c4b886872f31447e26194f3355627bc1ae836306be0d943de97d3223e3acc4fd93353086472c9f2942513f2516c7f7808d25ce260c87189710d061a148159419011a2384973937d05f627a475b934aa83327dc41794189d6f) (ReplayFast.packedGroup 6 0x1c84991579baf3627baa72c9ef03425392dc2c9ef043a06a40b79b84a9cb27bc11694e49f3b3e747d49154a55727dc16f92aa9f6b49ac9545b3b93f226e4d9d5b77b6ee27eac59d8b313f550666b089f7277a5062835c6bf0e2641aac56c8fb315a3ed4a7e50a3a1461fe2dcbc56d0df221d49855b9593e215b4c5e5b939c2638544ab8423313227b2818d031326146ae26b91aab72327ec17684d526655abeb5789faadc71eccb5782df2dc6229adc7d7450b6607fab82c9fb05da5c12844c8ff13e24714c058f6cb10364c4c40984f21113c061b796f2a5170e84233928aafb35f64780590793de01542359036af1f099cbc74e979d323a5c26c9906a3c723e48f15807938e601aa52c9f513225292dc6c7591fcd6e2e14684d50881649674c8e9732496e264f4856921fd6e1e02a912ca01f27a42d9900ea5cf27b479f8f3b1322145c9735b8593de27cc2308f10ad3b2e9c5d296c72d3a5fe2dc1c9eb072649c2dc0c9eb072602fcc7e5b7f9ea25ecadbec9ef00aa59328f4c9f10e4a47a2dbdc48b09065922dbcd4fb08c264e2819c9ed130a40cadbbc3bd36495f5e3d997d6b6eb402c4535b73b49a64f2c63cc453499448e4c1875922455f4eafb97d2aa9721d4aa554f3a9e6631adb8d4bb368a3f3ad3dc28d34f56dbe9ae88e1280d6db6a2d96a8b40b11bcd02574183e607f4ba09b2f9d363a544fd83c321415d06ba081f903da6cbc47089eab65f27bcd9796eea72f644c204581d8f026072788c9ef248a5db478895f4b3373d4cccd5a8185be3f949129a80a7274e4c9cb984f1a615fce25c97f2b6d73114d265b6991c21dfcc1b87f8b6cf42049ba5b658972406c9a1590393ea1bdc8fb9902b6c71e84a545b6193ee01ec1ab837725d56a9e9119687232a052cd535b5fb58e27dadaed0ab2446098c8ca5b5b822602140885903b206550adacc2e5230540de4f78153206d6d5e7538ea1255627dadaac9f90ebe24e49535b53acea459ad6acc8735aa6452b4fc8272d3d6d4660d993ab69f6b5484752a7a54e27e2da6c9f7203658ead1cc9e9116616b4d1c5b4b8b4e2deada4c28b260958261d79608b68f53cca165b458e7252eada1cebd2a8a48eada0c97134a65d2ad9fc83305da4d02d9ec9eb244645b289dc9e9237a44eabbdd77b13f16cee4fc88fb2441461e4fb8827230d5c964fa851f2e49589e2359626b6734714d5a5b3793f612e41d59138b18b27d43d489ed13ea2624c6255ab850a56aad7ad21b35e96cd63ba87553039621e4599886b66722f4d8d5b3198d231fad63c9fb09720b7c99d5297a38a42bab66db1b114220dcb9359c793f60b7c81d59a793e21d7c48799a6b3433494928994cb5eb6bd4cd055a793f60b7cad34ee193f606a4d92530d81625842c62c9e913ea22e428f98c528f24c32769ced31dc20cf2c13c3890686609a835c7310e216266bd898989e973d1c7a558af916649862b785e6b59f3bbc86a57cd93f6668cbb384b913ee4cd445997cd11415d06ba089fb077a5094d0c89f9248227b27a5cf491e954f4eab79610b55b0fdcd565b27a7fa650ad94d02911661eec80588a0ae535f3416f9728b3f32684cfc96a0ae535ca44fb5157a2ae27eabb3c9fb0972415278dcf1b2a994fbe13293eeae8307f40f999a32e815d461229046ae8307cc0fe97410f6640a44fb89fb09724152860d055266a27dc41997aab62b1c744f8980b0cae158494f50a5a14a27ea8a1c531228555b6ab6986313d155b6ab689f3362a07f40f981ed2e8227bc4fd9b25218254cc4fb883320125d44bb386c913e15d460f981fd362a55b44f99b25343227e44fd89f7218220cc25d933728b65d444f781ed2a664024d9481f92e826c9c9e980d3019a66ac4f58ff1237a239c8dc9aeb251d57d64f981531d7a57d4a998ed3359d6bae0a991b7363e437cc9c556db4325d04ab689f735d6498405889e9315e27e483589f6a4c307cc0fe9a1913f26c54d94956d24c2618c4f4526193ee209c93099c72ea16caed9589eeb5d707f4ab69b1503e603344f58737017e27a40699b29343227e4ba09aeb1fe242828b3c8b922cd55b60fe9b1503e627ec25c9054a4ab1c7492a5b05b60a27b2851cf63100549864f591bd24c1495633f9254b5731c64d5c517fad3240acced5aeb93d6162c4fb9aeb22fe14cc3b188712146671cab65b29b65227ccd8a9a1913f207f40f997412ffe5b34d9489f3362a68644fc81fd03e65d0405880cd13d223643d9889b10724a5ab66c9eb35d61cdc2c585332d9a27ccd638f9b0d7e27c2b66c9f72f2266cc85180bf2d9a3f9cbb389e8a52f4a5ca2d89f10d7e4172c57c8b3315e5c9cd8d5b2f80aa6cb64f78151365711ac81c507da1c64ca2d94db2913d202fcd8a81fd03e65d04d92979113ed58be4f6851f25596ca64f78f511e926c54d0c89f903fa07cc0f69b2913f66c944fb962f20fa27c4ce2856f2bea5ecc8ea5b29b43227e432a89f0b64f5afc41c90c0b64b27ec25d9054b35766ac4fd5b238ebe3faad78c2c935e16c56d8a89f0b64327ac30b88d725296c7e8db94fb20716c76a7d9038a54f4a9c54792b2b637227c558889cb633195c3545b15b62a27a405d80b727ca27ea765c7a91306694ad8ac9fb362a50940fc81f303da0f141de83c32dde27acbe089ef13e63b2c0a98eb1207253ecccb5b15b62a)) (q (ReplayFast.packedGroup 6 0x259ca7d9bc12fc66f0c4fd84b921424cdc7f88151284643ec1ff83d704da27e4b5e97ef13d65d34ba18f9eafeb27cc0a984c32cf65fd2de0c9f137820a3421d9bc3250a27a421d828d13426f044b289fb378612e44b39a8913d625a44b089ef087e10e4a7d89ed0e2e6374939822304166be47cf820d234e0214aa79a6921665254d725bc3ad5e455ade0c28b05225f8abfac9ef13e6054cbf1821d24865fd280bd65b0cae27e42519016b60b27b44c89b04b58327ac08a9ac0a36327dc80591b0b0bf46e4bb156018f7a0a0cb00587da01a4b5a840d08130fa304cdb34ed7819a088c0ff5915988a27c4bfd991524ba3174c905085b5c64212b1ad45b2395542633f9770b427689ca2a98cf9fd64fecc675bb3a1aa4bc2cd5c9ef00aa088c77753ed93d62e3caef937ab77b300483a560f91aa22ac453568b98024dc2ddfcfe903325ea2a69d74329a64752a6dc99129b54c1e4fb89b9260d45064f993e9342d519ea3389f4a40f27bc1119b7cb0eb12e4135996eb06f3cecc1b9874ac7b4ccc4f8945b0cae58f28a2d1450e3a481a894d447056627d428b9128b45f68bc4f659d7a6ee57cacdfc9fb09ae3b82826c05520994d7e9af948eb75f1d9445792fca1a7434c4f75b9bb7364dd69fe90d3a476434c0a5804921a96e6e4f7977d26863f941fe9b9ab7570b54976553191b220dc44d5b6593f60b7cdb284a12665502e4f8856f137262eaaded5bd281558164fa851f11724992965d2c9149e4b2ac15d82b1dee5812b44cc6533fd690ed218fe6b04734444fa99ad30fe578c696984330463464c919688a0eb41d4c3e8c133361475e8eb89f69e7327e44f697712dee145c8e2587998024de28ebc7651372475cc3c5b73a0ee6dcadddd5af26ee4e34b2e9bbab2071be4c815011b76a4042c3fcd4930fd48766a4921cb0f73524c3d53939a8e4872ba4d7492725657eba48d32abff57fc9c9508f98fa423ac8acc7d32294cc69988c52a70f4e1c6295377a70e3152ad7d3872b5d611ec239376a6e3611c9b85379b08e3142840d08126f14e168409384a0eb41d49bc5aebb5d627baa80c9912a016cd6d9a8fe6b34f2434cd34f119e2227caba8ce992ea145fe35f917eabeb57d44f75071a0e2657adcec2af37396da67a29b68b62b3cecd8a5b03850a6c0ad85c3a936153cce7998f38a217442c4f8559180a65642d68d83735a16ba68739ae8a26b44d44f85623920a588adc2db8513e53a5e0d98e96b70f6e1c4f74f0185063c02caec9a132b96d1e16d9b46a1db43b44fa5ae785026b9ad84c2df36115ca61769728b52b6a544f45273845249cab25c9b52c9568a61119a28b49f0a1cd2754299e7a50a2a6bcf4529ad5bf6b7e89e8b0ef61dc4f55b978b066e5a891d12313e964961779924a547261c45e92a2b1bf1e9cc6f5a979e826a5aa3ad47513e55d760b4975cb6ff3d24dbf58e38cae638add4dba916f642049c29387180254c4dd5937513d62e44ac99847375e66fcceb57ad91ba59d44535375b7522dec8409385270e3004a988c55375627b460993752f5a69144f657ad93e63174af999d72f5a4504c258c7b18ca31146275ba9b76e3444dd485b31172443c6009083270e6ea44fd9bbf376e34445c890752a626eac62a89eb016216cc26b89ef02de088cc63938f33ae6d3cb45820b01be583c9ae939ab75327b4dd49bbd13d61694ddf89fb09ae1c6433f93ed3345540632b93fb0eca26e44905ba993f60ef4ddf5bbd93f6678cddf55cd8f3e5732ddfdbb71a2227bcddf9bbd37721ea4dd489fb09b206a44f690e92a02596ca12980333556ea64f689f326626ea462d89fb09b219fca809bb3284a684ca84938f369e668addedbb7377e27bc11180b10b6627ec688960d11721ea49ae9b1b113a5abcdde9bb70b663444470960cb77b2e4483a9bbd035212fc9cd808f2c6a045476b8149038a617c4f6867f2a026b8487c942537816ef69989a1318aa6eacb2e968b33ad6f06a7d9244b77f6edc2d98d1113d66efc4f59bb71a221ea4de089fb05da1364b0a9bbd13d96f064f99a4513d96efe470960cb77b5094a8059e389aa678aa78cc1b309664ea94dc39325353b5676a94f0b6e74e34db9503fa662321cdd58c55207e64f46229a4cb77764f481f5b73b6e640faddbc9ed266256bc6228c53271a421c9c89bb7349946963db91a4b77300fc0b697d1851e5f42ddbcc8713e2304cd09867f2cba6ecc62e8c6918fe612cc9d8c1b1802420addad07527096ece83a908117225f045bd5bb1a38a4902dd7cc5518a2494a8d2c53323496eb60a9975eacbb27cc62d925d3661612ec2593eb2f625972839d09f20e56eaead78c552719542662a8c692a114fbe16e93eeb753316c4f995af27164e3492e8c4718a56e9e141829735c227d2dd2d72712f56e8e25c91a6b3e74d9ccf95ba193d227c4392856f28c653a494f599fb33e27d2dcfcd251a5a40c2989cba70c522e92a4ccdf1273e4e94b609498af535ea44f6584193d248c4c209312ac471ec4b114f5f9eba3d7adced09305623bdab00d50113e967cecf99600af0727c44f687170ca24cf47d29320b4f31cc4d3c52098bf217dc3fc5257ad8e65c492b9208ac8327dc1a29640a42f485cbc18e18b737013c81c5753a77a5d4adccd51d2f625352da3c36d368d53f60249160a09f27ac02a904e9f53) (q (ReplayFast.packedGroup 6 0x6dd49ef8ec713d94f7edba89f30976054c0d493df24c249a44f553dfa7be27e44f981a913ee702c3649b7737e1702edba925513d94f7e2d989f3035212ec1d593df13ee22cca0c87b311394f7e1d581a909760b7c9ef5bff8b666ffc17684b9381663a4add86bf28be658c8ab89eb33f227e2c74db75281227b2d7cc9ed18025474d7c5af5b05a6bd2dffdc0b36ea49844f59bff2b761afca2f5bffb6ea1eccdff5c0bb6ea16cce0598e913f26dd486f89f705be12e47c681a938121b24dbb972730d227b2e05c9f31d8e27b2774cee930057026dba925513d963a6dba85b313ee6c24c7489ec9f030eac7c05c0793d6088cd0c9018a5374a6c4f55c05a016639a930d0df24c1700e8db901525ad5f76b9a8fe6b22b661cc8a5881b10235a2a1dc9f3138e50eaa15d5bb30895c3638c970d28565f72e00cc0126f162c61d998b0a11f6ed4ceb89ed18024de484751eda91e47b2c19c9f911f260caca6c7e50fee6532a85d35d11c2542adffd9db1eb216cc86f965ea1531614a0158c18d663ea2c0bc7b31342467cc1a52618b666ca445985f10bfe49849a48f53302d437e363868333b56dd68db9227201e56ec35f89f336ea27ec0a990df31823fcc8549a00b183602c299945f13d53f767ee98c0b7fb3194c255b75a01e27ecadd86bf28be27ac30197290bde27cc38486c90d8e1c64df889f92f8a27dcb9398af11663d4cdba5bfb9ff2066435d529993d60e54a7a80c525313e0617284a31f0147b68f68feaa5333b3494c5bf9a54e516cd4d52f3a6c24bcadfbc983238a25c2b15d7a52c556fd668c9b14b29b34ecca65bf38e3227b4df886570ac24274d5e5a37896a0e5cd1b5bf193da261432b92412f7a23fcc764edb84a6128c76d5aeb8f6619fcd7555c5b3a25712c25d7fb30966452d88d45b2cb64b2aa44cc5d291227cad8acd11362951e668c9a88b0bf2684c2f50ebb132648ad8ada7535e65474c905a759a2227d46969af3326269d4c905bebb66a3faab11c8292c4563b64f6942b31d9431e7b08f5d25596eb62619baca1d327b432b90e8b29b3494ca655e789720eac9995a89b2be6a22a44cc452912579a97fc87925fd403e3d9900ea11f317463289f333fe423cc258c453241579ec8a984b2ff54e8e4fb8d612745403e80789faae4b26744bf8972a28f4d741c9967ca01f403c4fb914709ae5c944f6867f0e325c2432b9869284a47142b0909d358d5c964fc9b3713ed451e8a3900f2e4a27b480789f702de1c6433f9227236e579c8db9227201e27dc0b782df09466c2c86381b337d5579e4fc960326c20b7c8ab97392bce06cc0f9922521664b62b92d72513da19fc38c970930d250948e288ff36be6c52b92d72513f16436871845d321a5b42b92db3713ed451e4f6867f0e3227d445c91470a3e2624b9290eb28f26c42df6c5692d9161fe0d092c2b60b6c144f657af86220c6c94c500f93da16cc2b788b3201e17bc39b8603210a27cc81488a72016508cbd789f8a01f27ec4f589ed244e46dc80789ed0ade1c64906500f93f26864807922713da16ccbac88b313d669b438c856f236e686480c929930fe3d4c1d59bed09b207d4b2f9bf133e16fb6c3f8f53011616ccdf69bf32e6657dadf9d87f26c23d4c2d9975937da5f44df75bf1a8b65c72df7c4b92e6662cadf6d7590ade1c64b2f971d09726afa807d01913ea147cc3f5b058cae6c12a4cce452932569c6af9a88ad472684b5159c993f226e4418900b238a6722c3fc8b30b661c64c3f900eb7d7579c85957dd8cae5f72df4c9fb09720ef49995be7a1661102cecc9f704a6128c97750eb917216cc91391b721d6179c2f789eb023602c480c531f93ee094c251931eb3fb26e4cfe99d8b7cb1ce439898e4a393104c1d5814d0976100aa7ec9f10d7e1bf499e5a9393ea22e44c19a929d433a8474f89eb215602cca7e582fa6e260b468889f531c269d490850858b5e1c7428985e6a28b3cf479f91449e2f36246c595131e2e223c4449084b5c76b8cc1759559ad26552c09c4d5302561fe08d98aeab8b66b4ae2987eb2ab37c44fc9753277a5b6c6cc8df932a94c463bf90a2a5e74bbcb1d92f313d2438caa987192621513e4d0944eac634d7447088d92c624722b3fdb0131fe40a44f5935d2cfd6f8ea4b8feab7c30eac8cb510bad8e54dad83db0722156f7e257849d2675498638c9260b0db128cc365ab9b57227c2d7ddafb13f16c0e1d99b02b7bb27ac111961ab083438c2eb9840b5ef133cd7b5b5fa8b626e4daf5bdbac12465c7f45bd9b6ce6484c168d2531c25a74908524f82de559a749ce9327d2493acc1d82d3096660a90dcd1b24356f5e913873703fd6f56148817336156f4e8599b0aa83320cc99a5753aea65062de8cd691ad663846b088af1a216f3e2008a6908096f369e7836b11456bc6d7889f4b79711accd558d5932226d445b98d4b793267cbab550581625412de3d45b336d6f162609272b46b11ac02a839534695ade70989551c29474e8e996b6b0f767dcc27987ab5f366c4c905a89b35a61fcc27d84f1a594a1685789f8ae9b693c7f251058a324412876d7430e2e08028c5c9f5231643b47f3542393f612fccab51ab835246aabf1d5171fd16f0626b83b308815fd6a7d8291051610e421f89a113de5fd44d0896512d2258414689ef087e10e414582910876) (ReplayFast.packedGroup 6 0x1afc89a9594a8cb27d43d0876528ca4be4b7690c9334658f44f481db372a558c87194a5247e548aacac65713f60bb425c84d91dd21c5c35f89e9017e5654c6d9bb90512578491290b0ab2b69144f54fa793da19fc38b89fb097227cc35f925d18b634947228e231aea367c3d99a452e4a27ac5c89bb52b5e4e2c7d39165366e56544fc8def0cae261492097bd36f2640ca1288ff1ac26d7cd639643377a42749bb8c452ac651548f590e32cba313cc4486fd18ca67fc9c79399223a4e74a0489e916f6576c4f5822313d2618cd60933906fa3ed47f492490296077cda155dbab26343cb45908d2bb53e9e4f689f3348a27ac111867f0f665c9438b89fb097227dcc8189f937c20eacd0c910913d23e9c4f689f3348a2e44dda89e916f66ef49bb965d375227dcc8189f9225627ec25c9be11be2357c6cf8e0324ba316c7228e23188a313c63299ff18262e44dde8c4f18ca27acac98d251aea5a2c84697491eba44746c0984d274240c49d293ab2b7e386c70596512e32365ca89953735213e9ed6089f5131222bcad195351fd23fdcbdb8f491ea21944ce254098df619fc83586bf28124a8cda29193115a6192884c9fb07561ecc33f84b90d7e5a4c2d999db0ade4cec814873928b6234c95194bb20596a46600936ab20719fc3d997250e2e1afc32b99532d864904bde89a311fe590c81488d329764cf2d49dab913ea260c3d087190d7e22e4b259a93320641748179b5f135e1584a12993f23de268c815875922466a4495385cb22123e9c9915549aa924c2a74bc4b90726088c74b808536b6013cafd52199a4a60bc9289218aa5301248bd4f5d9a4a67447ae55dba74a3494c0a8d611c0635d47ae8d191b0234b46cb95db2e3254a4b2899311c163a74b8d93b13202691a968da4f13ee0df416f9ae92eba54527c0c4d91f01549e1e69526a84f05b4afb942729fd43d64fc953521ea4b42ae5c7b332d55ab6261815328fa6aa48559a8b08d254d275bc26d1d6d6b961d79ae4b3930eac9234f5580923aec80c5059b05a40c2ceadbe11fd140c668d8d2d206141c6cf79218afd70b6c1c997eaa117422c8384ea5875a4372807d00f33b543d6aaf95a29deb3bd487a57f1aa525fc2dbfcc7336fe31c2753cea71d4a474ab8dcf471e92622274fcf4f1ea2622274ece9d1d3e474a82dc3ab37c2416a845d7b121153d76cd699ef28f13b36ca589fab78726e438b86571eda5154de1550998024202dd7dbaf13e95e86bd09536aefb4aac1269536a87750eca42906cb297652c0d4977d13e53d4eaf697a0aefb27a44f6977d017e19fcbb88f53348a54244f587b324d6652c8db84b907260bb4a5e8ecd1eba678cb8d89f733aa56227aec67f2b7661a4dfb94251eba58f279cd5bb0b8659cc7aec1db24715df64f69a452a121ecc33f97711ea6652cadd977d077a3d74d65980113ee4714d8c4f5d93da6914bbe867f0f666de44f5994b13d246dc7ae89ed348a5df4a84971b1e723d047a1883132593ce63b289b913da19fcbb88f53314a3ce4bfa816f36153d764fb959503d207cc0b78f5cb63312e416f95a72666516c86f4f5da0324d1c820505b93d654d48559c06aefb1ecc4f6867f36f254244f589e92ee249ac7a98985329646dcc3499dd37ee702ca1287f31fde170ca0e96b1113e07a40ed81b103e24f3c777977d2491592e45b964ab80b45cc9955b6ba6ee6dacda753f59c263854b6c95d312aa5522b29d11d28f24e7c9d29652a5132dec4f49931269634e469d992125122054c97937aa0a70b7c86a9052a1231be484852fdae325276722949ca5cb4b944f4577d93d6565425c90ab2666595c17d977cae3727d43d489832e363d4c3b288af25fa1f943f093f5120223fcb219c04a7eb27d43d489832e363d4c3b288af27ea416a7b0d6712e995b0e38d89812d8554264f687170cae261433f94a32a11652eca58f611eba6c644f650b1a1625962ca5d94b137241648db89ed0e2e195c33f96031ea63d54d2289f333924714a0b9240b3931c5c36485650dad54267aa92a8b6332614d8c594bb2963d74a84594ba0b2652c4f687170cfe580c7aacf531eaa415aca5c9f7236e1ecc4f69a4513e612ec934941730d15426a8489ec9eb31fac3fb8978b7875034a8059f9a8b65decab1945536455f76b3a97dca0b34164cfc9bc313061ea425c8f593296260c25c8f590f521d94d849269339225e43f997aab2975074ca59bf7238a1fc4b564f598f523d647ab95cb12e25094a0c5bc3b3f2416445787b313066f0cbd587ef0fc21fcccf48f5332925af42e19795314967e64fb84b90f3e67e44fb82df22ad67e6934986913d963a6ad2929ca6471c4c39886f52645702e3cf867f37ee60062e19530b6331c5c33f9b18a62f433498b51fbaa5e62f4ab1885523f549a6a129054abd3159441595e8a307590cccc50df93da1c5c32b945534194166cd194250f420bb48ab986913d94196bb5941134a93e467c89294a0b751c4952905b20ca4162cdecf491ea266f2930c3ab2ffa6e2abc6c5b32f1a6dd476389ecaf1b4f7cbc69260b71711842249b8aaf1b27cc0a99b7530d65e3429990dea4c327cc93093df13ee5dcc25d82e5230649a44fc5a0d93f227b433f89850cae6ad4d0657b3a5625eccc0096c8a4d31b24df850dfa1be402cb505261b6ea49544f653df8b66)))) (q (q (ReplayFast.packedGroup 6 0x27b4a8a89fb247e3e9c4f692d113e65e7cd07519db49e6ba2968c9f935c227d4c7897410cfe1afcabf9a4513d66f7402a839b04460454a0390090116693c96896fb35d24d24bae972721565654d6f8ffb049e46744bf89a112de2414b53944920521ce446989f10d7e19fc4f894bb0e2e5e9c99e85650ada1944df196fea47f3e9cba089ed247e27ccbcf904ea90b26bc4da8a06a47f54544f485b313f61eccbac89e90cfe5f044f597410b663b1c91389fb13f26b844fa957f247e27a433f97c113d65d042d98ec707360154a42873937ba55fc35f9ae113ea1c5c4fd82ed09b25f1cdd393e313ee4f3c862856f26924514b9391332b2a4d3ccb2523f8736015476887b3247e27dc12984a334a64674dee8ebf13f227dc12989fb094627ac826808b00aa6f7414390e727525bec25784b72f5e48bcd3592ef2c923b949e7990c9d7f3afc7619425239d3b0e7619b9d30564bcc92557a1aa3a5ec4bd0599798026d9abe3c4d92f8d655e46a88ab113d4f366ba93cca13759c484d974caf8f0e3c14197c6a79b4f34c278d809db735d49d0939d1b0245946af9478b09f4e4cc27921ca7c35f3caa64fa79f4e4f844f6979f13da4f847d38edb13d602c47d3808f13da19fc38b93e1134227ec0d4821d097e54544fc99570f666b7cccb9a87302e5654b519725120a27dc814935d11be234cdb79279236e682435f94bb1d8e1b9c9a49133204a1a6499e4edb93d219fc4fd81a9097e545476d89f909b21eccd4398172d4648fc4fb579f8cfe27ec0d484bf2a2a27e4cab9b01302e27da9f0cfa713f606a410e84bf02a64f8426c81fb0f665e7cd8085bd13ee6cdc4fc89ed30b657d2bcfc9fb27c213643d98fa702a606a425f89eb011e5e7cd2e86fd13da19fcb92997313f20eacc1a89f7221227ec7d384bf03524f840a989eb2f3e023cd2e86fd13da65cc4fc83ab28fa6f840fe84cf09a20874d609a69307a07f438b89fb035212fc4f5808f34ba054cbcf81fb099e136416f8489090227dcc8189f92d5a45dca7e965b25ed60f6796983d1409442688489e8b2e71c5c35f865724825094daf91ea9e5b3cb40e581cf32e54f867d389fb035212fc9f089e913da3b6e4fd9693266a6034a12924113f14f867d393e113da27ec0d49b2f02a6087425f87b3348a23842de9a3d2bee57d44fc99572d6260329f0cfa713f606a44f6867f30c6054c25f89eb011e1eccd2e93e113f606a425f89eb011e69740a9979f30c60874d6089ed0cfe1c5cd9794f31db6640c920926913ed3b6e4fc8edb07566034a7e96a905e6596c24f8f732d5a595a9f0c9f513124f84ad194252eda59ec9229615063e3bf4855969aabeb19fc9209b79284a59ecafa551591f2490276dc9f706fa0b7c4fc84a304a63b6c1d595151fb643d2d04c4bf360240a44f5935d011e649cd049959257a427c0248ed32cfe3fa2c53cd1113ea34946c48d8b314e3c5c4448d3935c564b6c7b992cb04b4d74db7804f2bf13e9e7d389ed304a467c4f68fa733b2554c4f999db343227ec26c84a305da6514144828f244a66dacedda4513d5554ed7089f4b3b327b433f8fa7134267644fb919f13f613647d389f313da554cdff85b30ade55fc33f871713421afc3d999db116641acb9295950e725d947f188d331421ff48058fd12109554e4f689f32aa6467c4f49bb937dd554ed2289eab3b343e44fa5825b40e27e2acac67f130e694ae03c9eb00920484e035bef93f6136417683ab37dd4e565d38ba532e218d4a71519f9f4e26844f986bf13f61eccb5189ed0e2e19fcb6f9ae1348a6b7cd43919f2e4a41ac38889f913ea46744c392270e7268649ca82df2272128c129922f1dee596caca837d35824aacc12902921c6234cbb2559593d248fcaca99d92c92554c871986523261bec99453959f4e1ecc4d089ed2ec62414d6f89870e2e19fcd4389f30d7e1c44b9296a313ee40a44699be5368a4e54807856f3256597c37094e935f94e567d389ed0cfe6a1c4f9906b0f665c94d6f898713ee40a438b86bf0e221ce44699b4537ca47446af8c5b24ba69145c89bb52b5e4e2cd708d1118266ef49bb965d27225b7c4f58df11b3e34947228e231aea27a45bd959338023194cff9395302a44749ce93a518021c5c4f986bf24ba316c6928c45344a54bc8f5937131121a4c84699ad184a36049b5903131c26552acac9eb21aa0124bd7523f93d215bc45991452cbd3e9e4f989fb13da3e9c91f9b3713f25654d4989f313da3e9c91f959513ea1e844fd84b909b26cdc4fc82ed13d202fcd22867f13d60e4c1119a4b35825fac9209b790296509493481f136855656aca96ed366e27e44fd84d905da1afc066994505120a3cdf956edb48a27aaacac36b366e27e44c2865713f60bb425c84d91dd219fc38b89e92b2a3ed4daf96350786076cb76944aa47f27ec7d384d905da27b44f986bf13ee51944fc95e728b654bc91f89f50f422624d12989b13f63e9c26c89f7247e27d44f689f30d7e51944fc82ed2bce516ca9789890f4212e4cb181f103b607a4d0c9be11dd227a4d2289f513d66b044578e9732825edad12c7171e923d44d12523f93e63e9c4fd89ed13ee51944fc82ed09b2579ca2d83ab0e2e1afcdf78fed2dda27a42b79b06addb6ee4d2289eaa8cb27ec26c82ed0e2e12e435f8657130a26e4a3289b90e2e) (q (ReplayFast.packedGroup 6 0x5b9cbc789f726ae6804c835619afb611841de84bb02a659ec922906f2eda27d40b784d72ebe2364136822d0976054c4f686570e2e63ec23087b32c326874d758fe90ff23fdc0418965342e27b438b83bd035e06b49f490b31e126c2cd379a0cb42f6974d0b94fd36ee27da837c9fb2fb641bc1de9b84a0df5d7c4f588dd20de135c9ef994ab7f36fe495857dbb40e27b29dad3b520ad5ace68889f532625acc9a5581ba02a27acc7d8ff113e612e4c0d909f3582023c9f4933d25760a2c12397db31556f66dec951d305d41be4f585bd20dd5a767b792acb4f369e44f9568993e6316c92e9688a69734945c889eb32624d2cb4e9366a9df53bc400826d2f3557066f889f91c8a35ac6c18d972e325944ae08df92db65d4cad38d5ea7474944692981533ee380c4fc912b1be2391468c99a1309e4e8c92c96532b4e357ac36c9fb05ca61b2bafd75f2dbe0ef44fd56dfadbe5d7c4fd84b91e825e74c949b5f13da195c38b96df34325d7c35f95d713ee5b9c33f89852946670486f99c51d9a25948fe87632b1a6e22bcec9f3043a58540a9979d03520c9490755d78d7e575cc31992936be27b432b87172dbe5d9ca59969503b64f5c1be867f2ee2175482453d7adbe1afc4f687173252195cdaf94552ac65d9c0ed95d72966618c4fa89910cae1c5c33f97712946548c9eb94809e8327b4d039928a7df4fbcba65b898ff62aa43ff50ff91f2437aaebc9e913da5b7cc9489fb2bae27dc2b784b92d265134b1e55d7abae27ec4f4992913da195c38b96df34325d7c16f944d36be5ce4bb3929f244a15847f691c521bd575eb6f89e92bae27ec9ef85b313da64a44fa90ff1322147cdc487a911723d04363955d28ae5c347f58fa536be47a2aebc9ed2dbe5d7c4fd82ed2c2a27ccaeb99a333c669144f559a3abae02fcb6f89fb05da5134c9489ed0cae1c5cd0c89f536be668c33f929f03b64b9c86f9603238a49ac91c55d7adbe27ec176944d325227b432b8717343227a4daf867f130a4a7c86f95d70ac24712829cff53226414c9ae90092ae167ae14699eb2b366aeab6fd75f09ae27ea845cc5d21154f0e09493c2a68b4d149e153c5a78a3fa2d0cda1913e65d7cb6f84612f0a64a40b789fb09726f14c949b3713ee5e1435f89b913da1c5c32b952f344a5eecbaf816f0f42260c4fb8765283a22bcd289b0b0fb619fcbfa851731496f164fa9bd536160a2cc5992251ee6427ad09d4a334256866d9b89f728466c04d0c56dfb2521eccb6f89ecaf0b5d7c26b89fa9ee76b941ee8f72a62b0e2ca4a5b5b87360154dad504d811641328d5c44933d564a64fc975f13f664a48d5942313ee6c04d0cc9fb03525d7c26b9a1923565854a1189f7097e1ecc98a89ed02de0874105820d2d52127c17982f12f0a27ac0479a6935766f14aa09bc126b65d0cbaf84d7035212fc853821d0d7e539ca979b9121d642ca9add92726b642cc93c90c113e96e464fa898928d54c564f485b32eb159064fa87a137d253aebdb945b2a5d64a64f989ed348a64a4baf89fb09ae27e4d0c816f13d6088ca7589f72272662c25182df095e12dc0ed81b1036659048b68117023242acaa08ef7049248940278eef08ae6aecacf9314a2db27dcb2b82492c760c4418d916ca9d727ac11199292ebe27ec26b89f9343205bca759b9131f6118425c956705164894c5996a9214258240a8980307ae102c1318325063e65a2938c9eb22fa022c06c9270b72327e44f9992913da6e44baf9a2513d6088c4fd9a1913ea12e44c4992d28d63fdc8d3592d93ea689435f89892afe64b4a35922b2a5d53ae4fc89f3325227b4dc8975f344a68644f582230e2e27ec3d986bf08925584a7589f528d63fdc7a7952f338a192c915992d374548ae420922ab7235d7c4fd84d702de6e44ab3975f13f627accf189f5115e0bb4d1282230f661afcbb081db2e42516ca9789892f6d6e46baf89fb13d6678c4fa88af09ae0bb4c398393344a088c38b87b30d7e6864ab08447088653acd288f4f2a5e6714a2d864b2d526e440ed81b1036612dcbb095e52c1662fca1690090666595c02793492e3e3fcc8948fe6b25327b4c9489e913e61afcbaf89fb09ae4c244fa91452d26516cdf4592993f26cdc4fb5b4193d6021408f9270b7bb0d24b165741a996107ccd25bc3882a2482bbcda332ef26f0a9fad6d92d6e41149fa59af9a1e27d46929251335d545625c89faa72f3fa41319396a8d727d44579a50b71b64c4688951ea1d7053c74981c52cb653f2753cea721d666eaa14cd1933416c1e4609702a1834d74860516993f60b7c8b45bfd988a6452e00cc4533e55426a84937b38026ff28a2c9e90e3222cc2b79145253e405cd834ea39d3a5fe4c448ea32ac6516cd8950ff93d216cc4fa90ff117250a42b09b8d28d53e9e82689eaaebf5d7c4fd8fa72a2a701c25c826b08d65d044f6867f348a27acdee805507361ecc08a905b13f2261485799393682509447f89010296491cb21991305da1fd4b58575f93f63e9ca8a9c0713d216cc4f68fa72a2a5d7c4fc898513f612e4135846b2c4e5d0433f8717348a27acdee805507361eccc94975936820d040a598c51dbe439c1635c07ac4e27cc940821d03520f0caad9a3d1fc95d7e4fd84b9375a5d7cdf09b3713e6052c4fb89e92e821c5c2d99a45218a6f74e0396d4aa2b) (ReplayFast.packedGroup 6 0x195cd5b92451d726beabc6c9fb2f1a453c83795bb21495e36bc69b4713da261432b8717137223e433f9a12b68f41bc8a79b472b764292da3d78d137227b432b906f13ea0a344c2914f08c249141b787170cfe3ed4da3944d24f96d1e4fa844907b64b6aa26c76312ae4a72bc6c9fb2f1a41bc4fb82e5289a27dc83789f5229e6adc4f69b470cae43fc4fb82e506de50aca59931eb68f41bc8a789f7356e0b944f686570e2e27d41b791fb13d65d7c23084bb1e5e19fcbb69245130a52cc8f594a3345e5154136931f2b4a3e94dfc929d1fd63f044b59b472aae4fcc9f49268b68f239c400578daf1a3b328fdc9fb13da47ec4c89b470eca195c4dc9a21284a0ecc8d45a21a3f66d1cbaf9a21315a5de2d10da2113da195c38b91fb13226d1c3b289b9229e41bcbaf8461223e50fc33f94a3255249ac98b82e5105a0be417b97fd31a23c64ab395a51d260f4c98c577993da195c38b92e730162644bbc531793da264438b865729461184bb6826d1372447c3b2975f1e5e5154d13907f24fa569498b543f8cae26e4230911f0976054c4c887650f7a50fc14f829d219248d486182e52176634474995a52a4e4d8ad10d1fb368e27b4b73865713725d7c46c9a212ebe6ffc3c189a12201688697c975f368e27b4b7388d923f6264432b8717229e6884230867f23ae5db49548ecd04da1f143df8800a3f747ec4fd527da9465154d138feaa3f727d4cf1906eb68f453c8379b4713ed68868379b47229f41bc8a784d513f5453e4fd914f344247ec93e96ab13da26444dc975f104e5164ca5946aad57678c837527da0de678c4fa51fba0de47ec3cf927ca3f768844f989ed0e2e41bc93e89910eca26e435f99e3219247ea93ed9e313e968864f9906f13ee688493e89eb2d5627b293ec29724fa27ead10da21229f27ac4f989ed2d571c5c33f96aab44368844fd906f13ee0b941b6942cb44341bc14e829f344227d44fb89f32ebe27ec17288d913da1c5c4c886570cfe528c35f9225229e6f1c86f94552ac62594db15a21a0de678c4fd54758caa51d494e594b93da26e44f987170d7e558adffdbff3295702e46c877d10095d06ba0841929954a2e25a822f251558e6b6c96b72c72598a837c9ed0e2e195c837867f2f52580cbaf89fb0f524b9c4c89c0b34426b84cee9bf730d23f54a7d941d284a12ec0d4985d20a968868379c0b2ebe27ecd1089f7077a66fae05c9ed0e2e195c837867f2f52580c973975f13e63f54e05846b13da27ccd2289eb00aa5d7c38b867f0d7e55b432b906f2f521ea497389912c96481ce05846b13da27ccd2289eb00aa5d7c38b867f0d7e55b483789910cae528cbd487a925ce592c91387310e72444c0b7912d2a1e686c35c91912f7e5e1cb3a9800a40f05bc9038223335663b480a88d111565efcb3a88a49fab1c5c33f86bf2ada1ea44c8964b33ba6fdc7ea88370b865074b39927b0e2258dc83590e311a242fca919b45135e5342c00ca07217e22ac4525c0b93da27ccd2289eb2ebe1c5c33f86bf20de264432b94a313f61ea49739c0b11b26884c0089f7204e11841de96cd1fe25ffcbdf901528f627b433f89f30d7e5d7c83787170cae4b9c3d498012d9a5efc80a97ff1fe227ece059a07077a11848139a2113ee2364d2289eb1322528cbd49227377e27cc4f686bf2ebe41bc38b865725ce1ea4c009a2113f6702c1de91c513ee10f4d8c5bbfa07248ec75e9b1f009e068c0ce90e5212a3fdcddf967b096a12b4acf8f0f21c657b2a3dc16f09ae088c81c9b1f009e439484a947b23f25152b66d67529223f9ac76c9f313da44b481c95f50d721abc80a9191339649344e294baaf0f27cc4e09786a57f12e4dae961ab49301540b9829b349157d64f6851d290d51064f6851d28815fde4f981532fed41be83786852ebe1a0cb3a88d90f661c3c44d506f8f6641baca9d3e52f1e3f92837d06f32a65d7cafa995320de4afaafac9eb11ba16f481489ed13f627cc4c29a5330d212ec4fb81a924d227cc25d815303f60874afa585d93e608740fd8f10a57f27cc11689fb0976054cc9c94fb13da2614c349a2f34a65094a7292452cf606a495f999330b9654e83789ed348a27ac35f87172ebe19fcab689850cae528cd1789f51f6a27ec46c87b332a647bcbde980129f6471447f98ed0b8a63fcb6696b113ee4f3cbed915f2c7a079496f90971ea642aab1ec6bf284a12e4b1e4f53a4b63d4ab1ed0552c7a076c84b515f82960664b1057db8cae077c0fd81f124926f1ca59506f93f641bcbed915f13e627b4baf9a452ada6bfc0a8822336f96bfe4fa9aff13da2614b7389f72ce263ec7f2822335e1457e26b915eb7b334946889bd913e9457ebaf88d902de5f6c4f986bf13da195c38b83bd13ea41bc230867f2ee226143d9926b345e528c8af87b330021afc32b8717104e5e44b6195cb0b8a409cd61933ca2bf27dc8af837d048a0b9c7f9828b2ede4b6c95b9b4904da3b1cbaf87b313da19fcbb888d90d7e1c5c39887390e1661942ec8ecd10023f4c40c948528b93b1e76392550b8a590c76690572f7e5ffc4008fd30a52405490191cd23866fea8afc9f5077a41bcc7d89f7244a5d9ad78c9f513da5b9c4fb837d00aa0a1432b87171f6a68bcd78911322be42ac165987eb20f488c80c5619b05a6e4cc9057db93da5f6c1de906f2c32))) (q (ReplayFast.packedGroup 6 0x4024a5e5ae193da416cd549ae131e227d282ddaa908d65e344fc89eb00aa416ad54c9ed0cfe5d7c9a588d90f665c94d549595289e1e0c4d09a87236e428c8259757253627cad54c9eb2ebe4d2c3d9882711b26bb4bc689f932ee6aa49a5975f336a209cc7588b12f221eccae5978d13f265dc4f588d935da27b433f972513e61afcdb895150e16088cce59ac1202a3f6c87d919529f609b419a832d0ff246dca5e5757a6965d7c41388d90f66229c454867f13d6088c4d09aed138e6dc4bab906b203242f4c7292370236400cd12918533716aa64f5822d35526b047f491c92a6a09b419694fb34b26562cdad9b51d4227d44f584d929e566d6bc689f913d666d44fa9bb9b7726fbacdad9b52ebe4d2c4f996f5104e23644f6867f0e2e2624d8398e721f217144d1913130121d743ab91832af6192cce259b5af1a6cdc4fc4ea18976054cbc689f932ee1ecc4f6867f13d62624ad184071fb6023c7505a2f88d627acce4839b31fa3f6a93fc9eb2da65ad419491972a6a49fa9d6cdf127424d949d29a632cb13cb6796953d26fe49b49d69124b46b27ac1cd8337280d60eec1d926c9e0349b489252e79ad26442ba8d3812ea15806936901e9d97316c63289f324ba27acac98b91211a3114b455911a74235f49d29a7932214b5602082cb25a95dc66009074aed34e94c88593ba73a66b49d294b932234eacb8c9910a0b712e482d534baf1a27e4d9b89f6acb337e4b2c52fda73a52e49d292fc9e674e0486dce1b2ea35d4480f513193da44c432890db2f515a169c097192d0a407ab41d68324d960deb289910aea34dfc9365685ad0a49b2aded01f302352e4c08926ca9ab5edca6a8961214559666f889f91e5a54f49bf926d203e4eb68b8912b2ca167be692939933de57fabc1cfb7253d689e4f69a2714ee5e0a883cd93220d5376a6e8e0caca359449d64f2daca23832d3ccd831b314e866c093a0a71736046cc55afab5e4e2a83bd07727154e36ad7938ca70339149c053839c8a4e0a936ce4524d94a4e8719292b7376e6c4f759f9894667e2a4cd49913f151d6a3a89f8a7df439c9f75477a8ee27d27f0cfe134f16fe68ec9bf8b03b60747f34f299e523cb2774cee913f53a4674896589e873d0cade4e9b9d365d428afd15f13dd702e3d79c0aa89b51344fc5c07b80e27badfddbfb13dd6d66dac89fab37b1c5ccde55e9abd227dababc7392ead424684889f2a91352244f85bdf85be6f7aaf3d5e713f56f2ede589ee9e7b3cf4c1b5b699e866da2ad5c3a92b553cd679a8f32b44b68944f85813b02627ea965d2cb13f1611e9bc9846b49f3a44d2755c5ab8a3d729bcd08126f15ace6b496b330864d2a9f3c3a9235711848d557fd934256d2a3bc98928ed6c1e4c48717360d5f0e17c84bb07565f0cbfe83cf27cd6c4635f9b10b1af2684bb198d70ff16c46d88856d31116c464fc971b1d3e578cce28fa108266c429f3c3d72ace4f9c9ea562b88d658aaa1dc9f3138e50eaa75c8af29d6579a808d01132755446b7a9726b447488c2359a2302965442837d11d273d5e3e1e1978eaf1b5e344fd906f13da19fcbb497711d9663c44fa577193f641bc26c976913f65dc40a9974b2f1a27b433f87b3215d5dc6bb8976908d65e344f686570e2e5d7c4fd906f13e602fcd2296f513d658041ca805522ba52f407b92e713ea3c04d1a82f905ee57dc82052e793da19fc97387a937ed5dc64fd906f13ee1364bb8560193da0a0cb0089f525ce4712bb8d78d13f627b433f977113e612ec0d492690f6642babb8d06f2f1a27ec172836d2ed211ac4f6867f2ee249ac4c29a2f0d7e02fcd2289eb072a0154cda98ef346e4574a5e89f505260a6408c80f721d26774d5e97db093a1284b785769af1a27b4bb4942524815da64f6978d130a19fccae89fb20de5da476690891d9a5da44f6978d130a19fcbaf99b32f7a1afc4dc89ed0cae1c5c7b6933d31b21b8ca245089a1121364add90a4a11327b4bc697bd248226e433f977124d6261432b871713f641bc7b69089237256ccad1821d035251940ef8f10a8cb5d7cab694cf0dad56cead9836f28cd3b364fd976920de27dc26c81a936495da64f687172f1a19fc4f997bd248223fcbb48ecd13da51948375769aed26652766d06f13f61364baf978d13e62364766969937e13b364f9975f2f1a27ec76689ed0e2e41bc05f89f70f660b9492088ff2f7a19fcbb8926b130a195ca518f3913e627ec4f589ed0e2e41bc35f80bf13ee1ecc33f89852b460b941b6977124d668bc32b94a337725f6c8af94b306da516cde39abd03b60a24d33934725bd52cea5991eb25ba463ca474f3993ea4b9c8e296432cea5f7479c95cd21ca6f1cc2287c734054d1e9a39588a85327d46879428af1b41bcbc684d513f55e36bc683bd13f55e36bc691fb13d6453cbaf89ed0e2e195c973986d13724f64b7388e7223e5034c56878329b6690cd8797311d9a24ac880511f93f61184baf93d9137227b438b865725ce447cbb98415238a536abb9d75f13da1d949ec89b90e2e195c9738991238a46a2c36c9f720de453cc3689fb2ee641bc4fb978d13da1c5c32b92e71322453cd5b977b0eb2602c87f59cdaf52528cce65773a0de453cbb9986d13ed5dce4fb906f2f1a453c4fd977313da264432b8717356e47aca2a867f2f52528c7d29b2308c2) (q (ReplayFast.packedGroup 6 0x5b746cf836d07264f541b35621b1f65ce49125aedae86539ca2a94a8a4eb63ec93a534ba69627e44f69aed0f666a3a9abd7272941498e4c287b324c56bb64f589f735da4d5cbc681a913da4d2c4fc8985044602c425d8e99011e1ecc86b916b34ba69a4268962108b6565c7959425358d58860d484bb011e69740a990372c42013cce393e51e563c9c9225aeda69627e4d7689ed0f666a3adcdc2df13da261411184b93736513c8db90c7355a67e4d635b9ba9826e6c22d83fb07ee6d92d76c9f72f1a27ac11180b135da01542359bb309a2133c16f84b91d320e6cb0d9a2321ae036406e847f25ea4bc47899040b7676bb423589f72f1a27ac11180b125166b0416f84b904d63a64b0d90d72cd6036406e820f2446688c200848302966ecad76ce032f1a321c5c89bb513d6300483a93772cba64f4ddd8c5b269637bc7118d6113ee27b411180b12b263494cf7911d35da518486b820f188a313ccdd95c522ca6b049cf942d09b213446cf96a718264e94cd893ab27024494936937f1c3660e4b8c94b9333a35d46b49bf511b230043d98d2530522dec82c542d9ac25e346438b91376a27ac600907526ee5974c9e8d25044602c4d7690d7188a313ccdd95c5377667bc88e89f722ca4e7c25c82df3582083ca308e0313e6497462d934b1bde27e471195932cd63ba4a6095bb03665a9ca16937116f6037cb2b83c304d2531cb47934336ca106486a5bf59a226fd2b47cff301c25d0c4f689850cae27dcb4c968f13ea5f64914909d0baa5ceaa16c9f722ca3584c168d1b373e35a4cce93a727564e0480f926d26fe386cc1c971920c6367c9de836d285a5784ccf56a793d6598cb53968cad1f27b44c28657352e5a64b4786812d9960a626c9a972e0260a4b3a5aed93ee3a660b6816913d6088c05884b935023a641e18269338e531c25099052032488c1ce84d1298564160be818107fd53061ce94c0a93b4e9c831949ca3cf479cc8296a7871663f28b6c9f713d6088c058901922da013c9d457919be26442cccd91b1e596c06a639656a4c7565c7885059a0ea313c4f98c5b337649749b89058b537038c0709a9b240958164fa960524c643329a5c3ab13ee128cd6356e792026362d54d3ab1e6559666f89658af1b27ecbc689f935525b9c9a585bd36020eccccc975e9e5b37c479689f8b2ef2dec4f59593172235ac6229bd8adcf27b4d5489eb26965b9cbaf9acb13ea63ec41399772f225a9c46c87b335da637c116978d13f227ec1d987172dea63fc363864b30365cc2c7fd75f13d608b44fd98ff1fe64fa40479532adcf6aa4c6f975f269665dc4f696e7289e46dc94d58dfb1be4d2cd54997713e627b4b7ad75f138e209cb7396f52afe526ca2798ff11b21e0cc758f632c462414a9d9415109a213ccde8feab1bf27b44f599772ebe27ccd5489fb269655fcc6f99e313e965de4f69aa908c24d2cbc689f92ebe209ccbb89eb11b21eccd7689fb1e5e054c92284bb2eda59ec20990ab27353cbed54934b2dce5d7c7978fcf1a4a2364bc689f9104e65dcbd58d1130d62dec3d989fb13d6564c5c88c0126f23b2c68c8d2d13ea6ea4dda977126ee5974b4499ef33a261ec4f98d9f35da1c5c230912b1c0649646f89a25362264c4c27939f274a4eac25c9b0724fe52e4b8c98391c364e0c892926d20c254e46fc96dd1afa35a416f8d5ea7370cb49cd5b0789ae60327e7daa926965d7c46c978d13f2209c79797ab13ea27ec4f986bf1f9e63ac45888b52b9619fc38b9b071fe60a2cbb798ff24d6192c9908fb51fae52ec99e5b07b55227ac4fa98fb24493cbebc689f932ee6aa479789eb2ebe6aa49a588d9104e1eccd76986b0cfe1c5c230978d13f265dc1119b0713e627ec0a984bb248a6664b3d889528ee5e344fc841321565fdcd5484d513e612ec0a9871726966e2cc7d926106de6804cfe8ff32c86192cb8e933d21c64b740208fdb31563b52a3bc9f528ee5ea433f87170eae604cd1390fcaf53590c32597a929ca3f6c7fb9a2737213cbeadd86bf13f627cc26a84bb1e5e5f0c99b5b07a6961ecc33f8717360e6aa4cf189fab60f27d4a3b975f26966c1c4c4867f0e2e6aa446c8fcf226227ec26a88272f1a27e425c9b5930121d743ab91830c9667127e7c7391f9d66660b79999371627d2d54d34b35526dc4d80573fa2666072db8c9ed36e25e344fc9aa932ee16f44fd973f09b24292db8daa913e669144f656c1ad8260dadc0d3a52e3260de6f889f91c0644acc1b5aa993da19fc3d997250e2e27acbaf934b104e2364d769aa902265e344fc89fb37026dc4041822d02a612ec8b0804f246254cc95d91412b7607447f9933d0c9663fadb8d34b2ebe27acd5481130f66209c46c89ed13f66e04c7588b12b9619fcb92871713e61afcdb88223267a596c325980331fe3fccaa79656a46327ec25d8153045a020cbaf882731d622c4d6589f52b9665dc38b986b11b21afcdb881a9038a4cf476c965b2462600c0f290a0b7036e04d54daa913f5637ec6f9182b5536aa4d07905aadeb1eec3dc96f52dfd416e82d89eb355201544f6934b2ebe27cc35f96f5138e55fcab695112b2a6b7c4bf9ae1350e4d7446888db297a52ec8049a0b264e3f84df290bf246e400c49589252ec56a1eab689c713d601544139029114a1714b539643303a1e04423886d0736) (ReplayFast.packedGroup 6 0x3ed49128ff313f2091cb9b8d7513e64974b7d8c5b1be2564ccbb872516f641649b89393305a4e8468d93a5279a5c64b2c8ee726e605bc8b889ed02e2268487c53739a22629c6be8d6b26e663841518d38b3eb35f46b49b371abd629eb6e9a6322ca629ccfa537393f234949b94ee793f206ccb7d9225048e3b9a9b9cd691ad6357cc7084a31dee578acbbd17102de27b40b889a121f25e344f581690366636c6cf8c87044627b4600934b016231148b8816d02de388c0b889a1213e1ecc8f195bb172241d4d6a81a9207e6ed49bb9a4d327a67bc69299d11f6a48947f989f9048e5cdc6ba8c5b13e637c4d608d111a323b6c69693a5243a499ca1d521d9a4a34b46ba8c0113da36246c5951322ca538c44797a11abe5c6ccd69931279a35a4b8c8d7d275a629cc908c133361499e4fc945b0946499c6af9889335a64c4a5c92d39ad25886b8c8d7d2c4150eeaf389f8b1b75784c6d573793d6316c4f989f901621ecc3c189c7104e2364a27949b282a46dc80c81132e6e4ea47fc943b21560cb418a841125a54ea63c189eb11b2271c41394150162513c8db901902265e84bfc89a1213e1ecc851925913f249745c89075376a4ddcd26993d1a4a67446f89593297e52a480485891a22501cb7f8d1907260cc47ab8d2d1b3e4ea46099887326248746af8b7b32ee4e7c9b9999d26de4e94ce791072cb163ce37b98f2a62b6b044f59b5d1fd2595cc7e9315298d45c6bc689eb044602c48b890cb02de52c41de90d70366083c96c848729820bc4d539656a5b35e344f58223016245c40b7911513e6435cba194b1036656ec23090cb269627b4df4945b24ce539c96c89f90cae02c4111816f222a27cc4f690d72e86432c23083bd296206ccadd926729ce4b644fc8f0d09722614dc898fb34fe3fcca63944d2c294b6693a9b90ac2b27b4914898524f945c6bc689eb044602c48b889f9075612e4a60961505e20bccafb90d72cd6083c0d892d9244958565c8978d13d6300483a903f190e6ed49bb80b104463114d26993d33de45c44fc95a71abe447425c94c122560eac6f88e231c06313c692934b13da564cb0a95e7301a3ba44f98c5b3376516c24f95bb03664974ce88f5d2a5e6414a3090d729ce641c4f5822301626b042b780df01c240b4b2b86fd298e3f6cc659494b20f2dec9b8982d1a366e7c6b4990713f2569c6af8f5d223a44ac6f88e0324b24e7ccce9b91274e4eac9c0901f24da4dfc70d98392e326ee46cf59079aea4f349d08d7d274e4eac9c0901f24da4dfc70d983920c658a4ca3845b2a6964164f58223016257dc13494c7320a641a9c9d3932dd2613a7dad9f730f65ba692896e8a2e35e344f580b1044645c486b966b041e06c40d984b929823ed4178909f09164b627dacb912f1a27ac60080b104463114ac99171222a316c9a5966b2b7627b486b9743226a2dec9b88c8720ea313ccdd89f324ba60b468d9b9f317a3c344dc94d10dfa6ed49bb9a4d327a195c69299d1207e67bcdca94e7311267dc7da84b913d6088c0589ac113da26149a589b90cae0b7cd9b885726724a74b7b97b5284a4714a638f229f6b357c6b4820f28c26b0425c94c12d4e613c4c28e230f663ed44dc94d113da5d0c78689850cae66cc914973b24fa41fc3b18779230e22a44589ac312ee666c8e24fb59aea4f349d08d7d37223ed4340867b2452402c8e2875b2d7a46a4136957c9f6b380ca518fb52342418c80993ab2702407c936937f1c3660e4ca88def2dba367cbe89beea5b3595c0279223232a0c9418f94bcaafb0eacb02d33b07b24652791cfed316545c6bc689eb269602c4111816922e206ccbfb82052f16438c7485171af1a05b40b489eb13da26149a589b90cae388c7018b91180241d481f8c87376a4ddc0588223188a6934c9e99ef1a4a564cafb93e5213e6cbc81d84b91d3209a4a6396152b766b546af990507b227cc62d952f223a3d7480c8def24ba502c0898b7b321e58b49b8929d305a511c3b28d1b373e27d46888d69208e5fe46cf98e1277a69e4b8c98391c364dfc936901f22e24ebc9d3939f24b23b6a939c46324e54d2e9a5978d13d602c44fb82232196135ca5881b302de435c7919604a2db27ac058838d02324572791d28313d60154232820f09ae05bc11180b12c3668141cd80db349259948d9826508826f7c1638f23317d5816bc6934b13d602c426b94b10366088c0b790d7219627dcb0289f909460b7c8b680d901b655f412492d8ac435b74b2c5605a6965e344f580b113ee135ca5896052c4227d2b4ecf692d3958164fb978d13d64d2c05884d7296205bc4f68223222a581486b95bb219606cc32b89f328c2083cba184d702de6e6a96cc9f705be27ac05884d7296206cc111816f21ae432cd3f9657009e4b6406e843925e25ebc9995605a696135c4fb960526960ef4230978d13d6088c058816f21ae083c26b98c725165f3c95f5605ab4e27e2c63d78d13d627b44c2934b077a11847018d611722300483a9bb526ee05bc26b98c7016252c4da7903f35aa5d2488e8223222a27cc92e89f7219606cc62d95bb21ae083cba19461188a564c6438f5d0f664594d6082df366e12e49399b5f273e37bcb5394e72c4227d468796051a322deccd093711ad260b4cce99e5274e4ef49d590633072386c9c1912524da418470b8e071bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a426784d1148a02c4d479939215e3a644d19ac3284a240425c98d9320a1c847488a07246e438c4e0938912164c1ab9bc9f92e6e26843c1944f31ae55fccbb99fb21e23d5c2b286c32936516cb3b573782d205b484f89eb044602c4d6084cf09a2291425c83ab320a6f84a5b808b1fd23f6ca9a919503020cb4a035bd1b7a26442c6cc9ed0cae26e44c299b331b145c67ae94b8a07f34949a58b91376a5e344f58c0120ea4ddc4f682230162564c643903f188a6934627993d33de45c4d60973728c2435c88a966b2e86083c4f98c5b337656ec0d881b324ba67447da98f3346627d46879429345622bc68c97b70f5251c46f894d51aea3b6c9e693a72c82298417682f105be49cc6cf96571abe479cb8c80df1ad259445bd8d7d26e260b4ccf936534c637e4dc894dd2a7a3d1c9c194e3224a4efc9e0926ca9ab1e0c4e3882711b25054a6a547193ea6e544c894712a855906bc689eb13da4d2cd1989f52f6e088cb9b966b0162445445790d72e8627ccadd98f313125902bdbd78d190e2e444f58c0120ea02c41118c45189e5cdc88a99bb376a4ddcd26993d1a4a6744d19942927264d2c4fa88af13da45c486b974313e659acadd98f3207e67bc7da81b13582388cabf87a913125edc7a39b9529c637c49cf98fb05da0b7c84f8d9f1abe3fb49d28d69293666746ba9620b1f727d4d1589f3115e1ea44c497b72a5e516caf35a33af1a27ac4f6934b0162088cb9b90d72e8644544f9966b2b7663cc5c88c0120ea40fc6439bb526ee3114d26993d33de349462799bb33a23ed492e81b30362316cd6091712b26636c6cf9a3323360bc416f909f0916595c6af8fed31f6013c01f80df1eba388c9b9966516f655fc6f8905926e2526c6b4982d1aea346c9d08d7d279a4e94b8c96592dba629cc5482a505563bdad19da3327525e344f582232e6e59ac0d998fb236645c40d890b3134269fc05890d7041e4d2c4f69a2b24ea091c22b84632e3e61ccc5f960b29b209b48db838b34d20de4dc4831734e968ce9d489eb2f1a088cb9b966b036263ecd3f8ff3036645c44d095bb016244544f990d7041e5d0ca30934b13da1eccd1989eb31f646cc859844924ea091cc39845708c65c7c7719abb317e09b416a97e4b46727e44dc88f9372a68ccd665a1393da195c4dc88f9130a684ad3ac80f25d94ea6bc689eb04465cdcb3581b10366636c6cf89ed269602c486b9743222a27ccadd98f31722300483a903f190e6ed49bb8c45349a64f4cf78d25189e66ecce88fb524ba316c8b895931c4655fc9b989f91be24ea4340900b2936304c6ba9a751d2a013c01f96572cca037c5bd905926e24e4cc1693a11a364e949e697192cb26f6445798f7054a0aacb7f856507565e9ad3acb912f1a27ac60089ed2752304ccd8934b22e2088c0589737222a27cc86b97432cd656ecc79957f0d02526c6ba900b26e637c43d98e23036206ccc6d8d9f20ea40fc6439bb526ee3114d26993d33de349462799bb33a23ed492e8c5b2b2648947f996ff34ea5e344f582232e6e59ac0d881b331b6367c9a59171016244544f989ed21ae5d0cadd98f32afe4ea4340949b190e564c6008d25188a1ecc8058b91182666c49128ff32dfe22bcda09075376a4ddcd26993d189e66ecce8925d18b657c45bd9371305a346c9e697190aca4dcc4fc82472df6388c81f99ef1f6a3b9c15597a6b4eb344468c8edb34ea4e949e697192cb26f645bd88b301be16b4bbf88a320125b3adecd37137b26234c5355f18a3e16b4bbf88a3315e40249ae95f0af4f5e9c83a9bb526ee3114d26993d1a4a67449c98d7513f263cc92e95932876516c2518d5f1f1635a4bd88d7d24324eb2da0c9f324ba2e4483a8c4f3376316c82c903116f660b428f85ad3242228cb9a98af26ba6d04bd053a9af1a27ac4f6934b0162088c8b8973721ae5d0cb3595bb26e637c44fc911513e655fc71181b10366636c6cf98f31722300483a903f190e6ed49bb8c45349a64f4cf78d25189e66ecce88fb524ba316cac993a91fda3a54b2b80df16f641649b8982d1a3667d44f689a121f167d6688949b1aea4f3476d93a72e325964cfa98a6a7535e344f589ed269602c411191712e6e435cba1966b2b764dcc6f889f91c4606c40d998db1b3e44544f998f31722300483a903f190e6ed49bb8c45349a64f4cf78d25189e66ecce88fb518b66b049128ff3275235d490e9171134243e44f6521d9a22346476d8d2d274a487493395e6a937402c3d989a10f06271c46c949b282a428ca5f8feb0b123f04b9f53738f6626848f19a3327e248a2b9bd73713da45c40b78171134205a40b6909f0f66478c4fc84b930195a16ce88d191db634b49d2993127564f34b4251e7a3ce27aacbbd44f066e0cc48db9406ae6f45c40b789ed02e22684b9b90f913e950563c188d928295cdebc6816d244a3fcc0d489f3172227ac6009075207e321cdda93770162088c6229a4d327a67bc6929ad533a23ed40d995bb22e205bc4f68171134205a43d991e31be227e47119ac12696564c12397371aea636c6cf99771e9263cca718725273a2dec9d29059272652e4b8c965933ea5b72cbbd78d13d605a40d998db1b3e321c11189ed18024d2c622917102da05bc71181711342427c3d991e32b762e4483a9ad5035240fcdda9377349a64f4cf78d2533a2) (ReplayFast.packedGroup 6 0x1b0cc79949ab36766cc4fc83ab09725e344f5822301625cdc86b8c452e86518492e903f09b2367c26b8e23099e1344522934b180227b4ac98b91190e6cdc6af9051104e20bc41888331aea48a4cf896a728b62dec2b780df2d2a406432594e9236e3f9c2d89afca0a35e34cd989f9366e357c1d584b913d6088c058973721ae3114a30925d358240fc26b84d90f66367c71184cf09a229149a58c012b262e44643905117226ed483a937736e66934c9e99ef223a27e41d58df10972367c69289eb2b264964d6596bf367a34445bd99f1308e126cbfd96e51eba34649cf8d2d274a64c4a5a9836a0a335d4b538b7b1166037c8a39051233263f4ded8fdb36015a9edda907526ee6dccd26993d33de44744fc912b1be2380c69298472ff63d749d09911274a35a4c1b90592e32054ca5c947d328d66cebc689eb044602c4b9b90d7188a5d0c92e903f09ae13643d9934b180227b4ac98b91190e195c4dc940b2df26e547868b7b308e5feccd98f791aea2e44dda978d13d6300483a9377190e088c05890d7188a6dccd26993d33de3494ce88fb513da40fc26b84d918261344267946135825a9c70197430f66367c711934b2b264e4cbc689eb13da40fc26b84d91826438c05884d1099e51841119ac12d4e12e47018c450f66388c522934b1802564c64383ab366e357c8be82f3367a45c49ae98fd37b63f6ca5b9824a2e335d45c89075376a4ddcd26993d1eba6dcccf78d2533a23ed43d98d9f3302229468888491a32362c696939f22e25c6480993ab27024494936937f1c366544b6e96b31af945f625c9be1075627ac11180b122fa43c4b0283e304da600cb5e931524526de4a9a53939bde46a49ae98fd2f4267cc68d903127264f349d097689ef3261425c89eb044602c4d608aaf105e20cc91494a12e7a5cecdbc94251ef2457cd3698fd272d46a64f689851372195c81488a5109e46a4b4b890111fe3dc2cd9c9ed1e1a26143d9904b336648a4b7394a0a96f0c948ca5b3d86560c9c1919b3d23295cdebc6817124ba27ac11180b1358240fc26b84d90f66367c71184cf09a22914692934b17226ed4600907526ee27b4ac98c87188a69346279b73327a67bcb9b8d751d3227e46f894b7134255fcd2990f933f63444c0a997b0e4a1a6c34b8b7b303e3094dfe8fb51db634649d291712e323cb46fc8fc71062402cb4d889735fa46dca858c1318b64164dec4fc7a07e13646cf8c012696291462297371d3227e44f684d709a2133c3d994b702e22684cfd90f91a2265ec3928b7b02d205b484f9a5315161c844c3972524ba388c7e388df23a265f27e3c7b320522684bb19b3733e224cca2d88032146635c2b286c326563f1ca47590582da133c26884b927ca6412cbdc9eb1802311481f84d702e227b452284d1099e13643d98e99296e268487c8d1133f655fcb9b816902da427c92e822301626b046cf8e23269665ec418900b2d36225ca4b94e3315e2deccbe597b9a4a5e346438b9113d6300483a9bb526ee3114d26993d207e135c0b889ed148a134426784d90f663a64a5b89a121f23444c0a9763120a694c4c399fb32f637c44fc97371aea6dcccf7816902da427cb92925d044602c4d608d9f1c464d2cac9996b2b9e2decc2397fb1f6a3b6c68c93a51a5a68548b897191e5a37e4d45935d11be2244c7e94bb09726cdc96696311abe634c6b494971afa4db2d45c7b31f4240a2d0ad03f09ae05c44f68a4509a2133c26c87b31d3252dc4d0934b2ec62414ae78b7b32d6694c4c3972520a2229446f94bb2f1a27ac058935d31fa40fc26c88df1a4a135c0b889ed148a134426787b31d3252dc4d090f91a2249746438b912b26300462298472ff634646968df11b3e5cdc83a9bb526ee6934c9e9b7333de60547da8edb274a5d8c4829a53130e65ec4fc8d7502d205b484f972504466b04711934b09726cdc4998fdb1abe4b34c698f57371258c46b493cd1afa5c647968df92dba62a4a718ffd103a116cd0a597d89726662c57c9eb0a266bf4c5791b732f966666f88d7517226ed483a93772f1a321cdb99a4d327a67bc4fc9b371abe44749ce93a51a4a60544f5822301626b04ac998472ff6346469691712c625c64ccc569b8f662684bb190291266635a8b8cd251a5a35d483a9bb526ee6934c9e93cd20b264c4c1a971b1abe538c8b84fa193425d8cd9b99f11266516c40190a331ae15943618fc71f4158c69ae978d13d602c4ac98b91190e4164c98808f34ba58c4b4d91dd35154b3699e965b13f205a40b6909f33e23f6ca2d92cd265a091c8718e912bed573ec9595cf2dfd52de4fc816902da427c0b889eb044602c4d6084b907566414df094b701163fa47ed9535232a116c0c095a3317e501caaf849b061e3bd49644e99ae6e35d45c89bb52f1a27ac600907526ee321c6229b73349a64f4cf7816902da427c4f6903f09ae13643d981712e4a497411180b13582367c71184cf09a22914692934b2b266a3ca059939215e380c5bd94fb1346509425c98471d326414bfd8d5f296e3a44ce88fb51eba5a3487193a1317a1c8439391d129725c6480993ab27024494936937f1c3660e46f7953533a95cde0b4816d213e05c481f84d709b21ecc522934b13d627b411188d920965cdc9a5903f09b2135c3d9882711b22294458996b209627ac4f681712e4a)) (q (ReplayFast.packedGroup 6 0x101a81fd5e106cd5f5623090b32fa94d2e4f6867b2cea5244bf75593af1a321c4f58b912b2602c41119bb513da300483a9377269640fc02a9aa13582683cb0d8fa713e6316cb2e9bbb24ba55fcc9e977b13ea343c4c488af0f5268acaff916d09ae13645229a531c46367c340900d2016435ccc0974301be31145bd8c4f26e266ecc168d1920f6657cc3d95011be23b6c3d4898934a61a04d1589f32afe6624d1a942513425d8a76dcd751db64f349d297191e5a37e4d9b9bcb1abe645a8b6d78d13d627b4d50934b2ef627d4d15903f0162088c7d3808b2c36045c8b69a05345e5ff486b80db2f12119494183b308826924aa0909f30e55e26bc689eb13da4d2cd50903f341e27ccbbd80b113ea22bc3d482232ffa435cba1966b2b7663ccbc489f51312195c4dc88f928e66e54c6757899a1e321c5c88c0120ea311462799bb1a32497462d95932c36037c5bd9371305a41ecdda93772cba64f4caf97891b3e6eecaff987b36b66b04d15811b1c4641b4dcb9b90a0db35d476d93cd2e32404cb2c846b07563f6c13584b9366e102c6af814b322d54064fa88f928e66e54a8059179ad262a4c8b57fdaf1a27ac81f9a0f2ef602c41119a2f13da6a849a589f534561ea47d3808b201205bc0b8816d2df627b44fa89892ffa427c4fa9a2b13e624c485095bb20da53aabbdc9eb207e5e3405882231f4e022cd0789f335424d2c4f69a4f2ef6135c8ff90d72e863c344f5903f044602c44f69aa11f4e022cd27977b09ae47fc02a9b2d35d13c364fc86571372261447c9b951e1a6cecd665a35b46a0cac43393552676516caf451ff82d26ba44fc89a111f26182bbdd78d207e693c4f580b104463e9c0459a0f13e66a849a589ed345e6ba4ba689f91fe6195c4dc898511f22684bbd944723fe61844bb90d72e5e5d0cd095a2f82d206c4b35570391621c9cb815a1393da3c349149a129f4727b43928fa3294647b2d50daa113ea40fc235934b13d627b411180b113126b04dad9a2f13f2195c4dc876525f24a74bda9246a1776384ae05789836227ac02a822301620e54bc490bb2532457406e96f2b54340fcd27846b13d6088c058839b36b63e9c13596270116427cba693e521ce6a849f0503fa6962e44dda978d13d6300483a9377271a27b411180b12b26321c692903f09ae13645228e231b3e1eccb9b89f51a1e49448029acb1312421c60993991aea6b04c7e89a1351e694cd6e9adb1be2403441885653256435ccb5998132922decba188df32163d6c9bc8c452b8663cc9299a6533e66e44c9e99d11f6a346476d9429333e3d1c9d293cd1ad6538cc8c58fdaf1a40fc9a5973713ea22bc26b87b317226ed4600907526ee27b46438c45349a64f4c7e882f106248a4a3384d709b21ecc4f589ed13ea262441788312452568cadc942524a22e44dda8c0120ea4ddc9c68c871a1e421c6929399302a67dcd6584b9044602c4d608d751b3e388cdf091392a6a357cc548fe9335e4e74aa794b9320a5c6486b90131ef260daa33d46713f163f6b9b89f524a22e44dda978d13d6300483a9377271a321c68790871a4a4e646229a4d327a6054cfb8c4f207e29149a584d709b26b2ca2f925d044602c4d6089ed182666c46ba8d9f1c466604ca4935d31fa6ebc25c8e0313ea22bc1d5913922566f846af95371fd266bccc38ff92ff66e44a14856d1ad251b4bc85bafa6965e34b9b89f513d627b44c488af0f66088c05889f90cae26e4dd78e99222e66448fb90d7120223fc7b894d2b2335c64c8c8f2ca8cf519cdfb5737a07e27ac522973728bd642e4f984bf13d6649c9ae88d93216427cd2b5737af1a27ac11180b1207e135c26c87b3269627b4b9b90d72e8666cc4d0957f2ec62414ae78831201648a4b4d8897315e2decaaf55cf97226ed4bc689eb180241d49bb8c87044602c4b9b90d7188a6dccd26993d33de349492e959313da4d2c81f84d909ae1ecccd989a12ec62414ae78b7b308e5fecce88fb532d65d0c8258d75284a6a3c6f889f928c26b046cf8e23099e1344d9b8d5f1eba4e849d298d726ba237cc7e8fdb2abe1594361927109024b2cb2d9695267a26dc4d894bb1d524004ca394b918265c64cf9991b1e5949c6bc689eb13da4d2c11180b12e6e435cba1903f09b2135c3d999b313425d8c48295cf16f66b0492e8c871722564c6008c45308e5fec83a9bb526ee6934c9e9a8f13f26cdc6af8f5d1be2367c8258d7536e667bc69299d11f6a4e849d298d72abe1b0cc79856511be249ccb58a4533e249c4a2d8d112b1640b4b4a90051312433487b923d2975570e6118c252b861ae4bb2591ba062646aaafc9eb01624d74c7e903f09ae66cc4f687b313425d8c4829425351e27e41119ac12dfe6b747f689892abe34449388481213e5d748705271af1a40fc26b84d90f6627ac4f699b3351e27e411180b135824d74c7e8fdb09724d2cb9b90d72e86412c4d09763284a3114a30925d1b3e388c26784d1148a300493899991b1262a4ca3975d0296116cc1283170815635e26b84d90f666a3c4fc9b371abe2684bb18933209635d4a128df11b3e388c26784d1148a34944f580b1330240a4c6b87f9214634447d086c3236e538c68c848131e64064a5c8d2d24465c649658f2d2cb637e499e96dd0df235f4c44991ca09755fc3d988d920961e0ca2798d71eae) (q (ReplayFast.packedGroup 6 0x56ec83391c50b0a4a4cb9a92aeaa7f6c4cbc680bf2f4651844fb82df148a12e499984a12b4e27e4daf9bdf31e227d44c2865720424ac4a23953f04d2531c982841b06ba530ccb6553f93ee0b7c52284b92666569c4fc865731e227d48109447130a6d7c95892132f4612841b680bf035227ccadd9593244a5a1c33d92292b021614ad692932e6a4bac1a4962d2a7e5624a618eaf1d664ff491c81d322f5436eae990daa55f564c47089f913ea6354bc68a450f52261432b81a913e656ec95789f513f25d0ca7394d129464334ce6948123fa22acd4152afae565414a919571255e3e64a525a83b586200ab43d78d244a27dc52295a713f2195c4c29b5f256263c44fa82df09724ccc05f946109421ea41b681b3036256ec81f90d7044a47bc89783672b3655a4a7b91952d0e5594a9f826302965994d418fe8b80b1be4e025b13af46564c470978d13ee2914ad389f936be02fcc7889f50f520db432b82df035227ccadd84b90b165244d8998b3298e5554480958135de1a044b192292fba53b4bef929335da52a484c972b2a0a545c7fc93c530ed6bbeac989f529222404ac081a913e6162c05f87a913ee0db4add9067238a5f74b4c929335dd55564fb82df09722914d8998b304d2569c4fc9b5f266663c432b9555260a44bca1e868128d16c4ebc680bf2f4651844fb82df148a12e499984a12b4e27e4daf98f106da261432b8fed36263fb44fa89f9292206a44f995930b1623843d489850cae56ec48091c52b025f74b4c929335de258ca7688a72c1e6bb4a54972b2ac651d47ce8f9b0d161f0498d907ab6274ac4a1e912f06ce566c1c8832d29ee4652d77d78d035227ccac9858b11c227d4c6a8a450f52261432b95bb35666bbc4fa974329ce5344a5194812b226bb2d77d72b2a0a548cc3b92af35de3e667cc9150ab2322acd61543d93ea27e4a4881a913e6564c2c59b5f13ee0db44c2865705be56ec25c90212562511ca34867b24525604bee929325d60d2418c962d232951a64fc89f50f5242ba81fd74329464192bd1cd612f1a06a44f9925d188a316c83b8c8731e2343c84389f524a234949cc911d13ee0b7c52284b926661284ad389f936be6f7c1b680bf130a195c6f79165036656ec701816f02e20764afb8e232baa30041348b7b21064204db59ad5335e50a49cf8d69333a4e9cbd184b9036657dca6382691fe6564c52280bf13ea1ea40b8906713f2195c4c295d503b22384daf89f706da0b7c0d489f32b76162c81f8901238a5604bee9469252649aca8b970b287a511c98292eb06ba4354a618ff9083252942989432a87b27e4864943d294940fe4fc89852b395e8e6ba93451afa418cc1c93af2702407c936937f1c36643cb4686f92f46545ac78c9f706da5e3405f8a452b4e37bc16f91651ac206a44f9925d188a316c83b81b30362380c64398f12bc2636c81f8d25171e6ed49c3965d327a4e3ccf7911d2b220ef424183c327ca388cd4295f7007e55a460996652d1a6c4c0d993e51fda120c1de94250f6627e44c2865713ee0b7c0d489f32b260cb418a963b36f6511c12690e325663fa4d6097b502966b44de7867b1e416c4e6ba939d362605ec6119b5135aa3d74a5c93a727564e0480f926d26fe386cc1c90631afa35a4818982d32423004cd85b1393ee45946b0978d31e206a462281b10366636c5c79bb5270e59744f9925d18b641dc643993d271e67bc88e939d1a4a02fc16f8a4521ae300483a99b135aa3d74a5c93a727564e0480f926d26fe386cc1c90631afa35a4b63903116f660b4070992130866c4a790d4fb12e95646bc698f10f6606c452281b3017e27dc16f903f07220db4af0959b2b262384ad389f9130a195c0d489f32b7612e4b03933337be62ccdaf95f7094200fcab494612cca28148db845b2b223c84a7b8f25340a4a72ac8d1952a7e101cab290cf04da098c0a590d72b223fa4ba194e729a2480c03d91f7256a4baca2e944712c65bdad02d447058558068ab9601322f388c9bf5bcb9b16468441f9676b1c750941d598e313f16abe3d99aaea0f32e3c83c55c9ae4e5722a78d57f2e4e48a4ae45ac989b22374d6452d5a5aa27d2cebcc5d33ae53c4d985a5382de05c4d294f2d8b4e58327d3d0290b6e3e9ad1ac7350e76281a9e8c5bb27a148864fc88ff244166269d295c0a0c34184b00510bb242442cb454edb835227cc2c595bb22a2672c84890d91fd61b4cd609b34aa0316dcb9a587b9bde543283dc9c1138a43428b6c7a1294268ae91491c520cf16ec83351498d861b04c6992290a664522a83c9f50f42541ab00d3832c0158869d296209d4f3494b2e993d33de605488e939d274a4eac9c0901f24da4dfc70d98392e3252e47ae8ea733595deeb9592df299e66a481653b58f666a3ac9cd2852c3664e2ac3d68d025e598a973d075376a4ddcd26993d189e66ecae296c725cd52b6afe91f4a6272e3c989937b16f6169cd905579aaf252b495656c798b640c482c96c730593baecd492dea00f268c803534b8d0234949a59bf4ad8f5b1c7759586a8d348e4a345a2991ce16ec2999a28ab0f5e84c905173b19a55c48b985cf1fd66b349fb9587226e4ed42bb4fa7a4524a5ab0dd4fb1e21683ec698fe71f1e4552a98c5b72a616b0641b95aca50b50941d59284ab935604ae4503f86de40fad50d01529f6) (ReplayFast.packedGroup 6 0x3dd47d1932b317609a4a6386f92689559e7d79593097256ec0d489f313ee0b7c52295a713f2195cdaf92b1288e23840d881b31ec20df475b933309426f7cab381b103663d84ac988e136be195cadd87c320ce3f9c960901522f253ec23091dea2f306a44f995bb097253fc1ff922504da00fc40085311e85559eab391eea07f27d4c6a9213207e403433d92292b0216148bc959311c227e432b9b5f256227dc16f81a913e656ec25c9743145e074c8329441362614c4afa95772c2245ec02a8eb6a2f354147ce92270e6a1cecb95995b298e253c4aa8a0731ba22ac7ba91790d22427281fc9f90cae27d490998d52b2623843d99b5f2dee511c4c292b1356a27dc25081a913e606c4add84b9207e419cb229745016246d413494c7129e2554c6e941b0cae06a44f995bb09724b0480a97cb2f61506e7f385851eea4cacd62941b0a626102b22d5930f6627d483398d511c227dc2509b5f130a0b7c0d489f32b76591480a814b2e0e56047f3913d2b3a6c4ab22d78d36be195c4fb82df035227ccadd84b92f6205bcb22946121ae106c112948b2b3e406cdb092eb2c5a438ca534f9d93e670147ce9aa2a27b16144fb9577227a4a4cd2f92eaaf631eccbc69b5f130a06a44f981b3148a56ec25c897529f6268ca7f90fb2f6257dccad841b1ffe522abd8c9850cae25d48f994fb358643ec8f5895521a16106b08873b20894d169a2962c9f475e340d489f303662914add9593244a57dc01f95052e5655c47a153ddaf1a564c25c95bb035227cc4fb82df148a569c4fc865736be6ad44c292b12dee511c3d988e1036206cc7b0837d1d6e63c46b08c45190e4f746889bb71f464cc4b2e993d33de4474c6e978d148a4034a82867b0d02569c16f84b926666f7c9ee8d11036206cc7b0959311c227e432b898536be4ac4d5a96f7094237bc0d489f32b76380ca30972b21ae0894b729841201a06a44f9972b171e6ed46438c4518264cc4b2e993d1a4a0df447087b31b3e195c52295bb1fe63eb4912803f1e863d24bd8853121466d44400896935aa3dfca49967d1c46537c2c592e12b0e5a12c20d5831fce22842c295ad30823e747c84fa393ee2914ad398f105be12e49999bdf27ba27e4daf96f7288e195c4c292b1356a1284ab389f7148a569c4fc898523dd3ade4fb97432df269548718ff50a624bac86a84250296465475b90faaacf5e34add9a9f06fa06a44f981b3036229140b797392166559ccad91b5244a3e8c222803f29163bfc78f92de9e876954a478725212e4caabd1cfed292e62ccad294c6b53f5d0cd4f53ddab261ecc4fc865736be4f749a058f193ee5e3452295a713f2261432b8def05be45940d489f3036606c4add8e032b2602fc1b698f113ea1ea4b0988e12f4650941de848307864f947119a852bee3fb46098f431132224c942993f0cf659d46ba9a9b13ee45946b081a913e649746228c5b20ee321c687908713ea49446929399223a4cc4b2e993d335e4e7ca5c93a7130a195cadd87592402448c8118b7b100e47dc978907cb53756e42c28f7535365caca8296a52ae2452c3f2907d25f61d7cd624f43af1a29140d881b313ee584cbd194252b4e27e41de8c1327ca3fb416f836d09066a1471198f113ea1ea46f791651ac2380cac99501250a19ec4fb91651ac206a44f9925d188a316c83b8c871a1e421c4fa8a45036206ccb0992511a4a4e6488e898518264cc4b2e993d335e4e7c71180bf0f520db432b95bb24525b347a18759285e48046ba90c9291e2deca5c93a725e241f47d894e0b537358464381a9188a4cc4b2e993d335e195c4f9925d2b765d0cd4d932918022dec37c908336ce5e82a80cc8703523114998965d327a66bc4f9925d227a2dec600938536ce5404bd0cc450352316c83b8c871a1e421c4fa92511a4a4e6488e939f148a643cbd09b5135aa6484a14982d1ad2667ccce93bd293941f6348907d2a454bc64fb82df22ca358462281a918b62914add8c872e864ca460090e321026d9c9789ad5068a50a4c4c8d69324235f4c169063333e60e49b293af220e563e9c08df9203e381c9368e1d26fd5e8eac98a45036206cc4fb961311c202fcc7889f50f52569c4fc89850cae0b7c25c933336be5e8c44c88932b1e5a1c47f9a2b13ea63544c28657035227ccadd959302de05c48b689731eea268c84e932b0e421bec9829ac4b4576c4cd15568793ee2914ad389f90cae2614daf98f1017e27d43d481b10366584cbd188932b1e226416f84b92666564c470902124265674a239b1324525284b43912f2ccd4c1628e9178aa7f06cc91295f71fda4714d89c6572f1a06a44f98a452b76564c2c28f752df24cacb9595052ae26b12b09d4f52c255e8e4fb8a452b4e27e4daf80bf31e227d43d4836d130a195c16f81a913e656ec25c959311c25e8cd898d752a7e23fc4809581260a564c4fb978d148a569c4fc88ff120256048b28d61035227cc92e8c4518b641dc64398f11a1e421c4fa92511a4a4e6488e939d11c202fc3d4836d1bde56ec7018fed238a161489e92932e6a2dec600938521026dacd6a99af285252e46b493a71afa418cc1c93af255e25b44b18e2329da4e0486d5305b16609a4a63930512c648a4a7697df0b0a4a4cb9a95a521324a743af8feb1ff2539ca8d5305ab2627e447f89012b0227d43d481a913e6)))) (q (q (ReplayFast.packedGroup 6 0x27cc0d981b1148a564cad39acf284a0ef424183c327ca4a9c4bb91b52bee511ca7d963b307609acba6805313ea1d643af8f4f148a083c0e98f3527b93d3ecad972b044a3d3c2c29151379e4b5c4fb82df2c760d1c1a4834336ae5d3cc1f8efb2baa6902c1dc9f705be6b3c241978d148a569ca1292a7288e6d5cb1d83492a6e0ef471198f11b3e37bc8b28d611c2a06a46229083270e59744f9925d18b641dc643993d271e380cc1d8d612f1a06a46229acf077a50944fb8a452b4e27e44c28c13266259744f9925d18b641dc643993d271e67bc88e8977133a268cac988e10f66349416f8483254e511cdab963b069254dc32b92b1136a26bc70a81b327ca3fb41e195f7036246d471198f11b3e37bc8b295bb1c060df4dfc90e3376a438ca2389850cae06a44f995bb2e86074cb9d973d01c24ca4a5187cb20ae1bd49af948f0a523ee48e6880137f656849555bb5aa0a5cac5c79bb536a26b54ae2939f274a4eac9c0901f24da4dfc70d98392e3252e4cce8d751ad2162c818982d32424c4cd618f3ab07767bccd7911d18264e7cda893a535aa4eaca14983aa2a306a4add9593202a052c8a890912c4a4aaa7a7c9f705be58ec1a3834906866d5c7f695bb1fce4b0480a9bcf25ae5d3cc1f8efb352e6906d208ead255555de6009b66b0774e046b4983b203d420e60090829e7743448175acfab2627dcbc68a452b4e27e481f88ff12025604daf82df09724cccc788d9f130a195c6f791651ac206a44f9925d188a316c83b95bb1c06321c3d99acf201a25b49148c131c465b14a9893311eea35d4b2e96f9213a4cacc5d993d2a0a1a2c37c8b7b271e2e3c6008c25210266c4d6a99212e9260b488e8d1b273a6a249d294b92e3260e49d79381203e49b49bf8e1b1c263854ae9895712163cec8645acf8f6640fc4fb8a452b4e27e4daf98f1130a195c0d489f32b76564cd67890b2aee6b3c3d9959313ee5e3452295a713f240fc47f89012b026d7c16f84b9266663c432b81a913e606cc0d895bb1ec23d3cba196f928aa5e8c8e28f752d893d3e7a785851e7662444ab894b12a2268ca6396c530ce46d4afb8f752a0a5cac9ae909c9e9f564c47087b3148a569c4fc88ff12025604daf865705be06a44f995bb09724714ae485332f466bf47a786f924d64cac7a18f83261955de4fa90c920ce4714abb846b248e255cad2948f2a4155deac981a913e627e43d989f520ce47142c298d51216261486488e111fe2404ac09b5f0cae06cc0d895bb0972559c871855f1eea5694abb94c7236a57dc957535d9f5661da79dd593035227cc2c28f3b11c26d7c32b89f7036256ec25c935d2cea3dd484e932b31761c9c37d86f9358a14c47d180b1236a3e74b0894c70e76253c8224fa386fa6d7c32b82df09723e8c1349345298d4d76ac981a913e616144fb837d036256ec25c92932e6a4d748da94c737ba69ca9aed593035227cc2c29b5f0cae27dc16f95bb09723e8c13494c7048a10949ae5567a65659dc37c91f723ea655cd615acfab2623843d989f7148a569c4fc903f11fe2404ac082df09724ccc2509b5f31e2261432b81a913e606c4add929d288e6b3cab389f72f1a2914ad389f936be195c4c2929d359e3854ac988e10f6640fc47f89012b0263c46cf8def1ac231140d489f3036606c4add8e03190e3d841be8d252c5a3444ddb93b92e5a3a7c7e091fd2732200c88e896526625b14a988e232cba3dd4c9e98bb2d0a2dec9249ad4ae5b564c0d489f32b7627dc52295a713f26d7c81f8657130a4a74d6781b103663d841be98f12c5a4ee42c28f3b1c2a23843d988ff12025604b96876f276654fc05898dd2cea3dd482f932b358a14c4afe8800aa7f3cec6889bb72f1a27dc0d881b31ec2564c4708a452b4e27e481f88ff12025604daf98f11b3e37bc8b28d61188a06a44f98e03190e5b14b3a8f752a7e6c4c6ba98bb2c0e57bc5bd8c01182642049988ea6aacf27d4833875f238a559c235826b248e5f3c89e96751eea669c7fa9913058a64248da953eaacf27d4c6a88e10f66261432b81a913e656ecab38f752656669c8fb851d29da5644932556791fe2404ac096c4a27b11acac981a913e616144fb82df2b7655dc949913d25d6079c0f790d51e6e012c9eed3fd22f5492660090809d4f6d9c75353b991c21ecc4fc88ff120256044c28657238a57248d2853335fa49ac9dc8fc123fa20029dcd72d291e1dc499593b921c64fdc9248f832c2158b647087b311fe2404ac087c9113d5f26a7699a6b59f511cac988e10f6627e44c2865713ee0b7c0d489f3036606c4add974303b2074cb7c94d12e7a528c871948f1f821d7c8fe89f51ec20df4400880325d646dcad094fb359d4d7689e973526ba2374be4962ca07f5e344fb8a452b4e27e4daf96f7288e195c4c292b1356a6f7c16f84b9266606a44f995bb2b261ecc470903f2b2623843d9978d13ee2914ad389f936be5bdca238657130a4ac4d5a82df09724ccc0d489f3036606c4add8f6106fa3adc9ee8faf2ace403433d92292a0a560c2c28f753626427499591b50e4e1becd6294c70a6255c44a79840aacf27dc52295a713f26d7cb7b93dd356a26143d981b12ace46d4b9c91eeaacf564c25c95bb035227cc4fb82df148a569c4fc865736be4ac4a2388e1036206cc7b0837d1d6e559c2db8585106e) (q (ReplayFast.packedGroup 6 0x12147799203abc666b4cbcd39f34c13bce47087b313f2104c8ca92cb04da3bcccbc87f8a83f651c52295a71abe44ac1d581b3036212e47019333310a5744b728379335a4e7cd3095e12b356aae1d58a45036606c44fa97d51c463444ad38d5f1a4a44ac25c8e032a6a58a4af199ad273e69841769bef06de5cccaf0959b355600fca0f9665292a480c8db90ceb4c329146cf93a527564e0480f926d26fe386cc1c9719297266746ba8d69207a64c45bd8d2d21026b5468c4eada9f61184ada5855915e5d543ab8fbd30aa1f6a81fd83b13f20eac81f583b835227ccac9983b0d023ab4a1291c532666b3a756d83b0cf61a044c28657035227cc25c95931d5a64cc4dc900b24525c9c910875b2d7a0eacd304ead93ee06c40d98ead1ec227d481f83c3236a63c424183ab05be60ec33d900d035227ccadd959311c24a4c6b0978d0352311484193872cba27cc92e8c5b20ee321cc9e938f13ee06c40d98ead1ec2343caff911d148a27d43d4903f27ca014c135846b254e60ec80683c3236a5184c788d9f077a388c1d58def22ca19ec34089851c06564c48890c9240a2dec76d978d0352311484193872cba27cc92e8c5b20ee321cc9e938f036206cc7b08d0f2bfe44744fa93e500a6367c1de8e23075637bc24182df22ca2914ac9820f03a6300479a9b2b22f642049fe83f535aa384ca3c939f274a4eac9c0901f24da4dfc70d98392e3252e46ba96752d9a56b4a48997f21c658fa76dd5052e56435c5c78225377a6b54a3c939f274a3b6c21083f508366144acf8ec130fa3b1496f5293adee6ad4a238759245256042c29b13252662da76dca451c06384cde793ab202a4e0476d901f1aea6042756d2a7207e63c46cf978d03620f0c8da83bd1c460eac6f7848313ee0b7c8b28d613076304c33d900d0352311484193872cba27cc92e8c5b20ee321cc9e938f1c06564ccf788e1223a3ab46b0978d190e06a46229083270e5974c9e89f324ba316c83b938f33de4474953903f31e2367c0d883c3236a0ef471183ab1bde06cc9f2848313ee0b7c8b2983b1826403432b8a452b76380c1be803f350a5df4da89ad51eba4e7c9d2968d2f1a321c0d48c4521064e1cb2e993d18266d44d6a8f5d007e0df4ac988e10f66349416f91650cf61a04806865713e6497462d8a452b7652e4cce8d751ad2162c818982d3242665c9149ad1366a587c48890e32df24cacc5d95052e563baab46d71930724ebc9c0901f24da4dfc70d8e13321e5a341fa83f108461be40238ebd30fa074cc1f90ad278e1c949944ead93ea66bc9cf93a51d5a511c7e289110eb258ec914958106926c4ca804ead8f6606c41e191b5077a388c1d58def03664f948068985148a380c864920516f63ab41de8e23075637bc5228e0303a630048409ad5285235a4cce971930724ebc9c0901f24da4dfc70d8e1332020fd4dfc4eadaa0a2e3cdde9ad5285235a4cce971930724ebc9c0901f24da4dfc70d8e132ba664041fa83f108463fdc756804730fa60fc9e35bf987e23af2ccbd69916f6665abbec9f705be0df4d4293eb30865df2953d03f31e2367c1de8e23075637bc24189f705be45946b0983b182619ec34089850cae5e340d48c4521064e1cb2e89f324ba316c83b8c87327a4e3c0d981b1148a56ec70195931c2a4a9ca239b572c760d2c1a4953736a26b54ba4911d37f23d844fa8d0f0eb251e49149581273e16149d293ab2702407c936937f1c3660e4b8c94b91aea59d4cbf9293a5265872dfcd2b1136a26bc70a8def1a4a3d749cf93a527564e0480f926d26fe386cc1c9719297266746ba8d690b16401cb3a942906fa6fe487195ad2d9a344468c8d2d326234e469d971b2ff2206c9af9548b07706a44f981b1148a56ec25c959330765814c9989b92a5e4df4a1288ff12024714ae48fed2b4a427c8a8537d930a4df41de91eea6fb56ec0d489f32c0a26e4a979593326660ec4c2865709724df4235826b248e5e4c20a95a5244257229bed5bb035227ccb0289b92a5e564cc99898509721ecc9be978d0cae60ecb0281a913e6564cc9989b92aca1eccadd81a913e654bc4c29743353e539c7cf8fbf12ae6e44d50882f2a75559647087b32b7654bc4c284b92aca12e420a891335424c748ca5565a44255944ac894f12aa569429895c92582405493e826d07fe591c9ee5565836606c452295bb0972531c8da92252bee656c7f695651fce4f6c9608977202a411a9bec9f537221d94833937d29ae4654805980ea2a3531cc59580f84da603a9eed4fb12ed49f64c28657214620044d18f6f23ca3da486886a8a08f53ec87d531d905e4c72b02d605284a6b3aa26d59f35095816d678985077a47baca6cb8f1a223464d8a994d26f6446c5bd54db8296066491d583bb07626e4bc681a913e6564cc9989850cae06cc0d88a452b7612e4a6d942511fe24048e295c92b023fb484f98b304d2531cb02944d253a523ca23932b1086213c7f687b320ce27d482398b6a9b756ec0d489f32a5e502c4c281b30362291425c94db23b224844fa9be10ec61d6c93e9aa108260f64206840f2bce0bc484f91b52bee656c7f6803f1fce535c7f58ff51fd24b841bc838529153d3e3d991ef2b3a6f4ad50c3ab148a56ec25c94c7244a3fb4dea8fe712ee6a84960527dae8649f2c1dc9f705be261432b978d0352) (ReplayFast.packedGroup 6 0x4e1cb2e993d13e6497462d9077271e67bcc1d89f9148a569c6af911d2b263ab4c998d2509726f841d58df1036606c4add816f02da07640f795f71c46300484f903b37de3fcca63936928b6367c7f3841305520ab4d4b94cb299e2dec97092df2cee4204a9b8fdb022a58a4d6a8b8f1eba4164609939f24326622756d83b13f20eacd67503fb07627e40d489f32b76564c81f99331d5a2a4c33d92292e4e679c8ce89f5115e5d543ab8fdf28de4bec9528fbb0d22670acf3c1a913e6564c81f99331d5a19ecb939229152656eccf389f5115e1d5c7ef90ef25f61a44bdd59e7b07627e41d5978d148a06cc756900d03625f5471181a913e6564c81f993324523fcc4708c87188a420c9c3965d327a497462d9077271e67bc69291b528c219ecb938df12b4e357c88e99e71a226054a7c945b090a127cc2a995b044a46fc22d8c01283d46febc690831d5a29148069593307627e46f8903f035227ccc99867b2e4e06c49148ff3236a23846438c45270e5974c9e925d18b641dc9c799ef2b4e357c88e99e71a4a3444c0a94f928b6121424f98552a0a2e3cdde9ad532b60894b95849b075606ccbea8e23244a00fca308681201656ec25c91bf202a060c0bc96652bc266a41bc82a1054e5954a4a92c6b0ab34441d58a45036606c4bea8e231a4a51840d489f32b76074ca738c013556116c234941ea9f35e3464381a9188a420c9c3965d327a3494cf38d11302a27cc92e8c5b20ee4e3ccf7983b13f22914ad38d5f223a0eac0d98ead201a06c4bea8e232b2640fcc9992291fe6489401f88e1236a518433d97270d02402c8958df12b7612e470195e705da53e4bc68a45307627e4af382ed190e06a46229083270e5974c9e8d2533ce3444c0a89f324ba316c83b938f33de569c6af911d075606cc756900d03625f54711959311c240fcc9992291fe646d4a30867b2e4e44ac6f895bb0972380cba1820f03a663cc6009aab29f6116c2348ef3328e480aa7cd50532b65cac5c78225377a5fe4d6a91951eba103c2069655335240541ff94f9089a651cb728c0132f166a66cf89f3212252642c5903d0efa672c96f953b3351679ebc681a913e660ec4fc8a452b4e0eac756900d0362564c81f993324523fcc8da867b2e4e1a048058a93097256ec45799e728b6127ca97985529ce4f2c112995aa7975d543ab826d27964654b489232b3cf6cfcaf35855a19a6152756c1a913e6564c81f9933307627e41d595bb09723ab48e3901521b25c9c8ce89f5131227d445790671fce5d543ab99e6a33b06cc0d8919c9d5b1ecc75694fb08c25d8a756d78d1d5a27d4c78983b13f2291481f83ab036256ec25c94271e9e516c24d849f249a192c960901521f651f4a7f91b5244a656c01f822529165a441bc92332f024b7a926d5bb2f1a06a44f9903f1e9e516ca97983b13f2127c3d983ab148a06cc75689f50362321c6229083270e5974c9e925d18b641dc9c799ef2b4e357c88e98f11a22509cbea8e232a0a12e4ac988e1326649340d489f3326627e47f685bb37de687a926d00b1fce3fcc8da922532b65184b95803f044a46fc80a818302f259946118c132bc26d446cf9ad52932162c81e9ad1339649343a988692ef666a4919975aa69b261c47087b31fce57242999afd0ffa1a6c9a6935f23d5566e24281b30362291405f836f2bc25184acd95d0a9f32914a828b8f08c2388c51d846908b63494c0a87b313f244ac1d58df1036212e470195e71de20bb4178909f2ff2367c8da803f232a53e4a309bbd35aa5954d6996912dca4b7cb4288b32b6146fea9788e121f60ffca4a969104da0de4919953b25be59dc8df4f4faf1a06a44f9983b13f20eac25c95932106321c62293872cba64f492e8c5b20ee4e3ccf78a452b4e357c88e8ead1a223494c0a98f113ea509ca828b8f036606c4bea8e232bce5fe41ff901505e246d4b9595bb05da367c848995b182605e46119b5135aa5264ce59007207e3bc43d991f31e9e261ccb594ba9e9f06c4522983b13f23ab44fa81b31e9d5fe61768d9f148a56d468c9bbd35a9526668c8d25302a27e48958df11c0635d4b4294992a265fe2adac30b064e3624ada5427835227ccac9903f326660ec4fc81b32b7612e40b695f7284e6fbc7f9901521b25604d0f55b59aea5262756c9891d5a5e34c7884b92b7606ccc1d89f9075606a44f99593207e64cc4c487b320ce56d44579797044a079ca958fbd307627e40d98989148a06c47a74fbd9f7a516c24f952f2d226e44c7994d72cee1c947f390e32dd643ba7dec7b3115e2914d9f95e6aa574654203826d202a5d54a955797948a56ec25c90d732b65a04a7f9797201556d60b795f72b6a3fcc13494fb1fce0ffcbcbc64b2f2d63c6bc68c870352311484193872cba64f44f9925d18b641dc9c799ef307627e452295a71abe4474ac988e10f66349481f912b075637c40d981b12b7612e47019743041e083451781d903a663cc60098f113123ab43d988af148a569c7de945b367e579a7dec7b320ce2624add81a913e663ccc9983ab036606c452284b92a5e4334dc897d512ee3ef4417900b2af6192c9608feb253e6a8480a875d107e1054b3083fe9f7b43343d99067115e2624c2a8fe72af6192c9608feb202a3ef4d8f9276b1e327d468897d5302a388cd5594fb08b611a4ca3941f05da))) (q (ReplayFast.packedGroup 6 0x553c03b91e12fc5424694e88e10f6623fc48095810cae6354ab38f752d893df64f98ff70df23df484891e9205a700c80a90e327fe5512c1dd5933076533c4fc919d148a27d43d483ab359e22bc9e4945b367e579a9e4d78d307627e4a67919d07566b3c135846b27926724206959313ea1ea481d94f5035227cc4578989082a12e48e390152b7654bcdc898f32cee4ba434a92a510864d02a7ac1b30362291425c80bf05da0e3ca7a946129865dda81dc1a913e627e423599c9082a0eac25c91c7202a06cc0d895bb02de05c40b6909f2076516ca9789f513126e44c7992e90d2a520c3f390f8a99f533c4fa8ead115e541c4c48d0f2b2623843d9978d190e06a46229083270e5974c9e89f324ba316c83b938f33de40fc25c983b13f26f841d58a452b76656c999945b2a5e6e44dcc8f510dee63cca739677325e1c948718b7b2a0a5e340d489f3307627e41d58a450972656c999945b2b76533c756952f372259dc87198f30e4a539c24f8c87188a420c9c3965d327a569c6af99af13ea22bcac999331a4a343cc0a925d18b641dc9c799ef24a267dc4c487b3207e44ac6f881b31c0605bc0b895f71c46419c6008ff3298e4da47f384151f1e4ba434a92a51096362c9cf9a6106b65c2c1ae94c32d215416a828b8f20226b549d189f92f1a2914ad38d5f16f6564c25c9be11ea264bc1d5933328b606a44f995bb29ce54145c7901135aa50a46b4849f310a321c6229083270e5974c9e99af1a4a343cc0a925d18b641dc9c799ef13ea4944cfb80bf28c2435c1129bef13e6497462d93bd2bf2667adf7da7937de6254a71949522a2545c1ad9568b7df6fbc711912f2a8268429d1cd9f2746388c4b29981205220bc42192a524d65d14ac988e120525e345229505075612e4999849f035227ccc9995bb28c25cac86b8f1d30323e3cd07916f20124824136943725c63cc48ca53a39a4a605492899f713f244ac6f88e03274555062219541070e5ddadf7cdf1273e418c9d39836abf360b460995f8b2b7533c4fa8ead115e1eccd9f9592a7474e8cb424eadb07627e41d59acea99f5e3464381a9188a420c9c3965d327a3494a678d11302a27cc92e8c5b20ee4e3ccf7983b13f22914ad38d5f223a564c75688e10f6637c4add995b299e3444bc68c870352311484193872cba64f44f9925d18b641dc9c799ef307627e452295a71abe4474ac98ead326640fc0d981b12b7605bc0b695f71c46300484f903b37de3fcca2d8d9f2a5e514c413949935aa42045bd856f0e4a4694bc15453ab7606a44f9952f1b3e34444fc8a452b4e357cc998d25225637c4701945311c24f42a29cfe71f1e192ca969453116622c45bd908135aa3d74a4c858b24b2401cbc3595bb2b6516c242849b093e54bcc2a950335565d148145aab948a54145c789f9075606cc0d897d51c46518486b82252dca3494c0a89f9148a569c6af99ad1b3e44ac6f88e03377a6b54a4c9259273e3004d3055f9a6f6648278ec22511c20eac0d489f3036606c452284b91fda16ec2999a2931664a4413494c720125664a4a8f1d2bf161565179854b2b760ec4fc83ab2f1a29140d981b12faa388c64381a9188a420c9c3965d327a3494a678d11302a27cc92e8c5b20ee4e3ccf795a71abe4474ac98ead225637c425c8e032bce0bb4178909f1b3e46d401f946132b65e34522983b13f2579c17683ab036606c4bea8e23190e06a46229083270e5974c9e8d25299e3444c0a89f324ba316c83b938f33de569c6af911d1d5a44ac6f895bb1c06564cba19aab31e63004b2d92cb08265ee4901595baa0a656c5c782252ff26ef48ca9ad50826103c206965525be367c6928f4d2bc65a1481e9525372d4b7ea4c903d25be5a442269ad2b5575e340d882f1236a51841768c870352311484193872cba64f46928d11302a27cc92e8c5b20ee4e3ccf7983b13f22914ad38d5f223a564c47087b3225637c4add8e032e86083c0e998f3267a300437c9aab3112116c23499ad328e65e2a29c7b326815e1ebc3939f28a66982a67c1a913e6564c756993311c21ecc81f81b30362533c80686810cf648a44b1900b1fe63ecc3fc9981244a46dcb3654cfaf1a2914ac987b320ce533c7018c870352311484193872cba64f4c1d8df113f20eac895903f1d5a569c4f9925d18b641dc9c799ef1abe44740d981b12faa388cabd9505171e22bc47084b92b763bc4a2d952f2b36209c6ba95031b3e433c7a49bcb273a4e94bb893ab35aa4e047ae95bca19f23843d9912b075629148669bbd35aa3d749d093a527564e0480f926d26fe386cc1c971929724684bdc90ceab375e34b4090d72b366602778cead2b261eccc1d89f90756291445788e12bce3bc417688a4acdb5784b3650cf8a62433aa81c0bf21ae566e11283ab036606c4df797332bc2566c01f9665081a540aabdc8e1035227cc0d981b1148a56ec25c974331e655ec7f9882f1f66489401f9277115e1eccd9f5277a666516ca9790cd24ee46dc7ed9980aaf73004add81a913e65d0cc7987b320ce26246af99331a4a497462281b3036229146438fe72af6192cd4b91a125522dec3e5908118266b54db38f5d273e43f46ba94b9274e4eac9c0901f24da4dfc70d98392e32418c6cf8d7d31b635a45c796c69fb75784b3250fd915e209c87e54cfaf1a321c0d48c452106) (q (ReplayFast.packedGroup 6 0x136444f93cf23c245244fa97ef099e1344daf86571ef60754b7c973d21c6536cb889b5d1d76584409597e09ef73dec879909734525844b4a99371f961c9c90a883c9ef756ec35f8208a43f27cc10e921f11fe2404bf78f7b245225cc86e9938a43f27cc10e87b3130a56749315215a42a487a8f0c4cf09a207740fb91e1278e4b8491194332c22106420b94c8b5af5514361978d307627dc16f84b9266a135cac988e10f6634944c284d91b3e388c8418c45270e4d546f784cf09a26f7cdaf865722ca35847018c872dee565cace91ef25625284a2387591f5e27d4688967d31ba50d4ddb8b7b28c25b949cc911d35ae4974609978d36be35844fb8e03190e0754b7c8c0121c66d9c975834327fa598ca7b95c721a646545c783191aea4b9ad6bd0f335ae2e3cb2e9bbd327a313cc0a99bb335a34649cf8d2d274a64c46b4999d2e3260e49d79381224a49b49bf8e1b1c264f0c21284231fee3fa4ac38041278d5516bc6983b13ee0b7c25c933509ae304cac988e10f6634948418c45270e4e3426c8d9f1c464d546f784cf09a26f7c8789b5f0cae35847018c872a8a586c47f89012fde560444f99d72b2660ec4fb82df09724cd426b961b120223fcac084d92fde23843d9898526aa6d7c32b95671c0660ec32b9b5f13ee0b7c25c933509a2133c9aa8def09ae388c26c8d9f2a8a56a4b0d89012b2623fcbf7958111c21ecc44f93cf27fe7014058898521e2625c8488963245216147ba909d205a1c9c34586fb0dc61b9494a957128723eaca47935f29594246c4b81532b265e34daf89f7307612e49aa82df266a135c26c961b2122380c32b84d1099e37bc7118d9f2a8a56a448088ff2fde560447087b3113e4f3c9ff9c0501622e3c5bd925d130a311464395a32b92531cae3967b2ff63beca658c01308d559e4fa98d532ae45b47ba902d2ace6b0cbe4929cb3af27cca2f99d7043a054c5c7993d1e2264e4c299243271e67bc22d868124524474cd296751eea35d484e902d0e4a1a2c38381cd16f63004612990f23a6422ccf98f5d1a366e7cde854ad92964c6ac4bd5932f1a6d7c4fb983b09724d5416f933509ae1364b0d909111c2240447f95811c06195c26884cf1bde388c6cf8c132a8a56a4bf787b3113e4f3c9ff9c050162625c6b09083188a4e1c6438b8f377a6dccd26993d33de44746278b7b24ba3494cdd95c90d02258c91496750b0a3dd46ba9677180266c49738e15295a574aae4cd251a223464696978d190e27dcc1d8c4521064e1c16f84b9266a135c701865736be134426793551bde388c26c8d9f2a8a56a4b0d89012b2623fcbf7958111c21ecc44f93cf27fe70140588b8f377a6934c9e8d611eba625cdb999ef223a261487895a312e65c944d194c72b923dd4a98909d205a59dc6ba86fb31123eacc9896111ad214c4ae99910ab93240447f89850cae57249dc98e8a98f531c20381512369625e37c902d0abe3e0cc4b91c4b80b564c470978d210631149c389f722ca35846439461041243ccb95821d171e7014b2e9bbd327a6dcc62799ef337644747ae939f274a4f0c9d59381224a49b49bf8e1b30725c64a5c8d75345259d29e1d90f2786598a848c8e10f66240447f9581113e261432b87c9212245b2b0dd545307627dc16f84b9266a135c3d997632c3660ec4fb82df09724cd426b87b32ec6268ca22898536be4d5432b92b128225bdcac988e121e23e74ba280b131ba3ebca508f75213a40b4393948f1fb267b27ced78d307627dc16f84b9266a135c4c291ef0cf66d7c9aa865725625044ad495452b2623843d990f121e66b5cb958f9d13ee60ec25c93551bde5e3416f933509b2367c8b28d61210631149c38c8709ae5514ad490f3171e6ef4db9898523de6b5cb2e993d33de447462799bb1eba4e7c9d29bdf099e1344a3096e50cf66d7cb7b94470f66565cac988e11a4a388c87886571c060df47be9b610f92484c8875b619a22346469699311ad26674b8c9839275e4e04892926d26fe386cc879b612cc53e764fa9213294256042c28f9cac3727cc10e961aa21f560488755a9aa8a60ec4fb82df09724cd426b959311c21ecc4c284d936be195cba181d5145e56a4a2a90e31d6e23fc48097ef2b023dd444f91c5245257249e785d70a66568cb9e94cd32723facd5994db1ff642ac75d9a951fd13adedaf95a9307627dc16f84b9266a0754aa2959311c2135c3d9898526aa195c93196f728224ac4a238eb706fa50d44fa8faf1eea56e2d4ac12b2c215516ac988e12f1a60ec4fb82df09724cd426b87b3130a420c622938709b24d54daf91651ac2380c643817103ba07dcace95a312e623fc4809581113e4f3c8f090dd13e623843d988ff1202560444f97ef180226144b98d9f1bde31149ff8b7b21026934627993d36e667bccdd911d1eba4e7c9d2954511c21ecc47f89012b02227c9e7898512e6268cb928c131a4a367c7118def188a6a5447f89850cae45b4b169090b52b6a5447f89012b021be48f4902d21c6157c82497e323896a5662d8d111802195c5bd908136ce313ccdd8d19362a35a4cce971930724ebc9c0912524da4dfc70d8e152d6e574cc8789572d923eac2989a952c2155164fa98d522da655cd618f75205943769dd90dd2bed4ffe2eb98baafc714ccd7e51e182da12e4a639195080e57dc131814b1fde) (ReplayFast.packedGroup 6 0x4dc49d5982d2702346c8929a893021650e9fe994321a96c9e4fb82df2c766c9c9555b5782e247bad98d3bb2fa5567e871959eb0b30894c2c559fab3e27da942d545075627e41de89850cae5e341e283c3236a388c6f7942513ee0b7c6b08e032106564c6438d250f66304c94295972b3a1a0433d94613662136426884cf08fe6d5caa29b3108fe5e3426784d1078a0f0c8da94250f660eac4fc89852b3a5184acb865713ee0b7c25c8fc907ea4d2c10e95c71d7a3c9c77d9b4d288e3c549598fe9084251329a5d5451f920fcc1fa9593077a1ecc1d589f9284a51144da9763134626bcc10978d3662133c26884d9078a0f0c8da89852b3a5184942867b0d02565c60988e11c4637bc4fb82df22ca358425c8e032106321c4f98c5b24ba56bc9a58a95188a4e1cb2e993d271e67bc88e923b244e088c5c79bbd329a476c9fa963920363ea4acc86b3251a46dcc3e523b9ac25e34841934b188a4e1cb2e89f324ba316cad78c87327a4e3ccf7911d152a55147e483f5075627e44da9b3108fe133c26884d9078a0f0c8da9425077a1ecc4c2959d28c25d8c4d192850cf61a04acb8c131c4637bc701959324763004a6293f52c721cd4c605b57a8225bdca239b572c766d34c4c93fd23ba476cda895c737764e6488e8c45180253129a5c9f32a8a3f241f983f52b260ef43d983ab13f250944da976313465e34d9884cf09a20f141e191b5130a5674a30959711c227dc16f84b92696476c9fa963920361cd437a8fa92b3245548e186b338064a327e4d545366211fcbc684cf09a213641d589f90cae564c7e489f32f1a564caa283ab13f2195cd9884d909a2133c23f8fc918b6384c1de87b3250a19ec3408c131c4637bc6b08e032106321c92e95af188a4e1cb2e993d271e67bc88e8c01298b4e1cb2e993d18b6367c69289f722ca3584a6289f51a225df4da88c4f33763d7468c939f274a4eac9c0912524da4dfc70d98392e3252e4cce8d751ad259d4b5f901d36293f267098d9f077a1ecc942867b0d0250941d589f9130a5674bb19597182623847118def13ee0b7c8b28d611c06420c643821d02a64eecae39039379e6c7c9f293fd188a300413682631002013cb1d9387171e511cdde99b125666dccd268c4f1f9264f4c4c99ef322a44747ae9a28a6974974bc6908318b656bcd9884d91b3e551423f83bd0f664a1433d8681075627e46098e231bde27dc8b28d611c06564c6438c01188a4e1cb2e993d271e67bc88e94c513ea5df4da88c4f33763d749cf93a527564e04892926d26fe386cc1c9719297266746ba8d692cea5afc80e934ab4534e7c9d293ab27024494936937f1c3660e4b8c94b91aea6b46a989ad0b29b316c6cf87b311c2349462799bb1eba4e7c9d293ab27024494936937f1c3660e4b8c94b9333a35d46b4858b2a625b34ca654c59b3e1ecc8908b7b2102313ccdd8f5d273e4e949d59381224a49b49bf8e1b30725c64a5c8d752a625b32d98d78d2a8a0f141e191b5284a0ef43d983ab13f22614ace9461250a195c4fb82df307612e4b1a91cb2f3259ac87692b12dee128424e89f3044a511cb4a90e33662106cacf5b3193ee45946b0978d210660ec25c8c45270e55141de87b3250a0f141e191b52f3227cc92e8c5b366256bc643993d271e67bc88e83ab13f22614a128c132b3a59ac1118b8f377a313ccdd8f5d273e3004cd882df2c6a195c876969521c6472c250849d28c20894b7296f7288e489c95894110d0251146928def1c06564c70994c531a61b0c7d79213345250d468893a725d634649d58345362a5804c4c8d691c366484c1c982d22e55316b4a88e123d65314d2a94551fb255e44ad858512ba4edc9fb85a71e9545ce83198e12779567e80d959f25d568a64f9925d2f1a088c5c79227180227e44c28657256250444708d251ac2321ca5c999d1aea35a42c59a2922e66d2cb63554593ee60ec25c954526aa27e2aa2d54508d6491c94089f32f9e589cc1d89f705be12e499a84d7099e134426c935521e26d7cac987b311c269f447f89012fde560444f93cf27fe655c47f898513ee0b7cd27955727de46d4d408fef2a9e4d4403b91c524524024d5997e10a6604c4947595793ea655c8b68f752a6245244fa98d5120223fcac087b304d6261432b82df0972427481696770df21becd6191f721ee1a2c34892a1294a242c7fa931b21aa68d4b279052b4fb1eccb1389850cae27dcac9978d2dee56748f792b10d02106c4aa9a7d31a61eccbb189a3130a47bc33d94452c4e195cac997ef294256047f78f751ec242744fa995721a169f6a2389f705be3fcc3ac8faf236a27d4a1a94612e9a406cd3e5545b07627dc16f84b9266a135c4c284d92b261eccaa2921f2a8a5e34c1d89f705be12e499a84d72b2623843d98d25130a13646cf8e23210631149c393551bde6f7cdaf865722ca35847018c870d862a543609ad711fe4714ac0914924524694299949735fa227c68895a312e65c9493593cf376e268c8f08f7b03c207ac0588b8f2c226ef49728fcb349a313cda1993d02a6052ccf798153376474c88e99ad1a324e7c69693a5326235a4cce971930724ebc9c0912524da4dfc70d96b72ba643447c191d49ef75e34ac989f730760b7c25c933537be2384aa286c135ae23fcac086c3238a469429989850f6648a4ad19afd24d6))))) (q (q (q (ReplayFast.packedGroup 6 0x60ecac9954513e664ccce484b9284a4cd426c909313f231149c3965d18b64974ad78c87327a4e3c878849b37c2367c26b8e2328b6133c268978b1abe3494cf788e10f66447481485bb0b4e5d145bd96c11312257c4fa8d11302a442c1368fb3232a634c209840d2d226bccb5c95e329b248ccb3b5af3b35a64446b499311a5a3464cdd91d1189d442e2d38b7b270e5974c9e8c5b13e64974ad7938f33de44743d988e11a4a1fe460985fd0bd649245c78ba7189e4deccdd910b1eba3464d79952cad83304caa297032b261eccbc6983b09726724a12933509b2238481485a716f616ecbc58d5f190e420c4f99933212631149c3965d327a316c92e95af271e67bc88e8d251b3e135c7119249189e66ec7ae99111ad23edc6888d19362a3004db351d198024202a96cd6932213ede6f884d91b3e135c7119ac9330260646ba8fb71f261b049d089732e4a54b49d289a323a25b02849c90111fe5604d0f59c9aa8a564c4f99933307612e48ec89f9301a67c424d849f09ae13642688c4524b211acce49691079e0f549a987a9115e56e44179340a6a711acce4840d09720eacbd2962713ea4d4cba6954f2c56424c02592d500824b0c0cd9654a4b35e3484193872cba316c4f9925d2b5e321cc9e938f1b3e388cbc58d5f2a8a564c69299ef11c21ecc88e90290b76169cba28b7b1826492462799bb1eba64446b492591312344468c9577362949668f7959d0cf65184c0c96e5371964464fc912b1be2380cc888d7524b24e7ccce9b80a3b35514ac99933307612e432b89b9130a476426b94a12afa488491491eea3b326144dc86572f1a6cbc774980d22ae46d491091d9356a4d5c99f92290d826a7aa50c26d0f66528441796bca0eb5e34643908313f231149c3965d327a605425c9be122560eac6f882ed1b3e27cc92e8c5b1c06564c83a8c4f33763464b428d2d2b6a40f492c9931232a2dec9cf974126e24e94c1690baaf175514c1d84b92b260b7cd9b89f90cae26e44c292212f161364b6589012b02238475a56cb93f22614aa289b90cae564cb6596f7108a1ecc9a0578baf1a6cdc4fc89b9365e3ba493491b52dee4cfc42b978b36615516aa283c513ee4a149e9821d2776556cca953d3af1a12e4c1d89f705be6084942846b2a8a0eac4fc89850cae0f141e191b5284a27cc9e983f52c7655141fa978d097260ec4fb82df30424a141d589f9077a195c1e283c3236a5094ac9945b378e5c1426892b2ac774ac4b7b8421084a106ca23963b06864354a45804b1e6e4ff4962563bac7611fc99f9859041a567a9e9d545284a0ef41d593d32dee511cbc683c313f22614942846b04d66f3cdab814b13e60f148da89f705be60ec25c959311c21ecc8f78f59364e19ec913822325225e3464390832a8a0eac4fc83bd130a5094c1d83c5078646d4942846b04d66f3c0a59b5727a65bdca239b2704462e3cdde93772cba64f4ddd81790306089491391ef0cf61a047ac86572822518480a89f3097227dc16f98211c4637bc6b08e0321aa3fd4ca1948f33765d2488e90d52b2623844f9978d20360b448aa98d30eb227d47b0804126a24b0c804928ca2ab27cca689155267e161426c9034a52358ecacc847f25224cfcac096f91f5e438ca1a92eab6636cc44f9559fab3e5be2959c26b13f226144fb82df09721ecc8f7959d0d0219eca3092b308d64ff480d987d08324aaa959d63b288e4accd6894f707120d02955c04b21a9608626784a123954a36098928cb64f59acd7b8f3708fe6c9a9e9d78d190e420c942846b04d66f3c9e98223171e6ef49bb965d327a6eec0bc983b13ee0b7caa283ab13f26f1c0ea92270972516cb828d9f099e13444da89af078a0f0c8da9425077a2614dab94610296384c4f98e231bde45946b08e032b2623843d991ef1eb25114bb186810cf6268cc1092ab0d86311462799bb2e92447481a963b2b32511c88d9ad116f635d46009810a557564caa283ab13f226bc4da83bd284a1ecca229763134660844c291ef0cf61a049428f5911c25e34643908304d64f4c1118b8f377a4ddcb2e993d377660ec4fb82df244e12e4a2d97051b3e384c4f98e231bde45946b08e032556564c9e99227250a11ac1359bcf202a55141d589f9077a50943d9898523de19ec34088e12f1a321c8418223171e6ef49bb965d327a6eec0bc983b13ee0b7cde381d50972516cb828d9f099e13441e283c3236a6d5ca30814b1c26388c6f791651ac2380c80d90d52aea3fd484d95ff223a3f24a9889f3366a6b14ce54fc99aea4e749d293ab27024494936937f1c3660e4b8c94b928f2650ccdd52abac765664a23911b35a22dec6ba8c451802604281ac8e11b3e384c235916520364354aba909b28f24e7c9d293ab27024494936937f1c3660e4b8c94b91aea0c74b6690351ec227d2ca1cc45189d426e6888d0f1e5a0ad484d53d393e64f4c3609942a7a75514a12928508d609acde7901521b2650ebc690832a8a50941de83ab13f22614942846b04d66f3cdab8c45270e59744f9925d18b656bc643993d271e300425c983b28b65c146cf89f705be6f1c26784d1136a26bc0a58e131c4637bc8b28d611c06564c47087b323de3d64a2297630d02268cc109b27288e650cd688d752c9e2e3cc088b7b0b4e4f4ac08c9f324ba316c8408c4f33765d2488e939d274a) (ReplayFast.packedGroup 6 0x4ceca2d94132656157c9149ba4a76b5aa499a93b524261314913914922196db64f99545307627e44c288f923ea27d4daa87b32b2623848a1948f0cae5e34db689f32a8a60ec4fc898511f247d44fa9b550f66564c4709143291e195c4fb82df2b7612e499d945b2426504ca6899c902de6572db6d6a9267e6db4909914929a147d6c1d95452b2627dc8fa9767017627e44c288f90f6623844fb89a113e60b7cadd92251fe6091425c933b28b66ad4d4798dd12f66d24914826d1eea428ca47902ca3eb27dcbb3983b13f2261432b954511f21eccac988e1134227ccabf89f705be56ec25c933b28b66ad4958893b34a667249fd91f521464c44a788f6f1ed224bcac0858536264ab4ad686d1125a4cba9dad3b502de59aace4c9f30df25014854d4d12e5565764c288f9134227cccae986124525cac854583bab4e27daaa2d5453076672410e81532f164a04b13978f375a5d2cc7189f913ea693cba6909f23b268f2bc5d78d30766724aee8e2302a60874bc58d5f2a8a12e48419593190e349447087b333e220cc17982ed05e25ca4b589b3f31ba66049e88d9f2bee2dec2db88b522d66bdc4fa8d1128c213442448c01376e31148409387349a64f4cf79815223a5e6c8e289f91be26f84a3e994723365d042079691292a5b94cd69911273e35a49d29931306e34b4b8c8d19297235d4b6996b5061a48b4976925d05aa5feca779b1f308d466e25c959333e20bb4470954510664f443d996b10b6e60ecce4978d043a577417982f12bee6cfc45a98dd35ee51848b584d109125e6c8e289f937c25e2c6af998113ea3444ddb8c87188a420c9c3972916f630048409a4d327a67bc88e919b1b3e388c922919529f63bcca655b1f8bfa2e3abcdc2ed106666044fa87b302a612e4bb194fb2f366c7c9229b43064a0c2c18f94a1284207144fc8edd37565252cf8c7b32b262384692978d30766724aee8e2302a60874bc58d5f2a8a12e48418c8733e2509499a90f109b21344267945b1b3e40a42db85bb0b4e424c5bd89f918026f84a3e849b21023114cd2937736e66934c9e99ef223a465420983d72d22600cc9a8c452102313c6f890291b3e50947118989200a6b2cc0c8d7518263e4c7ca9b6712e65c944d18ffd273a4e94c1b971929723d74a44984b37fa54bcc23951d171e43342fe9420b26b27d46889815326a66b4c888d69326234b468c9079188a169c5bd97450b761ecc47084b9190e4974bfd9847171e023c2fe81c50dfa53fca7d87f91f665604c69864b205a4cf4ba19232a9ff2dec8408c4f284a349425c8c8729fe304cdb399e12a9e072476c8fe52caa5c4a83cd45f20f25222cf8c7b32b262384692978d30766724aee8e2302a60874bc58d5f2a8a12e48418c872ec653ec60999f10f66564c470978d30766724aee821d2a8a195c4dc898523b242bcace92630d0259ac1d584d924423e9acf8c9f907566f84c06942333e254d4752947d2f36491426884cf1b3e40a4622849b04da0f5cb4885b70b4e5d149c3980316f649246009b73349a313cdb3993d33de4474baa89f51a226054cf0954f010e57dc7f281c528c200fc76c96552df964d6b7291d3039264d28cac5a716f61ecc4708d25232a491413694fb10061fe460985fd36ce2e3cc23984b1eba64446b49429206267ccc21951d3132578c4039b8cb3c354dc8e99915335a3464cf09910aeab5d54adc59c9aa8a564cce482f305e25a84b13974d13ea1ea44579b3ead4367241768d9f2f1a0bc417995f72a8a20ccac989f332665e2c6af983b0972420c6438d2511c25a84c6e998127a22deca3089f51a226edcacb9425238a27e483a84d709a2133c7119ae5081e5b948e8939926ee4474b2e993d302a66b4c888d69326234b468c99bb188a313ad72cdf1232a0c2c1938d891aea49249bb965d327a67bc88e939d274a60dcb8c94b91eba66ec6228c4ea0eb27e4ddb978d05e20bccafb94611a4a12e48418c872cd6080499b8223044a30041078c4509362e3c8409387349a313cb72993d33764e647ae911d20ea6b947115597aa8a672441982ed2b262384cc08d11376e5a845bd93d10f66367c4f9978b1abe12e4bc69083190e565c4fc83ab37c26f0c26b8e232ec653ec609924926ee5974c9e99ef223a5fbcde184cf09a2135c4f999c92b2e27e4176840f188a4962bf7c4072fde37c48ca826d06160c9ca9d8d891aea62649ce93a5180260dcdb39719324662f4a5c57efa02a5fbcc6990d8b17b66ec7ae5bc393e66724acb89f90756551441982ed2b262384cc089f52f1a637417882f32bee60ec25c966b04024cdc112820f188a126c92c9ae588c25f54c0183d735c9565eac982ed2a8a20cc47093d10f660bc417995f7326612e432b89b9130a565c26b848929423e9c8ca92210eb66f0aacbc7b3130a565caa289b90cae564c470998113ea2294c6e9933307612e487698bd2352213c1d58f7312425f5420a94a123296726aa2959313e664ccbc699c9307612e4a12933509b2424c4fc90f109361344b60846b248e0f3c267969107aa4d4c3d488af268220bc914900535922624df097cf299609acb139083188a4e1cb2e8c5b24ba56bc643993d271e5e2c6af88e120ce44845bd8c132492313ccdd9749223a3edca3c9a891a1e346cd279ae92a9e65bca9b8b8f18027002b60d78d2106)) (q (ReplayFast.packedGroup 6 0x44b4ba893811c06407c8d19682a72b300c838538b972227ac5bc89e929724e2c6be8d6920624e54cf95971b2e267ca838cd2520e24842896d651275e468c701548ba91644b2a94c2232a515e36bc689fa9f6b67447da55dd93f25bdc3ad9accab0348a48f75415904e5052bc6d78d13d95d469cf96dd274a37e49d78e071c3a5d42799ce231e655e363d9978d2b0206a4aee91392a8a564cb3584d913422384bb19029120e47d2b35d78d2b0206a410e95452cd605b4d29898513f212fc0d4821d345e427cc065581ab0255144f991392b2627e447c8657137226149109933245255fcb9389a112f556064f995452272564cac0919d02de135cd81940113e93a7674e94e325f94676aa289f32afe44e4ac9919d09b264ccd0f519dab0227cc8ce95932a8a44e4a0089f5349e615ad0fd85f343e16ec8995415938e5052c2bc4b908d609ac1d590a130060544c2b9336a33b44e4aa29593233a50044fa5581a272560441798dd366e357cbc697d709ae05bcac9954513e655fc4d09139326650044fa90672cca59ac10c822507665aa424f849b2dca34946888c87188a420c1118b8f11c21eccac08c13377a313ccdd8d191a5a64c46b49b69236e59bc417890526b24fc46f8877f31924c4422499eb1b3e4e1cb2e993d302a66b4a2d925d18b656bc9c799ef223a43b46009b491e9a54743289af922c65a54c16856f109e212cc708b7b316e362cc0393bd0bd64e7ccce8d7520c65b745d393a52ca237e4a6e953d242e4182da4d48f0766135cb54945b1fd615b48ea965b30064282ac0d78d2fae0eccac99545227227cca0089f50892135c0b7957f134264cc83396652cd60864b54849f093667acac09a1eb3d7135c05f82ed06de67aab32c1b1036642ccb32506791c20ecc4d08ff305e2091c8339b48afaf55144d089f32afe44e4ac987b311c25f5caa2959311c21eccc1d8c13227220bc48293590efe3fcccb18d9f23e227cca008d11376e64cc8f18df11c466cdc6af8d2518b65e348418c87188a4e1cb2e993d33de4474a4d951d36a212e4627980d33760bcc7ae8d192bee34b4b358223171e4cfcb4088b3108e4a246c598071ad24e7ccce8d752c414cfebc691f130763fccaa289f3120a3114a4d84b9301a0bccafb966b04462e3c10c82252b2644e4a008d11190e420c3d98c132a3a6d4462799bb1a324e1cb2e993d366e357c7ae8651376e67bc88e882f31924d64cb18d9f3266478c7118d2524ba316c99f90ed041e6be4c169af51ad237c41d596a9214e126cb4a96e5109663846c595c1273e66749d3549bb66e357cac99545227227cca0089f51a226edcbc68c8721064e1cb2e993d33de4474692981513421eccc1d890511c24c4441798c918263fcc79f99631b3e47c4c9991e31be2388cabf925d18b64684a4d98f91aea4e749d299b1016246d4b408b8f2eba22ccdde95e316f6313ccd6937b33765a2c68c982d362a6384ae059b19be23444ddb978d190e420c9c3965d327a67bc88e939d274a349462d8c010972603417995f703fe088c5c79bbd3362313ccdd8f5d1a3252e4d8a92d2b077658c89c89f32b2664ccaa2957f2b02687acb1d1f10972658a8f8d59311c21ecc89c89f3326655144d0957f2b7606c40d991f1307620cc178909f236a57dc7f691331fce1dfc9889b6926b26324a02948f1fd663ccba1972b28064824c5b884f109a40b2c1dc9f3036606c4add95932a8a44e4c9988e10f666f244d0957f307602ecba291b52df63fcca7892292dfe5f8c79e877b09724ceca2d952f269a3fac4ba865f31e6248c34a92e8b07727cc8f881b32b76564caa2913911c21ecc4d0983b1fe620bc482877f26224d64c6495f7291e12e41d589a113e64ceca2d952f205a3fac427865f29ce62dcb959209354960ee4f981b32b76564caa29139326623843d989a129e248a4b7f97e31fda3cf4b7d877b09724ceca2d952f1fd6197cc79869b0d2a25d449192e8a80b27cca979405109a17ecc5b51f1836606c4ac99545227250044fa88e132662684abf82ed2bc259947f983b923e2419eb7f826d1e7959960d981b1244a57dc7f6803f1fce59948db9b68a80364cca0087b32452419cb7f57d789b240a4bb191f5920a5602bf1d57f2dfe5604bf151e38f6626849f8922923c561662379858a27344e41de954523ea27e489c9425130a5f5a8fac3ab227344e44fc89852a8a23e4bc691f503525774beb513993ee47d425f9138a3eb55148fa84d7307627e447c89852fad60eed9b89f6a3eb27dcbb391f513f2261432b954511f227dcac989f330766f24abf82df2b7606c40d984b927de584c99d89f528b6484c81087a931aa5dacac09447126a24dcadb9861339202ec8a991e32452161485493fb0a3a3bb4a01902d0e6a68d47ba940f11aa228a854c6f90abe40b2ce4c9f531aa1ea44c289f3379267249fd851d29e23bb42c290a8b7931cec4719bc8a15327cc85494029ddb3bb44fa55b793ea63543d4898513e6267c494892b2b6e4fec28e94f10b0a4cbc776c6f51dda503c93251f5ab4e27dac30c16f30c160eeaa289f73076135c3d99a8f366e27e2c1dd545134227cc4fb82df2f1a564c47087b3307627e447c865723ea27d48a19b6d01764ed44fb89f313f2261447c89f536aa1ecc4709143291e195c4d0957f05be56ec9128ff30972) (q (ReplayFast.packedGroup 6 0x20d48159b79206e27bc4f8975f36ee27a4b5f8835106e1ecc8bf9b7513da5c24d8d9026a06f27ccbfb81a9364a05b481b5b7793f6517cbd687b336ee27c44f489ef2ebe5a64c359b0528be0dac4fd82e52f5a1ecc38c89ed2e12261432b867f37624714ad192a920660ef414691ab02de4d84a94915f2fa26ae4d06945b357a0914bba9a9cb6ef27cc25d81a936ee49a4c3489ecaf5b517cbd69b3713f15eb64f689fb09b2135c4f889e90f665c24bd69a772d7e484494b57ad93f627b46098b7918026d9c4f7924928be0b7c26884cf148a27c4d82975f09725eb464398751a4a47bccdd984b011e6974622998718464facc2196d71e0e4a1c7949a5aa3df517cd9b8def13f613646cf8d7522ca27a44f691ef1ac22de49c284d713de49249bb9b0513e25eb4929975f190e64f49c6938f2e9244749ce93a50f66195c4c287251c46380cce895c51a224944d8688b92232147cb179123327654a43ac99012d3a1f6ac3ac4b913de088cb38846b30ea593cafb9374ab8b35d46b08e032b8a346474e8d2d2e3260e49d79381224a49b49bf8e1b1c3a384c70a95191c0e1094af19930b63726744d19a772d7e20d481587b30b666c6c4569b330e321afc8359ac3140e26bc3d99b1b205e47ac2e9864f35fa6c5a7c2c5b11f093bbe77789e8a3631eec4fb88b32e4e158c8d851ef8f66261426c84d7325647bc914882f11fe59f4b5e87ed12f147be3d9992b252e144c3d9992b130a25cc8f79297120216c4d7e87f33651622e4fb89b9105e622aba3d75f13dd517ea2f89f713f62de44f489f1188a4974ba389ed281627e41d589ef0972468c6ba975f190e135c26c82231c46367c45987b3222230048408c4f232e516c4db89b1267620cc17882f32eb22294ae591472bee5d1446f8ea918263d54db399872ff64e1c02a8ed12c55465e4f489fb13ee517cba389ed13de27c48d1975f09ae1364d828c4516f21ecc4599111180242046278b911b3e388c1118c871aea502c4fc83ab0972465c392925d0ade5a54b2d86513006304cdb39257270e61d402a9ae901925e928d1c9fb13d227dcba384d923454e1e6af8b79270a4e1c8409a4d327a6dcccf7911d1a4a37c44fb8f5d274264449d28d69306e40c4b8c9971297262a49c5574793d227dc4f8856f28be27ecba384b913da22cca05872513f20eac4f7975f214e56ecb2e8833105e20c4d5f9ba0acbb2de49c28c45270e27c44fd945f2e8e27dc4f4856f13da1c94a0589f913de5d7c85381a92cba5a0c643993d271e56ec92d81b10972088cdf083ab225637c4d8287b3116635d46af8e03235a516c99982f105da427cb778d9f316a6f548ac8e23203230048409ad52e924474bd28d251eba5a1497e8d11234218d48d751ad93d227dc4f8856f0e4a56ec92d87b3116646b495193031f865a54a3f932d0c9614647b28f5f1ece554489d930f2e8a66347e686351fe63eb4d6190192fd24892bd2c46b073609acbd282871da25532853c223075612e44f890a7365e6034b4a82f32cb657dcc0196ef03fd5d1e4fb882713de517c4fb89fb13d227b4a0589f911661eccba390a12b7606c4e05945b2bcd42864f689e913ee61acba389ef044627eca2f940b13f20eac0ff816d02d242827b5c4492166493aaf3d5e705da427c191832b207a3daae05c9e913ee27c42b7872524b622ccb4a9849254642e4996864b10de3d7caa88f653586702add0d6953742192ccc6525796f227a4bfd92573229702ee05998c9ed74564a5e4f679ece3daaa2fc9f313f606a4a2f89eeae8f0334ba387b3310d43ee26c91a2ad0b380c4fc8df122565a12b91d98d1ddd5c264f687252e1154a64f781a12a5156064c295809ddf144ca315a1d93de1184d0e8eef009e5c8ad0ec9ef0296687487d55ab82de56aa7dacd251f6962a6c2198a8ae131a04b8457ad988a313a9bad37513dd3d564f58f5513dd44664f487250a3e22e488c5257b086495aaf5c5692bd56aa6ca8912b3551495e92b98469e7f544cb6e548d8afe5232be0d6992f823d14b4c85b32f823cfcbd657ed93ee3a74b8d8d611ad2482c8098d751afa4594bf694dd366e37baa6ed4dd2cb14ff64f78343068e4ff4a454e9d9aea4594a5c575193d227acaef968ab0f744acc3d58f5b33a5c6470193bd31ea65448b295a71bde5d42b08c6132c21697604784c334b965c65c889eb27d665c2a4fd37f2416527aaa3c5a72a8e6e3acefc2e133bd653eca789eab61b05c4d865853843a614aa46c5690c225232b19cf892c656f5eb879bd6a317088cafb81feb1273114d265b0593e26c14c499b3713ed624e4f489ed0e4a27d428f88b9223215bcc49918ab60b27c44fa89e913f222e44f687250a3e4464d82520b9aea4594905526f8e5649ba8c5c9f513da6a5c28f8989231552beba385a5295d448e4f6922936195f0681597c0b60b27d44f6851f0e4a6c148919228a23327a42b09118b61b6c344f65b25a7ca6c92c7ad3bd31e966768b2999cae3745949cf5037809e40dab42d6852e36357c4fb8d752d0a51e474e5617a37a2514b0b568b96f22e3cb455617ac2e46f2ca7c613329d664e4f98153043a12eccc9583193d2169cc188a06b26364c4bf8593b93ee35848b2993aa42320d4914504d93d6088c061904cad074e1c9c653ed96f24fb44f451a3904e5afaa6ecdf929ba) (ReplayFast.packedGroup 6 0x27ac2d388e1329e1ecc5bc9385171e577cbb89377182661e492989ef1c4634949c68e031aea5d7c25c9b3737c2321c4fb8d5f327a62cc2b7938f33de5f3488e8c452b7606a4d6a8c5b33a23d74b4593a1305a346c81893cd1ad24e9c6be93ab2702407c936937f1c3660e483198832a264684a9b96792729441e4f4945f13d6169c470994f16f24e145c795df2ee24ddc609987924a6388c692938d13f6441cae295bb148a06a4da789f1188a316c9c799ef24ba3194b45908d33a23ed49ce9699311e35847ae971b2f82321cc1690311ad266744f69709238a27a44f887252bd6195c4c2945f13d6401c4709b372ad6308c612951d34621ae4a0889af136a3aa4ab788ad23ca4bfaab5c9e928be27ac2d388e1329e401cab597c1190e623c6b089f12d32497462287b31c463494aef8b8f13f6380c5bc82df22ca6cdc6f793a727564e0480f926d26fe386cc1c9063277a41c460191a5130a1c9432b91c52bd63a8cc708d1131aa5b34b3490650cf6185c4d791f3306155ae4f889eb2db2574cab5948d2bd61cd43959126af8327c4b4c89eb0b16401c3d988e10b4e1c6439b97c12ae65114d90913f117a4b3ac47c9f1104e26e4c4790b72fce5234aec539d96f2517c5c789e913d6577cbb8987918ca27c492e8c4513de5a2c8468d251c0635d4baf9165366e4e746438def305a346c81893cd274e482cdc989ed2756502c9c08d61203e35a4a4f926ca4174e9c6928b7928be2e3c4f489eb2bbe5dc4609987918ca27c492e8c4513de5a2c846975f190e60b481891651aea169c470994f1c06482c4f8925d188a27a4a2f89eb0b4e2384ca795df171e380c5bc88b32816623c6019219310660e49d79381203e49b49bf8e1b2db2574cab59451291a1cd439d926ea41735846b4920b26ca60e460193af0e4a4e04af590daab8b441c4fd82df28be27a44f589fb13e25714c2389ed220e5a64b8491c50cae1c944c290070b4e2384ca789ef336e6f1cbfb84a32546504495885692d926b347f5900d1fe620d44a68953226e55bc2e984b9319a663c7749bd6b08f27a44f895c52d32517c4f587b311c227ecb80883513da56068d291c52b0157164f8925d220e1ecca2f89eb11c227a42d38b79270a2e3caef977126ee61e492989ef1c4627ecbaf84b905be4594d9b8c87327a5834d979269378e3ba462295c51ac227b4600898531761c9432b9ab5308e15a495896c92ff668c48068f5d1d3a2de49c2945f171e27a44f595df2ee24ddc609937b30f2494c4f7975f190e64f46b099872ff63d746ba938d271e67bc88e939d1a4a27ec70199f3206235a4bf693651b3e674c62d55c593d2502c4f6560d96f24e14a2f8b8f13d227acaef977126ee61e4929938d13de5d7c643993d271e67bcd9b8def22ca35d47118d2513f66c1426c98b32c1a367c6b08d11223a4e749d295c52ff63114d54cc01308d441e4f489f7281627b29b2cc1313de35d4baf8d7d190e418c838901326ca441cca89aa9275e37bcac758b389b240a2b9cc3bd09720b7cb9c98b2a8bf517cbd69b772b4e27e2bfbdbc72d296ddebd6945f13f627bcdbb97f7222a367cdbb8c8713e227bc5bc93851826492411197ad28be27ecd8289e924ba27b460097090e4a6d9cdf695bb035206cc0d89b6b35aa44d4ddd97491ac24474a609699238a3d141de816f2faa6fd402a964d202a4364d8b5bf5877a5a6446c95bb0f666d7cdfa4f4593d227c4b849115360a27eca2f97ad36ee367c92e8c1316f23004db39bed13de4e149249b6b35aa27b439295bb226a358464381a937765d2488e94c12d324714af581b10366195c4c287b304463d14b38805521ce4894afb96ef22f63f9cb8a8835285e4d8495686b735193d164f489f113da1c944fd9bed2b7644d46b089ef16f24e14609924924ba6dacdbb9ad51eba34947119709222a6c14a2f97ad1b3e3004db38c8703526eecba4911d29825a648e28c5b188a57ac0d987b304460b7cd9b8f4502da57dc9f28ff336be6b327a2cea31e8a6b347f3945b009e671abfbc9f32fee3b840d49b2507860324d585bf5ae1247144f687252bd6195c4c2905d356a4ac4d668feb2d921df44b490a29e8b47143d98f45106a50bcb669a311a226fd4c908d69305a6384c7a4ea393d244d4d828ea33112438cb3c4fe7a38a26147f3922922ea25d480a9b1ca98306a462d8c45036206cc64389ef0446380c25c82df22ca6cdca608def33564bf471183bd08c205bcb9c9be921666f9cd0e9bdf244a5bbc2508445009e61bc86b97f31e0a696acd5c2df097206c40d989ef044659c42358055073609ac87395f7335645ec76482c6a5fb35d46b08d251eba5fb497e961920616fb64f489f136ee27bcbd6945f13f627b432b89850e4a088c25c82df366e6cbc7749269378e5bbcc5d9ab525626fb40ff5115b6ee27bc11197ad28be27ec0669115360a27eca2f97ad13de651411189f113d255643d99b772d3227b4b8491c5130a195c76b95bb2bd63a6c0b6804f2fa245ec9b09603255a19ecdf54e9b836648949f28e9ab28b033417284b907266514774828f05125784d5e922533be0becc92511593e65fdc88a81a902da6c9276bc9ed0cae556417299b7378e3b5c251969528224ac4df6c17137d96fae35b86af37d56dde4f889ef2f5a517c4fd89e92ebe1eccdbb96bf106e)))) (q (q (ReplayFast.packedGroup 6 0x27cca2f89eb13f627a42d381a911c21eccc1a89e913f64e0c4f989ef13e24ae4baf81a930a63e043d9945f13d623842d3902913ee35844f4945f13d6169c4fd9383257227bc4f8975f380e1ecc4708b79270a577c5c7977126ee4e34af98c1327da423ccf78d2513e606a410e9a3d30a6664c64384bb18ba367c7968d11302a49a4b068c7336fe1c1cc1198892912643c74e97192a3d49a64f7821d02a649a4d979b252fa657dc758903929f65d8c4f6583593f20eacc1a97cd316627da7c0c4d91f014ae695c89f9270627eca2f89eb11ba27a42d396e313ee1eccb4f56e393e606a42d396e32f894ae64f4945f13d627ec95c84d92d7e69dc41a958113d94ae64fd938313e606a44f7821d02a612ec95c89f113d25a2c7c0986b13ee49a492089ecad174e0c4f989fb035227a4a2f89eb097640f44fb92692d1649044f6568ba8be4e0c62e8c1313d227acaef89fb13de27c481e89f7188a5a2c64389f31dc20eac6f783c3078a35846cf8b79270a2e3cbb89377271a57cc9f6908f2f3267bc69281a9043a54cc0a984bb2572664c2d38e0313da3004a848f5d3306647c8b293a530425abc17490952da6459cbe995f71d6234448bd98811df269e48e98f4d231252e2c10c9ed130a27c44f4970913f64e0c4f7945f13d640f44fb89f31dc20f0c1e283ab097606a493487b302a6087495c85a7360a6084cdb9635093a5564b7b8ecf1e16511cd9295f71d623aac10390391e0653ec22d84691eee25d450282170cf60dd48349b532d764b6a7c0c1a91f020be417b83612fa53e067c089f7137206a425d9335301a3ba4a1283c32e1d3e060d484bb1dc23e0493482e5078a0f0cb1a970fae1e5562bccc9fb2706701aa44d48913d95566aac979913da6a644c28657356a1464bd95383a7066c14c8b8f3f13f60ef44f789ed13d2517c4f585a7050a12e413595ab13ee0b7c8b49be92ece27e4a2d84a12b7627c44c298bb20ba405c39285612e7205bc92798591fda014c22291c511c24ff4d5a9599237a4a3c8f655aba7066c14c8b8f3f13da27a4ad5940b13f14e0e9c19379366e27e29bccb79270a27a4a2f89eb2bbe2e3cbb8937718024de4ad388dd0b4e27b42c59383322e6c1479f925f271a27ec701898513e24974b4c8725348a195c643993d271e59c46cf903d1ac2472cadd81a935aa57ac6228c5b2e925d44c16995f335a546490d991d333a5c648b2901327564e0480f926d273e60e4d9b8deea3974e0cd9b967113d227c4ad389ed28be4e0cc8b91cb13f545968b2906ea4375c2490d8d11352e5b32a8cc9eb1c263854a8c95d312ae46f4947d0c7251d472eb849699238a195c392898513d623742d3858b09720b7c8e596352dba5fdcd669ab5256220d4cc791c10ba64a3c89b90c71fd559c64f79b051e7e27ec9c199172ce2589cc0255a793d227ecc8b938305be569c4fc9b051e7e27b44f887250cae5b746228b79270a517c4f595df171e5dc49bb9747190e6dccc49993d2816358492e8def1e6645946ba967124be380c4f79aa92c4e5fec60098052e9268ec4fd84b913de61646098c4504d60b7c4f4945f13d6577c5c78b79305a67ccba88c23184a5b5c62d819d0352456cc139821230168ee6cf9a3b32be4e94cd68e9d11c25c64ca793aeadbb27c42b495eb2b765fda9d7d8392ba64eba799d45f13d6169c4f453afa75e3ccaa5cd95f335a52e4b8c9013323e64746be96dd32a24ebc9c0987b203d4e0e4fb945f13d627a42d388b327061eccc4f538393da27dc4f7938313f627a479f9729360a491c1d5940b13f1645e4fd84d7322d547ea8f991d302a51e4cce99f6a8f3169ca3c8d611166619ac8bd9172d8a6cdc4fc56c593d2517c4f589fb09b2169cb6296d934ee20d4ac089ecb3ef380c8b29b3733ee37bc8099650adb327a4a2f89eb13f613642d388e130ce22f445696d91166358445c8d1113de367cc8b8b79270a577c5c7977126ee4e347018d7522ca6cdc4f88c451bde4974baf9a4d355267fc64393912bfe5fec78056d993d6384c70a96d92d6e54644ab9a3531453c06a3c9a3b1d3a4e94b8c9650b22f27ec26c9382b0f749b49cf987b322d4e0ea2f89eb13d2169c4fb88b330cd5ca64fd945f13d627a44709728aca360e4b289383273e3c02923c46b071e09ac25c92472f9e11ac141958532ea3c6a79fcf3f225a27ec88383bd360a12e4bb39169358e5ce4add945b1fda27a44fc905d13e2517c4f588e10b4e653c4fd9b0513da405c39298bb23da1584d9c5be985be6fa279fc9fb09ae441a896c9f728be27ac4f4912d220e27bc4fb9b0513d227b49f3940b13f144b62d388b330cd69e66be9a792e3260e48969381203e49b49cf9917321e3cfca8659179c3a645a9c1ce1b27054e7e70d9916b2bf346ccaf53819c464e02cfbd9f7273d4de69bc9252b64b6c944fd508faee2423aaf5d5eb13e1614ec2989f2b04360844fd58f3b1e627c2b81c9872e0567be9c799eea20f27bc4fd910713f227c489590fb30f256ec0d981b1366e27ec1d589e928be27ac2d388e1329e1eccd8289f71166621cc3588270ade12e41769733267657dcb87945b21723e5cc2486f710d26582c3cd45f13d227ac883912b21f627ec4fc83ab11c2169cbe650fb93d227e44fd90fb366e27da895d10713e249744fd89f9075644ac6f889e928be) (q (ReplayFast.packedGroup 5 0x455c0d489f313da44d4d3884d713d227ac2d388e1329e27e4d3889853176516cdf45443b176510cb4e9b86a7f727c44fc865713d21c94a2f898511f262ec3d993fb2945455ed3884d7226a0b7c8ab58bba8be27e447c89f10cae27a4c5d9ab5256215a49fc513593da27c44fc865728be27a43929a7113de05bc26b89f7116615bc89a89b92b764754aa396d11eca3e1cc19516b89ae05bc4f9916b043a12fcc9380c9260241cab91c9e9116620bcb91900ab4e369c44f852299166209c4505a71a8be27a4d389229340e1afcb4c89ef0f6627b433f957f24aa6dd47c2913330bd681e4f99a0713f269c491489fb13d25a4cc3597c513ed681ea2f9a71340e27b2be2c1a92f8948a6d38975f13dd4c060d980c303fd5a764f6969d218e14649804eef8b623bba9fdc9f90cae2614a2f89a113d21c94c5d92b10ad215849fd92292d3a431cc4e5a71b4e26cdc4f6945f0f666a3c4fc50b5a8be42d4de45a7193d227b4a2f9a7113e655fca3185ad0b6244ccc2fd85f28bd5bee4fd80c901865becb54945b1f865a54b199302a8c727dc4f69a7113e6517cabf89e911661ecc777900b113a27a44fb88b313da518c9b09a7113e627ecd5789ef28a2088cc459b0509b2033417683932e064134141971735d25becd73918aae07517c4fb957f13d222cc777900b0ade1c947b296d12e0626843d99763114e241489988df31a6410c881973531e640244d88feb370652f43bd918d236e204cdc45a7193da69c4c4589e913ee22cc3d98eef28be508cc95965f226619ecd1c5a71a8be27a42d685b1134244ccd385aaf93da5144c4589e913ee22cc2b7945f0b4e42d477796d10bea17b42f989fb355e27ccabf993320165c04cc691332e4e2284c649a3f291e453432f996726496abea1188a1106220bc8999229355d622e4fb970313d21c942b7945f13f223e44dc89850cae622c95894310b5a16c44d09ad8a86327e44c2945f11f227a44fb88b32da23d94a189833133e3e244bb97630cf646c2d1fc9e90b4e68fade4c9f9137260caa28c9f713da27a439289eb0b4e22cca28856f2da2185430b8eef216a5c0ca2f9bc913da27dc4f589e91166169c39294512bba508cc335bc993e655fcc999bc920166634899972731923facb0b86510cbe4ba435698e52d2957764fc89b928be23e44f487252bba60cc2d090b4b31b517cabf89e91166663477796feb4736abca2f510393d227dc459856f10624c0c7e189e90e4a15bc36191030ca21bdc370510393d222cc2d6910334715c0626c9701330a5b82d74c1b103666ba2cb3d5bb32cd517e4fd945f077a4e0cdc250b593d21c9485a545fa706) (ReplayFast.packedGroup 4 0x27b42d388b323765d7c4139b0534e269ec85a98b1b4e262c4d82522993f627a44fb9a71360a135c4f7816f245227cc81e9b0313f2502c4f6503da45227cc81e89ef044669c40b784d713d227c44fb856f2ebe517c3c189ed0e4a2684459882711b250543d9880330e26894c7995bb31866e3c4515229835240f44f7822334e205bc26b975f13ee27a4dc788d9245227dcbaf89e930d662e281ec9fb13d25d7c4fb8827360a69c44f589ef207a4f9ca2f975f0f0669c426b89ef13d627a44f889f70ade27e44dc88f913da502c392920d0cae2614aee9a2d220a27ccadd91d525621604308954b118e22fca578703126a3f74c3b5105aebe27a488290b89ddf27a44598eeeaebf27ecd389b0513e227bcbaf84d702de4fecbe68223260252c40d89bd2a96327bc4f8975f2f9a69c426b93fb13da52c48b59b0913d269c40b784d72a8e27c44f4872513ee22cc2b78f65218a517cabf97232df545aed3889f113de5d7c8b597cdb4e227bc26b93fb07666c14be681b303623daabe6d3fb34e2135c1d989eb13d2169c47097cca7f769c44f889ef09ae27e44f6816f27f62614ca79135044627a439291572b7606a44f995eb2886516cdf45443a8be27e447c89f10cae27a4392944334e14fee4f69157226a69c40d489f309ae4feca2d9be8b29f))) (q (ReplayFast.packedGroup 3 0x119422088f913da5c24ab08725202e55fcb7f90c72cea5c9c3c098bb379a6074c0382df28b6511c1a592eea90f27b428c94869dc348a477089f2a89f513c1de9a70a89f27e4a2789f313e227b4a2f89852ebe23643c187b31342428cdaf98baa89f69c4a2f975f289e46dca0b50c793d6431cb084eefb4e23bbc26b89fa9ddf27ecd388eef02de27ba777da711dde5d7cd8289e931621ef4146829105164894c43954713dd3bbed388eef02de27ba777c9f113f227b477789e90ade46eca0589f30e4a48a4d38945f043e4834add93f1301652ac98080c9236612fc82a51bb93f669c48dd816f13dd46ee4f489eb13e2) (q (ReplayFast.packedGroup 2 0x27ead82c9fb360a69c4a2783b313de05bc9149b0b05220a2c912998ab6176c14d859a70a89f69c41de9b052452513cbaf89e913e23b84d38828513f227bc0b7846504461104dc389ed2ac21c9480b948736be62eabafd75f13d227c47709699360a69c4a27828513f23bbc914945f13d623742d389ef02de) (ReplayFast.packedGroup 0 0x27c4d38978d13dd69c6d389b0509ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404080008008000000040000000000000000080008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404080008008000000040000000000000000080008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404080008008000000040000000000000000080008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 103, 174, 207, 219, 235, 242, 250] 0x404080008008000000040000000000000000080008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
