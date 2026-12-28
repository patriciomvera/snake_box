import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba1742d84d) (leaf 0x139842))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb5563234)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfbdf03de)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c4f897)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846e8d1)) (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf4de2258)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdbdb035e)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f899) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcd593242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x101dfc260)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021c434851) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11562326a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021842c821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0x12689c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xba1542681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeedd63aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10413f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x17626c4581b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11462126a)) (leaf 0x1181d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x10aa13) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc05792f0)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121ed)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10e615266)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728e3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xc217c2b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023f478881)) (.fork (leaf 0x19e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12c828)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x117195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x116e2626c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd619c31843) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11161b268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x112a23)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeb5cf252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11e635270)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0xc21742a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x1962ac45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1328b4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10a163) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfcdf225c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x144858))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da394568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be17c2b84f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbf57723a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x85)) (.fork (leaf 0x13e23c4580f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf5de4258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f891) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x10de14266)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1025fd3f8)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe75c7250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xc217c2d84f) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c53867)) (.fork (leaf 0x107169) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x107145) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10616d) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12b8a6)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c436851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2ec568ab)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce39471863)) (.fork (leaf 0x1021842e859) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc678af)) (.fork (leaf 0x103175) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x134838)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x110197) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc738e3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2d857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf3de0258)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121812)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe61ac31843) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5788f)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x123896)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x106605262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a8a4)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb4561234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f637270)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5d64234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10760740c)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x101163) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc658523e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11361f26a)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023846e8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x5)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf55e3258)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xea1cc2a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdc5b124a)) (leaf 0x1171bd))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1025fd260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc638a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xc217c2d857) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18620c21803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x115623444)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x10218428821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x105145) (leaf 0xdedb624c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110619268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10216d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb1d5c2b6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x108a0f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1622bc568ab)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x114621440)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf75e725a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615428)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1541a815)) (.fork (leaf 0x10d197) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8dd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x126645274))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e478881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12c8a8)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbe15c27847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61b43582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11762726c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd619c31823) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b434)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x123816)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11a804)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11ee36270)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xc21742681d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb6d66234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xee5d53a8)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce1a433863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf23e2)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2043e)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 28 4 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12d82a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10de14426)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x102dfe260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xc217c2b84f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2444788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61bc3686b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x10f195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1368bc)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe61ac33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x109145) (leaf 0xdf5b736c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeadce252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11de34270)) (leaf 0x3b83f0700dd1b43304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 31 3 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2344580d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf05d9256)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c436831) (leaf 0x13d673282))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2644a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf85e925a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x108175) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1348b8)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb0d5a2b2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf45e1258)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121892)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1308b0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe61ac31823) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfbdf025c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e634c59873)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c436)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a473869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xecdd2254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4d62234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11fe38270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x239c4a543e38f260f4a1efc8eb0d6a244a1edc86713da21aa1ecc6530b690f5e2f486a50c7618ca1eac931090a06ba130cd7b04c235f21e9c6650cc608820e5c1cb04410f0631589cb0c590efe3ac875b12950ef649b874b13c21d221ddc6e111b220fa1dcc5ff0c160ae21dbc6af0d110ea63c98220874f24dc194899d06490ca61948936874b197c49f42e58b8e24ea12cc25912650b7e17282df043d0ba617782e88743237c461439f9262175c315439d83c609621cbc5e7070906be0d78930872b002445788eb12250e463a689df0ea10e3e419883504410e363ae875704790e2e477893e870f1ecc1c343898fd21f8c4a543878f6a08f2174c2e9043d0e162eb88350b690e0e4988635139218ba1c0c10d021e08ba1bfc6df10ee21021bec22d130a08a21bdc74f126d0de61978335045d0dde6cd8daa851b0a346064375851a302a1b5c28d18110da61468c0686cf0a3460240f381e62c921b2c0f316450d8e0798b2086c303cc58f435f81e62c72137c26f162d0d761378b1486b709bc589435984de2c421a1c26f161d09c61388af8867f09c457b431d84e22bd218dc27115e50c1e1388af085cf0a7454a42dd853a2a4a16dc29d15210b6614e8a8e85af05645394297852e298a16ac29714c10a6614c8a54854b0a64529428b948a0a941458a3685a70a9451942d1924a1722167c9290ad10b364928552855f248c15742c38dca24ea15ec92d013a108c07f42b9926218d44de863285530dc410f42a78ba218ca151c93708fa0b2c190429b8b4a169c4a54295983e3084149c6f7059a24da146cc010002300a0d5c1ab126109f649680ff003e0412138caed048e2bba137cb0b161a05362ee814d126109ae57d898115f905e65938b2902df05bc0bc892f0bda24c2079cb1904a22c6a073cac101ce2b0a005c00b15a62b04561826b00160a3c14e8ad301e62a1454a8aa700162b545588aba84d72a644bc8a9a81e72b0c5608a7b12e229f2005c2a701e60a7454b828f15120a6c53c829714d209c4137827d051a0a4c135800b1b52369c4fc400b8016281a135c26b14290a4e1498a1e851b0a34516427d84fa28f2137c26f149909c614a8a5a81e70a741478159052e0a645558aad15322a6c54a8a85150e29ec53e8a7514c62954079828b04e228d451b8a31144a056c51140f3948a28fc52080f305450a9e5588abe854b0a94510824114450a961388a2485471644496429d9516092c546428f82b20a6c53b4159853a0a8c147828b04e2291c5248a41146a28dc5188a2502b2288a151c29914ad0a7614b8a6485370a6c14c829514b10a6e14b8a668533293c0018a50852f29741218a5e852b09bc1478a4a84df09f41378a3a84fb0a3413e8a2a851b0a4c1468a1c85270a4c14a8da71b4a27da14ac00b14090a4e1358a12851f09bc1458a3884df09f41378a2884fb0a3413e8a1a851b0a341478da51b4627d2147c00b14050a361358a10851709bc1388a2684df09f41378a1884fb09f41458da31b4227ca145c00b140109f61358a0e84e309bc50b827104fa367c6ce89ee84fb002c4fe427184d6282a137c26f04e236846cf89f084e3002c4ff426f941a09ae4938a088017248c4fd4009801226d40054269801226cc0054261801226c4005425f801226bc0054255801226ac00540078012265c0054005800a256c0034251800a2564003424b800a255c0034003800a255400340018002254c00142478002254400142438002253c001424180022534001423d925224944a3422f924e248c4a24221924a24a44a1421f9246249c4a0421d921e002a10bc9090015082e47f800a841323f40054207903a002a101c705000d080637e800683ff1bec00341fd8d96000a0fdc6bf001507e62f2800683ef178c00341f58bc2001a0f9c579000d07c62ba800683a315c400341cd8ade001a0e5c549000507262a380028387150c00141b58a7e000a0d6c53d000d065629d8006830b14e400341838a6e001a0c0c535000d05fe298800682ef1414001415f8a06000a0aec5010005056e27e800282b313ec0014157800e13e40024155800e13dc0024153800e13d40024151800e13cc002414f800e13c40024147800e13bc002413f800613b4000412f800613ac000412d800613a4000412b8006139c00041298006139400041278006138c00041258012138400541238012137c005411f89b2002208ec4c30011044626080088213123400440f9885e0022078c42d001103b6215800881d70b7400240e985b60012065c2d7000902c616a8004815f0b4c00240ad85a20012055c2cf000902a614e8000814f0a6c00040a585320002051c29700010286149800081230a2c004408b82ba0012044c15b0009021e0ac80048107055c002408182aa001203dc153000901de0a8800480eb04bc0004073825a0002038c129000101be093800080db02c4002406b815e0012034c0ad0009019e055800480cb02a40024063814e0012030c0a50009017e051800480970284002403780ea0012016c073000900ae0388004805301bc002402780da0012012c06b0009008e03480048043019c002401f80ca001200ec0630009006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d00460028017000d003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x41a1ebc3d71261165634489328167092c05945938c5e24c22c8c6351261163e31889308b1b188c497458b80021b322bcc841127515de002870a8aeb1d2449b45738d1624ca2b8c687126515be3cf8938872b20341ca429f80020a7a167c09f059d15b63d089388ad31cec49a4391872224da2b3c753126d15963a589368ac31d3449b4435848e04c212ac2550869124e121807881af035c49540e181c224aa06cc0d91255036e06d892a81bf037c495430b861624d2017c241005d0c26184893482c309440b0425f84be124a0c8c191125d157e0c5892e830f061c497455d831a24ba0c7c18f125d1186230893c8523091c2da4007800e0a42191c323126d0c4e189893486230c4449a430d861a24d22abc8431275154e422893a8aa31884497454b8e6624d22a4c8471275151e39a893484d309a4486432b865624da190c321126d1516462893e8a87232449f4541918224fa29fc68d126514f641e893a8a77232c49f4539918e24fa29bc8c3127d0406080892c81ff03fc49645358b3224b2289c2430a9913fe2ce892c863b164c49642db8b2e24b214cc6891265010e34289328083010c02089350a2624ba05ec31d017a2b845718ad915ae2ac4495811515822b1c55a82991532031454d40bd85b62b0427f892b15622ad414c8a99017a2a6a0c4c189125d14ce17982fb043d14c649f88f10cbe1282063c0c9018e087a0d5c93102ea05140d5452f925a09fc02880fe8a5b2d743208b5e87770eec49d4105820a24b2283c2410e22149c28342a7926218e4153451592620e0c0fa863d04791416016822e8a0724f44d2846089cb139452142db85b62b2a248c4911ae114062488d6e89ff0b6c566417982f229ba268c4d114fd13f60b58171055113ee49a803d006e0c3227cc09d04fe088a27bc62d126113d649c83ff080624d4279c6e10f4513c663a833718ed13be5d68677175d13b666287b7198d13ae49a830b01620c32274c64503be08f4002822e89cf2f9c13d8be4890f2ee45dd8bad175e2e844ca8b98868f31d43af8c76864f1ef44a5430f8d5e1a12172c5830d090b7e24388b5126d0b7649a831312be0c3a16bc0590a5a24b20d9c1b312610a7649580e112be0372147c23104550a16286873484f709ec14782850d6624c2147c6b7125909ee13d893284e324c42ed843c84df24bc09d8267031109ae193893682b30904283413b82760b9449740f38f021df411040e798ea0d1c63b40e58fce1fac49a82df08b9002e13584e701e609bc14b8b0904e20b7416b800b02b20a3c14e8ae915ae2bac54c8ab101ca2a6456b8a6b019a24aa072ca73150e039c54d8a9915b22b5c53d8a7d01ca163449640e7952a2a0c5498aa91576039c56742d785ae2a8c5588ab885bb2ac416e8abb15a2002c57544e782e62cca135cb47168a139c59a826b166d139e14b8b0506ba0d9419fc17316610a5e19f84e705b62b4414b82dd1579139e57382db15962b045618ae515b225f456b42db852e2ac455c429985162a7a14bc28b05ae2a92145c2db09ce13a414b829909ca0a2a274c17914e1139e2688a8089cb139c272892d147e14b452044e7926e139c272892d148214ac51f44e79262290402e8a3e89cb28fc02c8a4089c72fcc0038bf489c330b40028c2e89bf30ec26f8c3b05da30f226fc93509be30ec17c8c3c89bf24dc3898c3c89bb13744968cf7084e33d226eccf507d233da26dc4db1276353c4508d4c89b724d426d893b1a9a228c6a744db925e35342378d4e892324ec6b684911ad513666c582691b190b9e6c980091b290b7616b8aa905ce13441478a8485af0b7426c817905ad13662688a8282f329ac495808d14d905ce5938173164e05e449985f3165105ce4978b2902e624f2127cbad049e2eba268ca7b013e29f2266cc6f1906321463a8c7718d2269c62f44c7927e1dfc24644c58ba218c2261c7f30fe2252a1aac3550ebe24d20d6c9310c5e07d40d6823c898324ec42189dd108912fe3cd893886af07844a441f5926210f40fa862e869b0d5c1a6822e894b12e425284a980f6129e04b822e894b050c22744a3998a331c3e18938894324fc46089e511910aa61b682a8893f124449d449d8d5e164a1d3c93706f208bc02683a6815f0eac05783b089371874497449787fe24d224ac053064105be0b785f31265124646e84a5127d123e0f281e7043d123646c88271195122623184671291120e4978169090324bc09c81b9031d11e61198139042911de0f3807880b708cc0f281350429016602d8059126111ce3b78775047911a649c86e10fce1dfc46c845a83a324b42cb81d10b2511761bc830c88b71e7449c4451907e24ea227c233045501ee111822900f6112e11a822e888f34d443d8d36887f1f043e2823c841f083c4b38212887b18ac4984433900220344a5405b80b614bc49b43a98f2a0ea2218c715044100c6018892a885f35cc25d8d74885b18cc4dc8630885724cc356865f0d15109635786888363260c0d8441790fa22044a54325864a24da20acb6316f1104e5d68239175d103e40787e0820f041c496440d926617a4347440b8f4624e2204c5ef080b16f42da43fd9aba097c6af4103925a25b408143fb993232b21fccd0104aa340a1fbcd7707ed09861308d8087ef09846bf43f590ea21cc4a543e99032109449b43e791d6)) (q (ReplayFast.packedGroup 6 0x11c01746ef914224ea376c2c7053d0f061e089308dcf209c2a2433d867a08ba372c639047918ee31d8592839f2d740e78b5e8dc714b41bbcb4b06cd0a2e558828a82f30ddc02081788dbb31fc36ccc5318d119265ae864916bd1b3e5ae81c116bd1b3666283d1198d1b2e68e8d2a8d9324b404e80fe8d8f2d743228b5e8d8b2e145c6443f998a10fc66341f1881607c422d46c38da6162a360c09301651afe5ae864316bd1af6674861b19d51aee294892c8d6f2b6456b811b024208ba359c29104411a9e65e8cd08d47303c1618c108d430154314469f82c208ba34dcb8d17411a4628682208d1f11440fc85488a17142c0ac468d89fe270416d41838a8e060c2b4468b8972052c27c46898ed61da44a540bf817e030410f42c3858624e2343c93508d600fc1854683844e260c1144681844219c40ac4677925e13ac310855e8ceb17e40b680428ae7010c4e685728ce708cc0a081b08ce317dc2fa82208cdf05ac10f466d813e027418e466b9276252c1fa88990aad185649888ad0c7e164a308c6150c2213020d6c5750ac207fc0d646698be217bc110466792620e0c31f863b07cd19862868158889f0dc405f844e8cbb04dc0b184348cb708d404b82268cb324ec47286e10af11946414882b0441193e36a858a8c5f20a43174635843e123c098455b90ee21e411e42438ab6090a319c92f037a00f40c541b1845625cc11641af926206c40d7463185d6030430e462f8dae1312316c27305022522315c6a70d2a1652314c0330182059c01746279256099c03f80d88c4b09ec13b80428c471a9c34985728c4306e40de822e889f026c03f844e8c3f24bc13381370311187601a817b005d186e3fa893885fb0bf417f821e8c3320bc41882208bff20bc377858a8be71fac49c45ed99a632e464d8ca48bcf24e43f3845a8bcb24cc2f486970a7d178e49985f70b0e010a2e5cca1197516766508cb48b3731ec6484599852a31922cbcc4f18c9138e6278c6a89bf138c26f458997662f122accbb31795155626a8b9c89d32e245ce44e797122e8a1afc35f16f105ce0b98b5489cb2cec5aa44e182e62d3a1b3cb3b169d0d6616a84e718f90b5614a84e118cd0a5614a82d506b20d9c60b4295852a314216ac4db05aa16745ee44db89b2166c5e344d989ae16645da44d789aa165c5cf44d589aa13945c544d586be136c5bd435f86860d7c5b2434382e60d0c5a844d1818617dc05d8589061e24b20b9c30702e62cf225ec64303ae13a2248c9330bee1abc2bf868487b317d441582470bae16fc1ec4409848e20c4331840889171af42ac445591f2172a214c9030aa90ade21482b6856b122c22a42b389160ad2158c4bd05650a2626b8288854b1354158428b85162b1c15284d915bd0c1e145830709a22b221fec3fd0921167e2cf84908bc334cc6a045df9a6235022eecd331a7d176e6988d3e8bb3345c69345d59a2e34922e9cce506d5173e6618cd68b9b330466b45c9998633522e3ccc119a9170e64c8cae8b7331c464345b798e6321a2dacc73191116ce1b18c5a851b2f4414645b197a60a322d7cbab1779169e5d48bbc8b4b2eac5df436597022e52005c00b16e10d760058b6e85170d741458aa086bb2a7455b42e79b060b9a19fcd831b0d02f605e8b5885a702f45ab400b817a002c5ad429785a62cfa05ec5a5067e0d941ae80bd052e2c1a2d2c2d3168516861698b4085cf361417342619af20982248cd69092114066b3850087fb352c1fe459f9a920ff21bacd4706e913766a2837486d733cc1b5436999e20da21fcccef07f2137467d43f987f2341a273cc6309c30a546264363983a0d8a1b0cc1b06c10d6e60c835a89bf30541ac429586ce137c2708c13052a308a270c4e11861137e26f8c3e851b2f8c146431b97c20c6a16ccbdf05b1138e5ed82d486cf16741b384e317b2139c5f444e389c62fda2cecbc30b372ec42cccb9b0b2f2e1c272cb7709b72d841afcb4d068705cc59c430795ba0a920b9c4d902e60d7c1a18aff15b60c1a0b9c1731655136656284d1953a2aca0bcca3102f10dde517817885cf0ddc17384d91b210b9e1738d9886ef0ddc26884d91b1d13461738d9687fb0ff46ad84db1aa50ff61fe8d6286eb0dd46ac84db1aa10dd61fe8d6086d70dac26e8cfe86d70fe4685436986d2137467e436987f234221b1c36306d20a54615436989c230e21b1c4df188d0d861b08363052a30a21b1c4e1186d0d8626f8c4486b70d6c1b08295184d0d862708c3486b7137c621435986b20d6c14a8c2486b71384619435989be3102146c28d06b2139c5f8435989c62ffa18dc3750636139c5f7431b89c62ff216cc36b05b2139c5f642d989c62fea16ac36905aa139c5f542d589c62fe2169c2d306c602f4581835a85a705cc59742a5854a0d841ac831b16010a960b98b2c82f30b64268817905aa0a9416984e48a9f0104495454d905a24ea27acd5505be355a213cceb080233a21f4c3e9084e24b2098c24702ea05140984327998a331c2518326898b000438c86f10d99123649c88d909e9090e121854f0a9911de498863909890b9649986af05c901e612180b5013201e2202c2470809113e121847687bf123449f439d8282113a004c00907bd0a1e13d8286872f24cc12e839c870b091c1c2418d848e0e5a0c5c92f031625fc0c641038206) (q (ReplayFast.packedGroup 6 0xc82192c5250a460c9235cc9310d7209c2396c93b11b2156c399876b0b821cb23b9c77f11b21d3a2d7c4d3127916962d785a5175a2ebc5d289951731003e3f3877f0fc10036006800f05520b1420d83aa8e9f24fc29b89d70a751d3606185d9818a15c22eacc7518ee13c43b9893486d70dac2ec435b86d6175216cc2d906b50b4e1698b6a8d4702f45b645d98e9a17621fcc74d1a450d8e1fc8cc919bd0d861b086a306c6317239ac36118b11ba61b08c5687f30fe43a7436999c60da2136c26d12551b4637486d08e671cd449d47298e6624ea029c0b700a5143e495850d0a1e1ca449746c38e1a1b0a170c41b05c20fca373c6e7127d1ce639c893e8c47188c49945ff8f1e17fa315c62b1265187649f88d9104e230a177c2ef0c390dfe1bf893a8957127c255478985e61eba0b3c05102cd1df63b2834d0eda16823aec7930eb916ee28687888adb15b449c45738ae624ca148c6530b7617bc148462f8efa18ba166c08d05990ab6161892305590aae16189230555139626f84e48f9b23bc29d47c391be14e23ddc4390f7310ec10f47b78cae14da3dac8d9127d1ece37089348f6324fc3bd88ef0dcd1ebe21c86ec8f5b33841b447ab8a5210f20d6c527035914ae3bd893e86fb09e41be40c5818a24aa083c92d020a25840834427884e17520b3c0b702ce1be2108c34306be10543678b4880bb0174295893080c3012c0308210853b24ac042829c855f0b0c15747a3999a01b63a78cdd07f1019e033806d04210196032806904211b9631e86e48d83006400b801108961b02397c019002e1adc49545e19276346468e8d2f0bc213d413086fd07ee140439784dc8f432384134434598ea0d1463b46d18ca21b442c543518dae162a1a0cc7718ea0d041a8879f926e0d1c49a435598ea269c63b434586aa0d1449b471392660a642b8827b13aa08a2218c7170861158649b880f0a52158217cc92d101e0c7208ac11512550bb617c82ed126e1c4c49a479d81d208ba3cdcba1176d0c1e4958ab1060d133626687068d830e04360444b8466112a3ccc93b0b8211423cbc93705c60a8a3c8c93704d6266c192478d91de0f7a3c4c5eb0a0d1e0e09b819284bb09b412e83b7876e24ca0eec029005a035a0ecc1d903ba252205ac0b5016e087a203c407129113ee27584fb045d1e063a68d208ef324bc0b581888d331a6444d82688b0b161c2c282208bcf02342f3477781fe25d408047699266161c09581270ed224ca3b3c76712750f5649b8931009e1214192803707a91dbe02681028ed724ec46c88270ecd0236046892a831324bc23581888ed31a5c33485708ecf15e44e285488ec7000c1e5822e831300fc0c4445d926a0b8c22e4761826a08cc107475f8bd224ba01dc03b01bd1bce379858a8ebb20bc3ad422b845625b4113475b8e2a193a3acc16f08c115a613d86ab0ad11d5e2f483b683fb07f44994569813a088a0fec6ab0bc9025604a827d015e08ba0e5c15f03fa072a101cc5f126e31fc64083471896165a0c1c5690306080c11e475391e2150204ac92d021a025408246a981b2019406d463b92621aa431d475196ba2d7c0eb81df045d1af6211809d075502060c480810abd0b5e29482da81d703ac117405d80ba0b5c49b430785160c1c2c08ac08ba715fc2f885230cc10c2649a830913420c421dbc583076d1686128823c852f1af45a58931125e2cdc367829716a62d9a213c4270ba50fe621383f889bf1af42d042958d46137a0bcc6bd0d4605e414a8c6a86b71a8c1ad44d98d7a05e426c8bca86c31a8c1b045b38d4616ca169c6bd05a51bfe35e829682e705e435e8172817b1af405e42d58d7a1a8c0bc82d48b3305e435e86a30b31155635e81790aa9135e35e817909ad0d660bc86bd0d460d6464844e182f21af427044db8d7a05e426d459f82f21af426c8bc486bf1af40bc835e86871af40bc8342860f1af40bc830685171af40bc828a89ab1af40bc84d517450d96005836489eb13d42cf43fd89ea0ff21bac4f506e9137627a84dc8bb31bfc2ec45d58dfe17521b4c42706d10dae2138ce706d51d3e37f8d128e9b1bfc68a474b9256043c01c80e08293052421a4397926609e41cb4749843e0aa416483aa8e8b0624013818e861f0c3c4994259926625ec12c474188262ee239fc23d0ab61bac43542558e4a09544a446c38de21b0a2b6c56f13b215b239dc7850f0e088239cc8f10dcf2364373458d8e6e032c117449b925e16344e2849a8e6f0f141e689488d5b24d419a803b06211a1625c814b044910ae499865f126610ac35689cd0d091cd6413855b0aa51cce30c835d04411cbe2238d3a8e5b1b7c11e472b82f21af41a1841506be14b45a5472984ce0362392c33106662522390c08d08b5037e49580db12ce037a38fc93d08d605a4230470b810a08d410a470992660a6429f857f07a51c1e630893719063214382c4f118d23124629470384c214041fb86fc8df71c34388822086bb24ec46c86d708a1002e35e835d0e062d2438086fb00151c0e169800a8e031b3c59a46ff9a1a153468746bd95f604ec57e44f589ea24f20bcc1791255109e21386bd12691bf66c482e68df70a5c05e40f18a5a2cda024c049006200ba076c0f101da0ec22c0cad9022a2b5a2bec57d0b020882029c0530df300cc01746f78a6a05fc18e40478062) (ReplayFast.packedGroup 6 0x13c43df450198ea31dc3b68500922b34b41b4878086ab2cdc497893116961b3c1cb420391260d54101491398d22402488c413176d243e062825700850f1e6628cc7078e0f3c4a4490d80720642147c273051d242e5e6831a8b430f442d04909806e1e72483cb67111d241632d837887270e4c113465585521952376c2cb05521bb432a4903897a2d7a480cc7f11250af613f82bc85370a6c2ad41dd83ba08ba1a4c349046d0e5e1b38414817324cc05c839683b3331466388a3079e0f1c0ec48ff9326089247ec1e5028a13e247dc415171d23e634180af089523de35787aa8ee3105427445d598ea31dc2ea8771129523d66628cc70d9a16822cdc5970efa166a479cc5518d116863e285a091db32e4474cc7f11bb224c652421b8432086c1d5489591b2225246acb5d16be1d441258642894f0ed41d882bf094d234e5e482d8892710545c78ba080fb01f424940eb876a018c07548cf8e0632ac2e185ed997a173c2f68427119b1eb42ed88c98f0234b469d84dd07f90a7e162829e918f04ec0c844db89b60a52462c6e111b207c2461cd3510f634da177cca71972154464d40b784ca157a028c051016e0bba460c067044222fe29181588eef02743bb47d38a2e1f4a45ec6af061e274414c45998b320b542cd88bb89e231223dfc5970b35105e20b87bf0aed22e63b2837a90931b7c42447b7927e237c3db4433871210ca11fcbad047e2eba45ac673095122c6473853a8a2b0a9c498823d0a3614522b2c6eb0eca159244ccb49113224c236ecc61126e24d462584f10db922662708898915b149c0ac437586ea0ff2455c817100a0fd2451c6cd045e228666283cb198d226620a80f1042108c6118822c886710cc3f04763998a331c3668763087d04ce09e8132912b1b8422d48818dae1bc42c54839897612d41ef46438c86191411e47eb826e0522124cbad04922eba395c137086905fe0bf81850b250116125823c806300c402246fd8b32166a2b3ccc5078e331a1bdc93706f626ec2b345018eca08f21fbc50107ed10be21786fc8423220441c82108bc310bc2f046a3910220e4395459b8fd6166a0bcc88110721a8c0bc44d99072220426c45c38fd6170a1fdc7eb07f505ce41c81728b3320e444085988aab20e4440855489af20e444084d689c320e427044db9072220426d459f907222042cf435f907222041af434390720d0a145c83905151056440841489ab220441c84d486cb22041b2400b9102002c5c08b9684c310bc13043f7885e0fda449c7eb192922464408b7e911f22045be47038fd6325a022c045005d0d6649a83ff0d0d0b5644087eb10720b542cd848706b10ff621783fd0e05223609d87ae803b0074196488b91b224e2444c8811072138420a870106bd091612289488ab3156416c4887927e236c3db488580d600b43ce48838dc220aa099c13308691f0e49f877f0f85121e62f835518c109365d3848684930934124822e91032dcc0f58b7490ef2e645d28740807b00f4186427992660a6413c8876860f20e4183487f87fe211243ec6af0e1121de357892c90e300f422e471b8f0234b22b4c7190e36088213cc56904f20a62337c1710cdd21be2c4829490db149c1bd486b927621dc3b3486988360ece1d989730769219e5c28413171a1e6a432c2670e15216e4d283f2908f188409c8192908b1084421c0bb07e5210641c892d158616041a1483f896a13e241ec937090a0bd4190483b860e20e654c80c5153520de5c78ba1101109e604e8278905b1ba46364655843e026c1d546538ca61954110482b92721f9c2054825811a15ba411c13b08a120862ad85c1098116861e587c10b41008649780390042061a35ec2cb09721af21a6cc75069a31da40fc2d9176e2f223becc750efa31da12cc0730445078e0f1825885b31a8c16c42958d460a5218dc6a3063516c635185b0851b1a8c14642d58d460b522ccc6a30b310d6635183588b431684117481d85760a7a40dc9330bea0b92226c14b0899018e1da80630755206649f88df0ef61512266cc6f09990e8649f877f07411bf66528cbf0b9e109c2ed84f504c21bf41fb850109ba34ec69687810f5a33442f6881589da32c2362cbb9090e13bc3624811867a13020d6c9310e3606b2325cb5d0c962d7a406c9310a521abc0fa476d98ea1db463b480988262eda236c71b0a4e15d219ec46d0dde24d2073cc7518ee039c19e48018276209c1dd46958d2a1a744a547ff8be61f9c34347fd810a038a3fdc47d0899158e2b1831c8d830214360427984f2088a202c831080908de11b823112911fe61198143045509ae49b832b12c609aa349c6930d4a14fa208cc7508e631da14ec92b021a0a72203c411080d1fde0d8823309511fbe04e841f07551a8e5eb826d17a902f635180bd0fda2d4a05ec0bd16d51fb65ae8b5f169626445a447eb991a0dcc64547db8c321aca2d4c93b0b8a1b8429ec53d13d211422d1c5a30b5208f20a4c1e5087605223ecc92f0082099c0c847d38e2e142a3e8c17100a51ebe49d857913b6154a033c57b0afe0882032c1bf03762522030c06500ce0184059478f925a107c13e46d3966e13944978b6716d21b3c5a483668803100449a40f38da603cc2c54639926214a435c4551999a333c2768cb10b39017649786390b82154202cc05d00b224b2292c5250a46)))) (q (q (ReplayFast.packedGroup 6 0xeec09d873b0482142c49583730836121422784c9043e0284190832b0766013c05882ab08960acc10784af023a12aa084c8d7107224ac098841b090a113c10d8321014211d423084c9083625e43c883210212028410f82af0c520ac210dc41b009e0154154821f073a23e44b780a11306086c0cd80970d3d1016267893f080a17c42f7873b0c3a24ea444c2cb08991d062278471043d101626788351732359449f82c3090a24ec3b588d90e2e1874413854319621dfc3c2837310a2101439d85af12761dac428840500ce214c6948cd911d621cc43a8447104e236468c8bc112c618ac4b584910d3a12a45c2892b15622d2c1f38b5f08260d9441d82d30b4e137c5c88b53174a26543a088671216234c1b087350baa13c443f85b715822224274886f18aa13342e18d430e3e17b459a895e8bab24d4624850b0baa314c63085b7099a31a46a18940906b24fc2988835106616bc033842a906315ec21542e7927e236417345bd9276227c2de8831077526860e3822e933f028c3dc423184e608c2134c7f304d1267623a84609333160c40589989337031c1f949998862003a0e2c1c502c123b603688ed1999235e28586c307a51e3643388d30da7314c2668c6f104216d465e85c30b9e1b4a38bc93f0ef61e32134c8d704d10a1649a87170509265e1178379009e0cb223ac17b08e926563718701120d25c6496805704fe25c24c8cd4309b9037604280dc923f312449a89010e2a0d1448f40e1810a03824c5c93b0b8221e42ab4061810a0182470c93b0cd6227449d866b11c211424c3c0a10655211e171803f09d6211c22e49858cc201643c8497d92fa21ba14dc87310ea0a6a4c0c8e51205194e34b86530ae125f635184e88f372e343cd88d28dc7139448386e30ee925be00d896e92f702c41954979815602c41964975815602c41354971925a108c3bb44a98c16180c228439d873a12a44b7c0cb094d25b60278631866a1e4204cc92d02f605d410f80c7013111d60ba821e88e3015431842b188e20ac423a496b8cae1a5c4b146c390661b0a4b4c53913da14da1bdc84f06f5259e49680bb125a09fc04e841f0129258e2b889c30a7d176612b85d892c324fc413853086372edc18d4837827208ba122cc6109d220dc4698c530e0e31a42e185ed048a1c524afc17912010916437890106820912462c6e91189257601f83ff01b524a665c8c551251256e2ad857885bf0b7c49e495992562ac442049579906170a4aacc9b0b3913be43784ef069d1ece1a38c4a8a8f1ecc2a349538dc21cf24a8c92f04ce0622178c2f1053d253e49b8c5f068e1efa4a6c0e7049610424a4c147087d251e1ff82e09283170c4a04945926e318427889128a8b197c2a2407d80fa087a4a1c41f0176216a4a0c9010bd91aee35d82f8925331a44744455925e228c0ec8039030d0b9e30c874e85a31154168426184c20b9a27bc64509ed247e122886e923711ac48f425b8ab2246c12d49278a5207422b1c6af0bea19c40338562923f00fc48f492585261bd43f7492383e2060c20546b982ba05dc35c440f8b06103a44bcccd06d109de44b88730a91078e499827703c514be49886af0a5d248639a8c6c919b00e40c5475b999e0da2355c8cd126109c649886ab0bee148413846b38ce21aca395c16b0e551946328875b04410806100823c83f30cf4235854908a207e40c1491589b624423f5c16b0fd52446630893718aa1c546348c4909e22402481c2210ca216fc22846ed81f21bb2466c6710442149c355827086b324d4175835882ff05fc11e45a395b2168c56b45ab925a24c40bf85aa91930a2c1b348c598da22f66418820917300fc1ff80d8912b333448a8d3a9127312438a4891857e0eb22f6c8290bd9223e5c28b8d09ce2442440ccbf19a1041e20f809d020d20fe5ae81db16bd1c56271890103de0d1c6308596869f2e1426b841310dd093e11b834f05b109165d68baf049e0912381c90316b91b4628d859281e71c5409f80f28b6304ac09786d086c316c41b0428d851a0d822d9c5b10b650cfe14685b284c3098419f45c38e06170a414c703195520863818ca885a70b4c44840bd817a224218dcbcf06351dd65b4888e81cb24e412580e503e106b60d6893688e724ec44f8c7518ee1dd4410847281bb09b406e4773917224da3b7c8951271178645e89328ba720a44404555918a24e2236c46d126d145e3b9893e88831534220450b8e22174a168c13b05a10bbe1778938852b1e042f041638aaa0a5207fc92d021e1dba03fc5170a1501e603f80788133026407f408f925e058c30f407d811e01f22aeccd10f5a15722cfc59f05291b4e2138cd1119913665db85588693248441b42d98692112a12dc4d905b1078e499825b03c5162620a84e68aab155420985888abb34a422385db1a322322297c5210879063e0c7895d0ab90a5e14b888e89671b4c44741ef9902224a0f6c4b306de24b43f782c9083e027441f81ed03de031c29787489243246c5db491f87fe0c5246ec11f0ddb04744a446dd89720b2c20d86ed05e219522d6c6dd11b916ae28d84fe87cf2b6456b85ab0b5a0f9a48ec8df127d0af615e892c923713bc5cc4917922e0a5248cc191027611423bbc777125922e637588b89087107c42140b7837602da1fcc3f91a59245e3b885888edb312c49a893718c2) (q (ReplayFast.packedGroup 6 0x9e49581090a9a0b0c267893f127623643b38d190836086c2098b990146359424284d3089e2f0423a871710ea21ec4398cb1004e1dfc263817512d220e4475884f170a07ac331866506ca169c12284f107fe1d04039807111fa0a3c32d82191582312c145833f09be02f45c88ba51772242c37485b71a8602c42c1877f098a15a4334840f0c560e22058cc6112da048c63680b106f20c041998c8308961fdc3b081b30b860584140811f166a06740e383c719361b8c5a58b5f0b8e20844338367197a234c20a8cd118a613a41ad894510de1db42ce82ef06c60da414a41238cb60cac3c880ab045e112c15987f6804f0b0c267893f12762364084854d043621ac3b388790b461c5c658887b088e028c227847509a62f0468c841b08262e646b2848519b2009c0ba896907be20e45c281eb10a60d9469485a7024613c41ff874100e601c447e865b15820a2c26f80bd17222e945dc890b06c211646a18219189606cc3748b350b6e1b8c43388d318a613342e185ed1202138c43784e915621a8a122c9350fce227c1428650843324fc41c88d912d207ac32d87170606235c10c893f11b225a418188d712da0cac05583a30896068a10cc32b0f2225b41ce88f9015608640cd869e8367099c423412384362e6420984cf0212009c0ba8b8506ca169c2a682c3127e24ec46c876707be214c694896903d620e466c8717196221ec22380a3089e11d42698bc11a32106c6b289351892227c46b833f08a231846a184c90996048c49f893b11b225a4331854d05861d9c1ef89351a86235c6308b99082605d45c283650b4e312419f889f10a634a4427883919b21c5c6588873088e34640518d650cfa019c55882690c9e326c156883b07ce0a9426f8443017a11045c888fd174a2b045dc817312162654374886718da234c2da870718a60fec2f68c69120231dc239871d0aa9048e0d9807311fa2b0414584df055602f45c88ba51772242c3748c6d0b6a09e42f485fb0bfa2d2c5af8b350dc60d9c433841511a613a41228c530e0e048c634891f119d09e6242829904f209ec1ea839d04461fdc1d1897a8367028c2208445056e0ab2013ccd9099e24ec084821b0e2e32c42a682c3127e23643b3887b10ea111c22784d30836028c24287870f0a0dcc33484590992132c6a1883b05b20ffc238874110fe0fcc247824700e6031439d83050436134c267893f0c56113c0848471133e34a4051874100e201cc24783ff09e2104c5cc896b170a137c05e8b91174a2ee41b285a71782242c1b0893b0e2e32c42a682c311b21d9c43d844708ea346420d8d65090a09b434e870b004e19ec0d983030a160cac3c8896d015608bc22582b30ce506ce62588470dd22cd42db86e310ce234c62984cd0b8617b44a288ab0a460b6c0e8829b115e0022013c41b043604242a684cf090a12843128491060e12ec33981b30a16009c1ce43078942189424884bb07aa0e72182c29904f61abc33981b1035608d4027822f019602ac1d942d98212133c49f8d430f0e1e14334821b014615346b282c3126a16f439d80670482267c247821f1a5201cc15842b383360582013c02708b90ac631589350a162e64209896b170a0d942d38bc118920cfc49d889f11b2346426f80bd17222e945dc890b0dd20aac14c82690d6a1abc2ea8b4b11a62d4c4ca88668557104c5cc8b8509be02f45c88ba51772242c37483650b4e0cfc6308c6d0b6a24ec44f84510276346413684a90c261c2c5af8b350dc6219c4698c530e0e31a42e185ed0e2a24044378341068a039c27482370ce6058420a819d06ed086e26781090a9a14c20d1c9610c3a20e40f5868282eb24fc32b88df12d101862258061045d0426084897112550426267893f090a10140f586630cca05d42f887590cd20cf400081090e5204ec0988741125505d6495893b0586133c49f876b10f6209c38b88d9021210140f58835083612142278471056620e4155804f043604ec228833d08c205d40d182a90739086e098821a85570b0c267893f0ed624ec15983df11d620e40848471080a195c22784d310ea209c38b88d90cc607ac41a841b090a25e415884610992132c0ba84750552000405083d300ce0ecc292832d064218ac19a833306620b641ce8263055604ec40288e08567133c49f84050cae134c5e08109089e121449d82c30ed621ec1598d290e2e32c4223882711b23464278883517322e141b284130b4e198c0f5841b1aca1dfc3c283730e7633640338307063e0c14181850b130e267218fc4cb0c56137c6258d430e3e02f419f8b3517221b8c43b88671216234c3748c530b6e13342e184a50bda013c4a2831f0766326c4108cbd0b9e109c2ed84f504c20fdc26e8d3b1a5a1e043d68cd1198e159c45183cf0ce609cc0d18628894b350c26584c908e2113c658893b10f2111c68c841b058612144bc82af0a460ac4230847501420ecc1968c9b066a0ccc19882d9104232f42e7842704c604ec228889d11560aac33984a50ec61572314c48908c10ace25c8888855709ec316866d09620032131c20f023a237431682630ce60aaa158c2c3090a0cf41808451065a04ec0508634855f25143cb8d290bd90aae3858996821324d4267893f080a195c33181eb106a0b0c49d876b0e2e209c44f887b077604ec0988109126a24ec44f84cf127e) (ReplayFast.packedGroup 6 0x98c13d81350e82000433483d30a4a05643eb866c84ab32e444a84dc8307009c242832f04f1033e267893b00e224ac015854d07fe042438b8cb1088e134c5e08413156220ec26f80bd00162e642d3841b127e23646b284f11a32009c2428cd904aa3364495893b00e2133c015854d07fe04242698bc108262ac441d84df017a002c5cc85a7089e11c449f88d91aca13c468c8027090a0dcc3bd87870f0a211417082b70992132c22c8cb10cd22b040628d291a8625ac2238b8517222e945dc890b06c2033c370889f0b7a0eec142886b13161cec0c182bf058a168c28588670e82123c630896d11a601cc2dc844b0e6a06c4636827b19061c242e186130bda2cd44be8910850b106c1b9877b0766104c5cc8ab11076137c05e87870f0a19a44b58b8517222e945dc800b0b4e2f0448583611276111c0628cb1125623642788d190dc2227c2de83bb10d6262c39d813b0306168c285886718c225b40e2832b11a616e4225833306621cd41318c6d03d6320c268874d0b862d2c25486130bda2d7c59a891484ab14dc3db853b03d62e1425d8b91174a2ee4485836104aa1b8444f88d704d209dc1dd82470ed631844b681c507ce04ec162887b0b72112c3a081a300e623f46a180970fee2b04117817302c226540ce86210336071c4338b4b166a2d7c469834f0e6a315464d84cd07f60aba12ac413173220ec26f80bd170a2e445d28bb90016169c49584d31782242c1b08cd9048a34a41ff84f11896047c1ac86e9166a1b8c43388d304aa02ec5608d4308b2033a12accd9048a34a423883ff05c2132426582a91936350c03986d3051e0f1a123c93b099e24fc46c853703d6106c03884850dc2227c46b83bb0ed625b441e81c5027621ec22581a3012e265c33981410565091621d84390e81033e558883b09be02f45c28b91174a2ee400585a712160d844958c4b06b20c2c3748b35019e16dc3718ad710ce1a8c46984e918a621bc26684e31281042628b8244805724ec03884cf12560a1449f8027090a106c1ff84710556113c08486ad04621d0431a8145026a00ac123877f0c3a20e4332865b045e0de413c402b925601c41ff8027099e24fc238893b0556113c08486ad046218d43a08135114604ec0a2883b06b22cd43718c4b0e2e32c42698bc1104e111c5cc84df017a002c20985a7050a359468c8cd9005620e40ba83df170a2e445d28bb912160d84374886711a6196c1bc82dd1022350c429825484f30714184862f0ad2153c334827884ab326c69486d284630db417841099276209c44f82ad07760db4084402b899e24ec03882ab0e2e113c23883ff08360a1449f802706e60a7c17084c909961d0431a8247028a04d439d82ad0d5a0ac408f84b112e608c4392802b0732095418442b191f2196c14784a7045e0e6c1e4802a84ab033c12a42ad9276227c156402b8e4a12141d9832b0a16047c01587370786265a155c3ff127e09142c185af0855091649f84d305b210ac1b98244850b009c23881e5091e0aa41784245818a0b82104c92b04ce22e20e2c32f048904c61fd85c6823f118c19982dc815b0dfc11e4071925625c449d84cf126a227c37082ab00e21f9c142829480e3133c49f82ab1276236408f854d0a6e19940f589350dc21d9c29d82090e9e12ec6a1889f0f3211443db85bd1aca312468c848519b2132426984cb0836113c5e08717088e21ac43d885311ae32c42d18d29015a31245cc8b8506ca104c2d38bc1067e07ac09d807311fa0a3c560828b09be02f45c88ba51772242c37480710ec60f1c11981c4815b02b4027805700aa2b04154821f051623e400080a7012e019c1e9866906560ecc15880e9028208ba038c28b09be33645588c9b02e601c208fc2ab1276133c49a889f0dc2047c3f382850529047e1558935099e24fc49d88d9113e1b84624802709a62f0416c844f07be18743b5882710a607ac46b84511a5204ec6a18131015a015415482ac815b2e642098175170a0d942d3833f12761c5c6588447089e106c66c8d651a3212143c88321015a0b1423a821f017e1a840248b35089620ec64d86ff0dc6068c05e8b9310ee219c1cd890b11a6331408f42d9927e10ac418857f05cd0aae49a893b113e133c49f82690b7a23646b286e118923464013877f0ef61e1c3c283730e76134c66c8cb100ce19a4120850b178218ac26484cb085625ac6308b99170a104c41d844f06ca137c2d380bd067e2e445d28bb912161ba463685b5055a153422887670f32350c0c1886711a6314c3838c690b860adc694844710ea21ec2f685d5120223ac35a894d09420a640a081eb05550ade3c487b8855b24ec14f88010c6906de0b48621036d0a963e8821e852b24fc49d86e1098e18743b58827109e03cc1e942698d3a09a2140c93b0b8221e426042798c5e2302116c22d0a1a0cdc4a94245857e0caa116c50b130906ae13f81aa84371b9431b421990761b8a0c1c4df0dc6265459a8b530bfa184c2128b4a824724d437088d90a8e060c28686190f31042609d863481332394091402b8e4a1224189402785ea1214013892d0846015c4bc81090146133c49d8961125a108c02b8485013a09fc15e81010132031c0398075045a06dc015844a836724fc32b83a0824724ec44f85a8823f1ba436940b18836015c04e827f018e042a038c9950f19))) (q (ReplayFast.packedGroup 6 0x12ec25a8542824308d40d840d78242035a32ec9310ba214ba329c1450cb9155e2a489c70aad1766346892c8b8b01dc0c945718f5624c20bfc80d02fd12f604f809d05b724b435785830d7508fe5af8b5d175a2ebc11f8679097906560e882db032a08f2202c7930f2a24cc33484048a7f156c413857886ab20ec1aa41a3834624ca292c93b03d207ac41382dd127113365a582d3064a2e4c1268877171e10ac1aa449d8efe1872160c3e9101e216a148c4cd125d08b600c801b126e0b8c1bc82c108fa09aa0e5c92d0b06203c0e8415b927a1dec3c283730f0e171441384cf09a624cc32b86970cd214c42ec82e70a4a15c429f84bb125a09ec24e809d083e09e40d7810507620a3c035822f046608940a682910fb6072c0ad892b07fe08b2328c2c306b1193e286822c8c9324fc41388868c830bb417185d5126918d6498851b0c7a0e0a316c1e9041d01a602f8069044901163248045039d18a6497816912a1042649f8785021100c617f803082cf0bfc0b34625926a11ac01f84ea8bfb213469445198ade023406c45098a1214640ac447188e208f22fdc93d127224ec2678716888323fc1114337926a15d43aa8159066e11022eac5f10cc102e6499898d0171173e25c86548b8324c429488b3073d094e13682530b2900264578008868b203c1a245af90360ea2253c41b094d002640b8008886f0ea449f4293927e1cec3db40f3852620cc07942a3886e0a8a1cbc83b072d08463518211125d16a60aa81530b02168c496459f8442148434042d385a62d7405e86ff166e2cd44c78b5e88a724ec43d845288df24bc49a846f114d096e12d8246869f04a41a7435f920624ea183c35f060d0fce1af83f28ac7158c49641af91de06ba1bbc377127909e61b98278838b071449b4183830624da2b9c96b1265159e4ae892a8acb25b449b427784ee24ea2aec2eb123515662b289368a9f220c49c4547927e150c4f385368a8b232c49f43858bea0e121cec39d127909a6452826885ef0bdc350452592c624ca0f3c7850d8501e60f380788a3b0bec3e840f3825603ca1fec3fd06491446267893c89ab005400881ce89a3006c00b81ce899b00fc30f44b7896e12c403244c58d2624ca252c32b00460c8224ec92d013a1e3a24dc8931269096641387cc80eb01d412c43698aa20da21cbc899072d00ae015893e865324dc1948965065512264b4893e85430a8440e447590fa24ca1bacd391aca0dd2239c23303720582238c5c10e65111649685210afe1272221c65711b6150a220c54f061910de17a8936884b10844cd441983d6195c23c4415807e24d2192c3250965101649986570ed2194a201c619127d0b7646c82dc880324fc4788544854724dc20d82a287fb241c29684b282db05b42fc8932872f2d24498892f166a14b41cb4113925a044c20c8104870b198c1c243f3860e234a091c939126a1f9c49d88d9113e220c2aa812287ab333c03643a7813a1a0a1a9c7f9074d0d2e3378744849f08cc11a824f06960d4c1174339926a11ac008801310e10a5619c8236806f00dc14a43cf919a08ba1d1c38f04420ea426242a58a660a921d0c33d05650e7624282e30e3d0e6e2fc8460873305a433a893087131bbc23042e5926619c4172404f926205a4242804e86ef11fc38f434f8bae1aca1a4c2670896018409c820e84ab227412a43458e1e003a0d5c931090a015c0d5434180d6017c1d8432589be24c45a58b5313290c8e5c68877174e1b120e3c641038e24c218fc0590a520a8a189c7f508010c26497892b126a00fc3548676860f20ec26f8b53120e2e3c26a8349048d0c1621d8439017d02de05b892e860712e422787eb0e910c06235833d077624d217cc93d099e258449d42f186e602ec1ff827885df13741fe42e7899e128216ec93f0efe14da16cc44f0fd60bf215bc8531a510ace49781bd00722462158c93d08fe10dc281429b925a156c14d851d05b5096e26b825a855f2e642cf418f831e24ba156c92d1586160427042ab8af615ca14fcc49129d0a5649b832313460ca2147c4031255073e5ae8b5f0ea224bc2968931039e2682142c93f0cbe1d4a0d7c4bb013a02ba027c1bd009e06ba13cc77f083e216a131cab1125624b45618581069d09563f487a0848f20ec26f8b53120e0d9c20a888f170a135c2098558818703140618594848b144424d402785ea009a04cc099127508b649a889f0a8d068e334896a8307108c1514109927e2364084411f8a160882084c6190a6d033e3b6859c80e324ec36f886a804f009c4b8892a80570f4c29b40278056153441d84df017a002c495893b099e24fc46c8d6500e213c468c8027090a106c1ff81091732104c26985a71782091469484470e2e32c406784c70efe06cc25d8537170a07ac331866517222e945dc890b06c2047c15f82c50e8201cc47e8183127e1dfc2c1893b113e1f9c14a84310be208b20c1cc4b06b21ab43748b3508961fdc2db86e3034609ec433809f0736234c6628c53099a170c2e381830b0618bc18c82f9064a0f4a0c1c945105232f4668835b0bb6350c27a8c9b04c2329412a83f6823f133c49f802b0a9a24ec46c80cf0efe14dc332866303d606cc2c1807112560ffc08487170836009c2428247023e1ab40c1844b0346132426583ed08b2025c1d9830b05ba265c2a783310ce6) (q (ReplayFast.packedGroup 6 0x121c634407d925a108407f4075925a027413e402992621abc2f48514803b00a400e406b889e087a029c8fb01e21002012c939099e24fc02989e50ef61e1426989330e3a14c40768025013a09fc267893f090a0dc402b8423097606bc006807501620d040db8141070224aa012c54303d60f4c2118057099e134c49985310482009c085827f0ce611640b4848505ea0dc402b8423004a09fc211806b024202a40a2807c804b009415f832d110a0eca085c10b125503b6267893f1272014c3bd837109a624cc17a871d0a621af4694827f19621dfc66c89e519362f046a18169090a108c230839d067a119449d8d19126a3124370868f09ba06bc04e84bb001a09fc26484cb02d20bd41b884230192110421280b1028203b41a08237045e0744018848e89bb111c2988b99004e2cdc37f84431aca0e9c2a18b8503d61c3c20980bd0ce60cfc33a8763129a242c26f83fb0b8e109c2ed84f504c20fdc26e8d3b1a5a1e043d68cd1197a22f42668c530e4a207a012c621004a08ba392cba1069e2e3238ec8271275014e029892a804b00940c5468b8e9e14dc0f5868a80a724e439282f502d2014c26784d312660dc4162893b12c201e438e4725899e0dc449d871707be12ec3f74371927a24e4351836f127e0dcc1b8865f0e7224ea342c09d0d16264c3424371927a24e43518027125e0dc41b683730e3a0bdc495471d843e23f441c893a869f0d3c48387750fda0d9a383c23d0ab62122288c8270a2224fa37ac86f039e1dc2374c5890826207a1e4c9070e02031a1e1c8030fca1f820f1c7710e021012085c27f013a02ec085416582ca078a032c62107860f24032464f8c9e24d2297c9310bee14ba24ac2cb0846125236fc90b067514ce24e8876892b24dc2998495043d178649985f70bc11a661b38770818f031c48387750fda232234bc71f16a61dd434e8b371191196620088fb166e14b432c8b348ca70d9434b45c3888612742d288770e5105ce38f81728b6b3214410459f990a20a2274cc850b85139e39a85b489cb1cd463744df8dd216d2266c6e918dd0b4e1698b9089670b4c5c9400b85a6002a05ec0bd1721127605e8b92888702f400542118422139a202c21109d110061088b8e869f20ec272428b9076137a063c28b09c901f6063807c860f019c2cf425b860e096a09fc13f069d0ff636f893286fb02741be43c789a624ca12cc259127d0b7616e893e874f110c49f412f91c61a62084c12f02110d5624e893e83a312ec1d340c983ca194a018c0c9006105fe0e8817e864b07f449f84cf127907f60fe83c7127a1b0c49c428d904e10020fec3c703fa24f41ff83fd06aa0a3419280c506e619346258943128e24b449b85730a1617bc39d8938864b0dcc4a1892d15820a2c19243558fba0d521fec4d312790f1e49e84d312650d56202828c864b2d2c16983250dea2f042668728851b2d2c16982970dea2f04146890b06aa1c720fec7411266195c25985e91076137c05e8bc1156215cc0fe83c70e0e0ff439944b38e4a20ec2594725966e1bfc05e874117821bd4146890b0e4a24cc17c89388e83134c49e46978b4a1a5a399c28d0e4a242a394c90b05191a5e34b828c8e4b2e4c43b464d8c9a0cfc5e084d3127919363268b370dfe02f437a883b0965193632680bd1076137a387cb990826169a326c00b0e4a1c3c32647259722169419f8bc109a624f238fc28b09bd1c765c98b8f049919365e0833f0dea1c1c41d8933170a19340fe83248e2b2e6420986748e1f134c49e47079732002c20985a68deb002c5c985a4878f24b4561858102e507661c080e283ab0b4c5c2800b172216920e9c1d903a607541e34661904e1982377c4cf12791b8e032855e89df24c42fa84ee8dbf17d418744ef9262135e35785c0855f135c157429f853e24d2204c5d708110abe27782ae8da7133c49e45518b961542355c93111661aaa362c1e704410af6496805705791b0e26781748c7318e449846bb85861b841ac43458b060d122f6c937126a0d1c62f8c490dd231b464185c31962314c63489010bd9176649685210d5e176232cc6cf1261080e4a282031201165e3478922820717e4281407d855201f2011c023005a040a0f7c90103de121c2cb42779276236413b447984ce11e20d9c93f036627b43e14281927616fc32c42579276227c140411595b2045456b4043818a095c021415d82ee05741c14105925a107c08246b5998a1ef4663433b98c224dc2da85b911761ba214ac1b108960cec14a46ad821e00e4071465192721dbc46c86508d47134c49946a1821a1ff2328c65108b51a7e49a803f08d60ffc17584ea85cb24cc1e982e485e724dc16282f306411a764988b490a5a1a3234bc323121516de47b8930872f0e5c27440a9858a02a41d944998a9a12ec24c854488db24dc37a88b308d916d62da85b7090e31b216bc2d712591a4e49b8529116617d43388937101e1bc42b485748c7322cc31c436790760d9a0e0c1c10c6d0ed640488d2815702ac06583b48d1b2d4c48345578aae24ea28cc7571265102e49c840b06261462341c08d08d114f629e893a8adf134c021456d8ade15b432846798fd6087a129c0c504ce1d7c129440d92661abc2064675974a2ee2325c93718be0d1c489421b8bd2086a022c64b008919a632f854287b721e42e883da8cc3) (ReplayFast.packedGroup 6 0x5ca184cc5f126e0c2416a437b888e0a021bac7a307aa1b342cd859c86cb24c428f84f682430a2c0904363896621da1afcd3b1a3a34ac14083748407326c3a640b1840602c2192c173103d0c46188834e80fb24b405d807c86231c0434642ef99721d4c47440d5818e1c0406a4025804a24ea139cd1d04e50ac662f89370b721ecc26f409b926a312404d42a3999a0d8a140c7810bb909ce3c08d2e84cb32fc669423b997a1732112ccbd19a5084622185a683db0d942d341bb88861692005c00b0b4906e66b284f4836735941fb41a3811a144a0bfc17f126104160828932827f0e3c49f412d825a04fa0b2c165126505ce08b8210821304ac084414b8c660dba08bc34f0801001e0dd826504e6045c0034025804a24f206ac173120d034e1fd85c8816f0a3c1ff864e816324d462484e2804b0094267893f0cae236c28885468137314c3258ca481070b0c344831080ab133c2a84025804a134c49e4025927a1bf449d80251272056c3614025927224bc49e892b12761aec0b486fd104e236c01284b908fe195c26e84ed03da214c430885d0af2155c09d85bf067a063c0de81b9037e06ec0a58503056210ec21c84490526015434582410a461eec2e7809b07d210741d783bd06b213242c640259272009437e80830ae617c42f7893d099e17fa012c93901621bf449d88db004a24ac497803f127a11ac0b486570cc20e741b983ff05d6132c2648267016d02c637e893b104e236c49e80250106195c49580d30dc202c4062857b0afe1b4c17381ed021217fc4a3835f05021c9c391884b06f502c637e893b104e1b8413b865709ba23ac041862311ce130c097832707ce24f4495892f004a034c17581ed07622b045e082a3166e1bfc24e84ed10ee242c5cc8cd91a32111c36783251a5232c426786c31aca17943c281051696232421284e719360fec2e384270bb6350c1778d3b1a5a1e043d68cd1197a02c462a8ab102c5009649c8025126a020c37e893d004e03520c8c00b0e1d035649b81e70346133c2f24025927224ec2238bc118922cdc37f84430dfa195c04182a3093a169419f80d519b224bc36789351a5213b4299890b09be3464012893703ce06cc28a806707b2350c5a5819083671bf449a8025126e079c49d8d191782312459b86ff0886195c04182a3093a169419f84ed0a66242c26f80d5088e336449786cf1a52350c0d98d650bca17b4082842516960d9a0d9c4cf1279009637e893b126a1b8441382771a322f046248b370dfe110c32b8083054612742d2833f09da14cc48584df1732137406a844719b224bc3678d29127a133c3618d650bca1e140d9857f00ce2ac434b83d91936226c5a5802507f60f9c6a18367158210940b18c530c4e126c21741b38dfa24f406a86c30f0a133c2f2893b126a1b8441382771a322f046248b370dfe110c32b8083054612742d2833f09da14cc48584df09ba23ac4738cd9125e1b3c6588623020a130c5a5812f064e326c1fd85c7084e06cc21288c9004a2b020d9cd29088e176c6b28c490c4e32f466887ad0f0234b469d8d4305dd06461b3823a820b19c418740d5927a1bf449c80d38cae133c0d940838dfa24ac49e892d1272020c04ac2f10d85020e49a8083013224e2041c93b0eaa24b449580bb127a107c49c809d04fe041437e88db125e05a432b866109da07b404a8943028206e406a80d3044a020c0c84755927624f437e86571272133c1aa474d989224d449b8c5f068e231237ec93d099e24fa32acab105590116022886e89c7314c32542a389c60a5a02ac4b9126e0a8c165841b00aa1952342c27f0d09086e2e8821a8d17106c17b86548cef1c9c1c8429b91560a6a1d8c3ff10850dbe62f893712421d320f6c36f06e605d20a5c14b125a07b44b383730d15080e62a8c6904050c263d986fc816f24bc2af81bf125602dc33b8309012e1cdc1f283b084732ebc11c8bac81cf006c00c80e68ea7051c0a781ae8ea305540ab81ae8e9f004400980e68e9b22f43d98626851b0a3449f4741927e23c42a847358c4e1a9a386c70d17411cce49f88ef103108ee21285ec800f08ec00345898b121042394c1ef19490f265a983c88e4b195c49f46c9925a09fc364442597321092386c4010e0223ea377cc490c4d1ba6480859e8d2f24ec37089808c672484232462798a602c2212c8fb0849187e47d85888163139405845ff927e1cec0ba45e58f0e05d21c7c38f0a61171627888c481db13940764551927e209c1d345158da63592280c92f1256187c313821e82df1c340b744ed8dde25820eec92b126a00fc235862503ba0c32271c6af0bca2cdc1a74053969224c407f84e100a5137637784a0899b04e42e244959732104c48b4465917a1c142da446188261e6a212cba10823104c40f42d7970a1ba2036c2d700d909163df87c50ef90436496841f0eed0176497889f00ba1b94122823c81c324ac08680e0880b13b46588cb8873b1b4c2444371926e11f424a434d98a6133208ac11505a90d0662a84e285af154449c427d880a1dc4397870282fb24dc459886c82df1b542ff416d82de05f4497816d126105fe496852902fe0b5a0dbc92f02d211ac31941af8822140449a84f1126d039e073834d0f3d04861a7869d166d042e29688c90ee103fe5a48696808b01143b840ed99a232f4058c8bd0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x13d6354834512710f8e012822f00c21a4400c849f0cc20f8c29d418984ce05a449a84f50272062227ac9350d3e13d220ac54f082a102a35ec6830d51096612c893e8d5324d401f869f012a099c23581690326188438581e90a4a24fa1fbcb8507ed1a964968ac30b020352101c935126e0d1c62f8c49196220b411d820281cb16f4285873a815b0394056469989a624f212cc78b04b11a5e49f853b0a6e07ac348c4bb11e20062345c52d1261072e49888b3125a14a435781cb005119a63488306805b2d2459b88c901fe24c45c28413005916d626c814a8af719a449f4487917a16d4243857a8a070c8c281466991e219a2344c93f0cbe23c43bf8472826b227c31a872c80df04d40378904852324bc23582908cb318643ca84728b2f031c4988b490a5a1722249cab109c10ca619484a50f390a3e1478493127115f6110857d117d0f561ea89548acf24d449d88d9113e124e49d89350dc2165a157cb850e3e02f407f8323169224c44978b350a5a2324157417b826e02fc071404785fe05ec0234173869e1a6c2498b8502e60d9a2a3c8f51186151a282c5670d521412325c0271691035e01c80d68c67043c01c82670e96037c14787208c6317a431844d7808224bc13384d70fb118c62fc895088cb24bc235803f030d0ba66248c5f1962326c3a683fb084e176c0dc82610366150438d87ad08ca110a040c92f04ce24d401f846b05220204174818a87e724b42c088411586096c1f98173804a2d22016cb3702e624ba00fc02d003d00962f680251265188e479851e8bc3052c24388bc8a3f1ba445d81ee8a2b147c382851482172d24085893089af26240c3436586ca1cfa04ac93d126a24e426b85ed1266009449884cf127e195c04a892d0bc20ff42ff40958bda025449945598ab205fa26bc3ff0bda24cc0128931018a133c49f817505e21e1c3c282e1125a019c33884d7126d151e35385db0f5a06e438d854704c106b649885f70359110e36c8cb1088509161228896803f007c19645ef91e6017e27488bb11d1012e1e883ad00be012c07142e186e61dfc17045ed89a624f21aec93b105e0d722f2c13d045517764298548848b0914663449b8d5213ea221c5cd029e0892089c09d0225042e4978b35021505ce40f849b02e6207a192c9310c7a1b420b9c411064a05ca112ccb1193624e43538225088623d22e7c4470a810ba617484fa8b9b326c31386d905df326c49c86a7044a0bbc21f45c991921042078c121169224c427080f0864b16a438140f1864a03c4249427d969223241cb85a904f91016496880f124d09ae23e82cb04d5048e49a89390efe16f4218812284cb220420282648b3f326c2cf40cf9936318462586d911d232e444b80cf0eb5013604e8937084601322e3cc5f124216222b9c141045d0fe63d185c687ef0fdc02288ec84931e1c3c286aa81cf189c1fd84270bb606e413081b30a8215cc38d404581ce1d441248044846f08dc0e8437587f2177c0dc837504c1166e69481c48a8f15040d94375836615042a3859b0d950d7e64d80b119720dd20e2c3f912763464223835e809b01340e2807a809b24dc02686308b8f09cc2a045bf8f5a169e38d85408b4b04cc117459f8d4e08941fb89288b37111c68d400b85a6002a2ccc4b30015104630f84108493039c3a7824886eb326c1ba40cf87ee033a2c8c3cb089515ce3d686a7044a0fdc2b942119732104c108446d926e201c236458998be24dc28a851f0af71ecc36c455798be24dc4798556885b10b449844e986821ca2126c24d102a13a2122cc5f126e326c49c88970eb6331436682450b390dd62bd815306e902c662f80b08af7326c49c87a312920dd662f8375126d07060e0843c854f11dc4dc82a6897f168425f457386821ca465c447b926e11ec199832a8aaf1ba43d981ee87cf10bc3d98448849f23a43d98728807b112c127803c871f035438642af8c3e0f9a12dcb85071d05e612d82af18aa05e2188c28b062204821e4c0ff0e3e0f222a3cd3d1321150669d899089cb315427241b99a8606e211dc957047513a6274823a87f70fec11d451f92ae171a28ac4e90b8d093627485c8822f045c126451391f609320f7c1ef0b3d11260f78ca6885f240465341a984f606a421743098b320c2211fc513047d0e3e289838e84fb09f422442d78a260b5a083c1071259107620e893e83c7078c1cb451381aa1962158c3610561140e485865305610d5e5ae8b5f107e0d5a1dac16f023d03b662a80ec84bf0ccc12f405380a60ed206ac0d5024113d60db822e889b1a944a5444992622d2c27a42c98592113216bc2d70d9e112227ac6cf0d3111ce49f84f50a810a16142893e8283050423944f7927e23bc41388d90ef6151227ac9eb0a7113ce49c88d909e513b616584a4864b045c5d0423f8b1214b411f8b3706490ed65d083b488e704e423944e3804e2cda00cc0110032196c4c188b489bb32c4353449b8e5e05ca224cb85166a05cc22444658472207a224c413103d110e65c874f11d110be02c8590884b0dcc3bd86bc883b234445843af875e0032200c8bd08ca039c3a78249103d0ef65a483bd12610fde5c286cd114208e437a43e788260c6a1dec92f166a14b434c40b1816232921d7c4bb096a12821cfc93111660e7c362439d8c321372142c82705090e3e208858901e2) (ReplayFast.packedGroup 6 0x13ac49c846308ce1dfc11b83de810702cc2698933021e198c332856912721dfc49d808307a6186437883508107008449780470166134c1f78933099e043c33186650ad2203c49c877f068a103c2f987e30fd2009c2f8852302b218ac020893b00120f7c1c883f511ce020c3b5410f899e24e41aa893a820f24b405d8381020d03ce49d84cf0d461a2449c40b3899e24fa02ec05d189502be1ff8122808f011c2c184d31265011e49d892d0172161c02381c90fba1f7c010892f099e24fc1e986191272236436b85450ece213c2c5408987a618bc49c406187a624fa025c6c107a2153a023c7dd099e24fc244893b11b224e201dc10f007500de2e583688043008426989328043133c01b893b01120184023892b126a0ffc19c80950d3e133c01b893f12760a14225882704ce00fc2358021013e0fbc0f58349093e096429d84bb089e0034113866f099a012a044c61d1271018649d84cf127e00dc0108649050a24e423484f7039a06d4167856b08520b32023c061125a011c49889370a521abc267893f0042022405981c3015e09440fa80f3068a24e2079c047126217a4030892d0d5e160c1cc892b04ce0fbc49a846b07fe00fc0c583f1093502be030892d004202cc02389310d5e133c49f8583036a022401b892b015e1f3c49d86508167011c4988061125a1abc2c18937080a203c04481ad099e24fc059808900c224b40238931126e14a4357869303e902ce057871909a60b92057c92d126e14a440785610aea07fc0ca4089926e011c459893080ef198c1fe404982e20122030c061099e24fa030c4cf127224ec46c8076806f00dc267893e806f1dfc49c4021808e24c4267893f011202bc33180210faa11141d44021927624ac267893f015e195c13380210832023409c81eb0466083c24f856d04a224e433280471262022449686af0b061aec32887cf0f96111437b853507a618640f982010b15008649c892b099e24fc05786570cca198c044892d0b0604cc01080050d3e24ec3f3843108d213cc2aa83c30796131c10587c70f92122c1664021899e24fc0578657125624e409980471262022416d893703d624b4357858307de012c3f380211272099c49680110496021411a8865012e018449d813b093e1aec27983d10166046c27f88270a36256a010c22f0042236449d402192760fbc023893101120b6c49b841b125600e400184cf127e02bc3318665086224e43f3844f04ce24b435d84f30aaa209c0fc81dd004203cc16286690695008649884a505be008433485b1005100860c38021006d077609d853e82f724dc23e84ec809724fc32b844f1272099c0f5893506b211ac1ff803f05860ce4186845d00c2219404b849f127604dc0258241043e20e4006404b927e195c0f58865026e24ec227841b04ce19941e98619000214ec337821f017e12ec37c840b062e012a099c92b099e24fc057865704ce199433181eb008e24c404482db126e24b43578583101626642228535126a0f4c23583ff007e000422e808510ca046c0bd40d995621382057c0471262022449684cf127e02bc26983e0815f133c49f80af01b214dc49d888a81b327b449f40af88e624ea044c0d9099e24e403bc92b089e07743378267017624fc1f7877f091207a432f86630cca083403b893f083e24ac22781dd0efe05d424481e9041a19943318267013a02ec21885e70112079c41986f3126e14ec15280f3097604dc1d687ef042a0f7441586ad0b21022649f877f083e24ac22781dd02ea12240f4820d0bce19943318267013a02ec023893107a616143388241043e04dc10a8089017618ca044c44b12761c5c41c80af07ba143c41585070796224449b4077926a11ac1ff803f0d4201dc49a803f08d607a449f812b10660e8c29d893709760a9422e82330bc901de1e98241043e1e0c27d8077011204cc24c822a841b24ac35d893a840b07ac32f87f883bb24ac49f83ef06da24e43bf848903ba0234102892b0d7624ea102c45b0ffe028449d871710721fba0eec0011256099c05d80471262198c332841907a61614338874b0efe24ac133841f017607743bf836d12561a7c49d82bb0fce10c43e984f3001e16843d283b283bb08bc49d86c10d760f4420a40d9899e24fc445893a815b05c406086f8808f011c267893e808f24ec012892b12721dfc023849f03d202b409c84790d061aa2056c0d90bf624ac49c877f008e127c0f4883900321aec41383ef07da099c4b380ad0bf624ac1f689390efe20e44b38047093e005434f854f068a0f2c2538936815b08bc0568027126e0d1449a86a907fe08140ee40ad8c42099c0b483a0808f24e43bf85fb01b2011c495844f09a60fb449d882710721aec46c820d027604e409b882312ce087c0f480ad0d3e0aec2a78345079621a449b40ad8b0624e446c88270af221d443c83010efe20e4012826700c2006400181bd0072156c05683cf03e224dc300889d0fc60024315866a841b24ac012826707c6264c35e820c87c7083c31681eb06a907a60f581e909110f8635785e30b5d0e861d083ce81b3036449c43cf84ce05a424183ce81b3197c478877f099e11cc49d4047899e24ac0b3892d05ee24dc27a893b008e1a2449c40478a4a24ec09c892b0182011c019824104ce0f841f1868301b10f8e34f822f07c61a4441783d30cb1)) (q (ReplayFast.packedGroup 6 0x2f0404a8b8516920b4c38a890b09be0bac1ff8cd9126209044978b3702d6189449d8d19036a23542238ac11936048c464862702621254353842709d21eb41408cb907f205620b5c92f02d602020acc1b302b206e20e6c1cd1271033e04a80ce83a308fc09741af860624aa0c0c3ff051d05de1e7892e82bf15a42be415d84fa0ef201dc03b125501de4998077127d04ce28a8588825f0b5c12d411d896a198449f40ad85fe02b2024c2fb009103c61c780f081f304bc04a40b38bda131204cc39103a1017e02f80b08123188c2ab406f8bde02c201ec099012900a649581fd127d002649e80b3005200244958935126222cc291812b024e04a42bf86ab0d5e17dc29786810cba0e0c42b885110be060411e803d08d60244408403d85d60ffc4958041097624d4291824106160cdc18682c307d2204c3b987650aee0c643e084d307660aa42ca81e500de09b43048778805324c40bb815f01661abc01481eb0add00a6004892b02ee02cc49888b30d721abc32e815d09a6057c2ca826d0a5e053425d865b007a002425d893111661ae409481270ad224ac267838b016614bc0a6865b126a134c0af81770d5e1654136844f04860ffc176852304821d0c336800d043e24ec3da80f9026600a4421892f09fa020201ec11d0012133c49d87b50252049c2b4892b126a134c0af8177126202cc357859504da090c1ff82ed048203e403882a9036a00f208ec935126200a411e8643125e000c232869f106d03e6038837f02761de2004c93d0012134c49940b389a624ca004c93d099e0022048c605125d0026004892b127a148c49885f70d5e0e0c2bf893512761ed4100854506e60bc410584d30b2a00f430580b3127d00f649886af0afe17dc0ec892b126a04a40958127127a134c2ca826d19b224ec17583ff0d56113c29188b303ea14bc120892f007e11ac1ac869f0d760c340fd83e90582243c26584c9007a07ac497893b0f6a06bc0a680950362084c4978d1918962d2404a8b8500160b4c38a85b318be16e46588bc1121620b42098b99158203fc34d881f0db21ba411d842712761ed464d85cd11d21eb465c833316922b0459b88c9125e02542098bc1170a2e6407f869b103e24ec1008c4b126a03e408e835709561254256835f0512166c143885501220a6c2bc4333998a0ecc3d180a10cf2166a109c2130692000c0ee429b827611920fdc93111661562004c935025204ac093893d05d624ac1ff81d9001224c4459852f029a148c2fb86af07061aac2bf8095083624ec3da82010a8a0dcc17082f10996094c48780c3099207ac0ca81fb125e00fc23583390d3e1aec186829506920ccc18c83b30dda0244232813b104615e410b829a873f0c8c32986de873b18242c94261966a165a12dcb491262138412d41b3836609820eacb4b126200940ea4399969624c40128b8505a5025604a892a836705640d9417f82fe24fa0e6c1cd127d06360c6893e832b065449f411b823624fa102c205127d0396072893e83bb077449f40af815e24fa1cac39d127d0e46478893e85c30b8449f4249849224fa1c6c3b5127d0e161cf893e86fb109449f416f82de24fa1b4c409127d09de13b893e86c71a0c49f4351893224fa1a5c3db127d056e0ad893e8013002449f434588ea24fa180c301127d0c5e1c2893e85e30bc449f427984f224fa134c269127d0c3e2de893e83cf079c49f43098fb624fa007c00f127d0b963b5893e85bf1d7449f42db8e7624fa167c42b127d0b36384893e8577199c49f42a7877624fa142c48d127d091e473893e848727b449f42378f0e24fa10dc8eb127d083e332893e841b1e1449f420b8efe24fa100c827127d07fe331893e83f30a2c2998715024202f40128b8481bb1fe41c0809d089608bc1be80dd0e2507ce49f86650f0e12220ecc15909ee24ea0bfc93d004e24c435785e90bde13a46308c4b0a5205fa0e6c1ad032a063649885e908ea0c3c0c68066832b24c42f486af127a06b45e086570cca197c33183d3170a11d45cc80670a4214bc20986410706182c30686030c122cd41de830710de24ec0ac8827039a24ac49885e9054e23643578635104e1c1c2d48155035a2f0432f865708262e140908b990d36207c5a4836312161394558828b0b86139c21f83730efe07640ca8743076204ca0ecc15909ee197c32b877f19b20dcc658882708262e645c289310a5a2d240d68bc118c2188c47985150d4e1eb41b581d918c2336449584f107622b04184842f19721e8c1ba8d2910aa13020ecc0af126907361ef8851098106360c685d70c0610b20e4c6030c6d070e17583ff00a206d61548842835b134c49e415782a6055c10d41958bd21abc2948615116618ec2c9880d001213bc49a82690a16079c1cf83d30e76019c20682430c16182411e838d0db61bac2a587f1082e130a0c4c8e909d21b6424a863918c105fe285839e82b3133c49e40b5816a0762099c931125a1abc0bf412387922f04249841082371ac41ca4113831224ba087c21916922f041b38410820f149c4568609070503ce59a8b491562091a059c93b11b201c431a8470815f24ec44f83ba811300f449a40838166011c010892f01e6134c1f784cb1266133c08781eb0cca198c2b48083125a02ec20f827f02261b243398059020e24ec05780890be205642ea8041126a) (q (ReplayFast.packedGroup 6 0x2cd437f892f0a5a1a34259893d01720b8c2788c61127634641c7804b06f224e4105817507ba0f440d68b8519622e6438a8bc103fa043c132839f1216125449080910476326c2cf806f06b632e40a98897019e095c3b1404b80ae24f449b82e3127224ac5a48b350dfe24c4497852d0d1a1664259893d017224ec03c83a10e2a104c07d8b8517321a6c18d8361067607ac04982350d9a092c1c78d190bd2318410583dd075a0e2c0d68cb1097601c45e081fd021e012c114822b0dca125449081331936312c0ca876d029a06a40378443006e060c11e4099804224f203cc38f05ba24e202bc92b126e015c03c893d00a20b8c24289751276108c2b282f30896123c04c83b5127101e649e8079014a24ac05c8937004e24e2052c92b126e1214171827f00ae24bc31481b908d600fc1338687027224ec18a8363065e0de41c080b501261a8421180a501ee040203cc92b00f2106420b8938883324ac05c893c882f24ac49b842300ae24f40288485004e0bcc0dc821e849f093c27285e103dd07163d181c4882b1ba4126418d85fe06320e6c2ff03990b5e17f82d683e70bfc0f9427985fe09e2014c2ff0051079e17f81e682370bfc08d417f85fe05fa102c2ff0409039617f80e4881f0bfc34b425985fe0962206c2ff0af5102617f825883bb0bfc0ee40af85fe02ba03bc2ff00ed0e5617f8394826b0bfc09a893e87230bfc1c8440585fe0b82201c2ff0a8d100617f89390ace24fa174c2ff05d10d7617f835d127d092617f824881cf0bfc07341c585fe07121c6c2ff07190ff617f847287f30bfc27b43f785fe10721c2c2ff07090df617f837c851b0bfc14643f585fe1cca1f8c2ff0e810fbe17f85fe827f0bfc09f43ed85fe15420b7c2ff02dd0fa617f871d127d0da617f836884ef0bfc13b436385fe0d8a1a8c2ff06a10b7617f82dc874f0bfc1d3434b85fe0d2a1f1c2ff0c910a4e17f829282b70bfc0ad410985fe04221aac2ff06a90d1617f834480570bfc01543e185fe1512180c2ff0601026617f8098862f0bfc18b42f185fe0bc21efc2ff04d105d617f8174861f0bfc18743dd85fe1c5a1edc2ff09110f5617f896086130bfc18443d385fe1ec21e8c2ff0a2d003e17f800e85cb0bfc17242df85fe0b7a16dc2ff05b50b3e17f82ce859b0bfc16643cf85fe1b9a1e5c2ff0e710f0e17f82ba877f0bfc29842a785fe0a9a1dec2ff0c390eee17f8402850b0bfc14243b585fe131a1d6c2ff07bd0ea617f84a0874b0bfc21b406185fe01821d1c2ff123908de17f823684370bfc10d43a185fe0e92107c2ff041d0e7617f852a841b0bfc106420b85fe082a1c7c2ff04010e2e17f87b486ff0bfc2a1437b85fe14ea1bac2ff0a710dbe17f853686430bfc25541ff85fe07fa07dc2ff0e4903de07b80fb0641049e093815e806700cc495424d849a24e21b5cb851732104c0fa43578caa24aa1a4c60f0c0e14f20cac93718c2065219bc6450c7a24bc1338464853f0a7c03642af869e138c09042ad925a16045618343055a192c59b4195926a312c2e24189966a2d245c281951192189c0c481ee847331845c28b49001632c4157810b06c20cec1fd82390b690b466588939193623d4098421788020fea0e0c92f087a07040b4855e83ef15242bc821708de07dc16888a88667180c30584c082ef24bc3108176863320b45c2861f082210042214273899a08ba135c27306f6173c0ac426584d624da0f7c265127101165c286e9008a07ba181cb4b079224bc59b82fa80a72e6402942ff899e24f217dc93116961b3c2e4426196960c420cac261125d063649e8027035a06540c642ef8086037a069c0d3102a08ea087c68b021d01ae17b806a85db32c445186a685af1ed40f9429b928e3122147ccb105dd0a064988025170a2d2c0fd84f904fb2b041e4427187f62054069426d996224dc14f83e719720f52123c3f706bd090e353823f9a321eb411ec35b02a505ce2968b99178205cc40f41539a5224ec68c844702a505f649885290d5e0e0a0aaccb118be0dbc22183fb02a9015649e84cf127624f40be85ed1266086c02a417d8bda24cc04a892b127a08f449689390486082c1b989430c3603e411b8725004a24c411f80b3126e015428883d9048e12ec14986fb077e24940be42438bda24cc49c86c3127908fe2f689331272009449885f70bea17fa11ec937127224f4267823c805317b45e0833f0052312211ec025126217b44998725092213bc2ff40538bda2f04012805284272d2418841fd966a0d9a0fdcb9908c107d634d881f0d322f020ecc69504aa113414c41b9925e099c09b8778836721ec2b9416b84ce06f4486415f98be3124101844302ab109c09141538bb6054a091c5db0245054e2d38158825324bc1338169007e11ac37141278dd2121c36c8c9d004e317a091c5bf02b1002649888b30a4604ac0938129001224f4010892f0bd6057c4988021125e17ac26984910a3224cc33d839c80130024267893c80133364004815502a6168c0a3843f012a104c1258b8516920b4c49888b30a4604ac62589351256193449e84d312662f04248857f0a5e09c435785f703b22e6438a85930b2a113c658890b09be048c296860d0c16180c0ca8b35077a317c087886f105a1b642e38557044a1eb41b5835f06ea34a442a88590981048e49a8c4b0c9a) (ReplayFast.packedGroup 6 0x24c429683f309ce2d24209807d12760fe41ea8cb11732058c27285e104e201640ad817480b32e140bc803b00be34643d6823f1972109c135837d09721e8c1de8205114500f64958ab1127a0ab42698bc1125a16045618c9b007a04bc02c8052807b24ac02b892d127a14742698bc108262b0c38f8ab10d4a127421080bb0b0200f45c283230ca6242c273893b07f232c415e809d035e0f5405a8b9911420e5c098886f01da08fa05ac0571256001401e893d12760fe449684210a3a02740d78d291962111c1c78d1915621a94561871f093a134c5e08b850ca60c8c48584e704ce0ab417a80bb00fa0f540528b9901ce31241ff887f053a06d427e85a4814b07ac1d7848e807b24ec495802512620e8c07d8095125a24f428e84d317822b0c38f8ab10d4a127421080bb0b020e3c37083d3196202740d783e303e604241f6827905e219c410d8313189202cc07c802980ae1c7c0dd8029012a00f413b8b37022e242c2738627064e09c41214099925624d41ff80bb125e25441338625007e04e4350822e81270f240638b4b0bd22cda02cc059126624f41d0839112760e3c173406f92660e8411b8491027d0166269893c80af3364002c93d000a0f1a026c5dd047d012e221823e802324ac008801502ed011e49983a107220fa41d4403787420e441e784ef0491008649580bb04f20bc416d89350e2202da007c7ad04d50016002893b06aa24e2002c92b127a011c49580fb0742104c0378b49170a0b4c38a8b99004224bc59a86ff0d3a1a6c18d89310a5a00144968581158603cc0078c4b069a06441b084e7006e318436c8935126e13c420a8d190dd2013401d835b196223242f481eb127a012c04c404d92760f7449c4037841e07fc2b4803700c20e9449c85d3127500ee112814f051d00de49580fb0742104c0378b49170a0b4c38a8b99004224bc59a86ff0d3a1a6c18d89310a5a00144968581158603cc0078c4b069a24d40c8836109ce17a40ff820f1a3224f42c38037126e317c2b485090db20ffc55884db0aae0934026835b007601bc498803708d900ee4958cb1173216042098ab109b624dc68c893b0176134c01d8bc1022a0f9c65c89391936091447a859d054609aa026c92b0b02136c0f784490126045201bc92b01f60e84209806f16922e141698715173200844978b350dfe1a7434d831b126214b4002892d0b022b0c079800f18960d3449a893d09e22ac426d83410dd200dc0f7844905aa134c5e040378bf624ac07d83a1082601bc5a48b8505a61c545cc8021125e2cd437f869d0d360c6c498852d000a24b42c08ac301e6003c625834d03220d84273893509e2161c10781ff009a15a455884db0682105468c835b0a4e17a42848cb11272326c4748cb9006e082c0378931004224bc2f48587041e07fc2b488ad000a24b449d838f023622cc1da83f7035a214c43180570c22095402c4037926234a4459803708ee10fa049c4d3178101364958587001e24d407d802100de24c4497852d000a24b42c083a1158603cc5a48b35119217a40f5893d0172012e495842305c611f411684b905961e5c0bd804d06a611ec07a80dd050609d436083cd080d00de68c893b112e1c6c2ef815911861502007c93b004224bc44f820f03fe10c403789310bd20e3c01b858500c2143449c820b001e1f9c37083b507ee06b413b821d0e7a081c0ec40379276008449786d505be00dc49c400580de24c4010892f03fe083c49d8005086219a436a82df127200de49d83b5109e0b92002c93d126a0bac0378b49074203ec5c28413173200844978b350dfe1a7434d8093046608d4025892b12760e8449c820b107224d40378931004224bc2f4825d03fe083c2b483ff097a06b41db80b5029a110400280bb01de036c02085d3060d0016495806f004224bc49c8931035a2d241d0819101f62e14169871508262e6459a86ff0d3a1a6c18d83611896137c64d836b0c4e09c468c80830682093c1ad84e917822ac404982330a5a2b0400286b705aa00dc0528152809724dc1bc80cf125624d41ff804a819f2b0408588c909b202e4165847d08360caa05cc93900de2d241d0819101f62e14169871508262e64010892f166a1bfc34e869b06360d8462584df193606541388d190b5a07bc1ad893b071602642048cb0800b01bc00281ca812701bc4988021125e17a43578093029a02e44598570817324ec49c838b193601bc5a483a1032203ec5c282d30e2a104c5cc8021125e2cd437f869d0d360c6c1b08c4b09be24c42968d19126e31840ca82710172008449780a5127102e620481ad19622f040fe810f06320d6c04c40b592621abc2f482b90772180c304835d060d029649d838f0149024e49d83a11272082c41c838b1936312c07d841300de2d245c282d30e2a2e64010892f166a1bfc34e869b063607ac68c8931044e08ac25e8093158231840ca8cb10216232411c84d908860d6c04c838f1272008449780a5841624ec1c583e100de24c42f4885d10c6214c0d6842d06660eda04cc935126e13c40a981ad1782033a049c25912750086010893c80b324ac03783d7126217a42db820b086618fc2c780590219020e497852d170a2f040fe849480f3147c2ab406f925624f4010892f010624dc013893880af09ec13f8299020e24c2025c92b00ae2d2449b89310132)))) (q (q (ReplayFast.packedGroup 6 0x17e40e38382804f189c2f08c4909ca1574041402580ae24ac00c8d29127624f4223841b1962005c09d800d17822e140038b4905a602ec56083c90646242c3298931126600a43578253018a030449c838b1936346405f82a900020b1426583b30992103403b82d7173207ec338822109ce030c29083830c0624bc59b88c901ce31244a8846508be07840ed81d70b1a08c200cc92b127a106c00b80c105ea00344998029000e24c4357831f00320aa449580c1127a0c14003800d126600a449886af002e106c17a831f00321b7425c82cb027624ec49c838b00c60b5c055822f0896050c3fd887b011624ac1828007126224cc01486af04a6031406080bf0dba000416181050ece15240f5833d042a03440c34019925604ec49887eb029224bc2fc80c30c060e0a00bc92b00ae005c658800d17822e140038b4905a602ec56083c90646242c329893b12720e2c64d893d126600a4498840d03f6139c00c892b00ae00345e08b85000e2d2416980bb15820f24191890b0ca624ec49c838b126610340fd84e7002e106c64d893d05ea00a449886af004a14b42f480af018624d462586170c1618d4278818907060b4418f823e804b24ac49e833d002e106c49d893907160bd400689330052001c49886af125e1aec2bc80251a5217f423e8305063e2154081843c804b24ac02b80bb1582001c5a48b37119200345e08b8505a60f24191890b0ca624ec49c838b126610340fd84e7173224c4062802900ee32c464d893d1a3200942fb82db0056000405f81b91892111c073402580ae24ac05d8ac1000e2d2459b88c9001a2f045c282d307920c8c485865309ce24c40628933005201dc6588c9b127a1abc68c893b0086083c22380e718963124398872303720c1c00080be80330a9c228855306ba24d462586bb09e2189c49783fb0a5a17a40c4818d109a08fa00bc93b07f224e2006c4d31279001e0068007125e24f40138938801b24cc269893c800f24f4495893912761aec1c58165004e05a4133838f000e0cf4159892b12760e3c49c83f9001a1aec1c582f5067a11642a4805f0365001e49580171256132426582f708360034269893902ca009c49d8047071605a424282f5000e0dcc15481e9026e03240a28019125606f401c816904ce032422c8782803311640bb818f057e06740cf82950659005e264893b1272059416b83f90996106c013800d022605a424282f5000e00a4133848102ee0afc1d980650652063c2af81e70276010433883170df62302006c92b00ae025c012841b05ee24e449d816507f206bc658838f09961b342698027008e2cdc37f821108262e1405e8b990cea2f0448583610716326c052840f10ca00641b981370962132403582c5069e0ecc0fd83c509ce04a40988c490c4e090a003c92b000e24d449e82f5007e0ffc235830d066205a449d81651272009c0c582910226025c03583f9001a132425b400780ae24ac49e84d3178200945c2839902ca24e401382970646242c329893b008e07ec27386bb0716013c0b4848505ea326c17b8073002e1b34003841b0996025c1fc838f035e02946588865026204ec09b8823047e132418087af00d60e24176887b0152189c39b8c49037e097a039c92b00ae24f42698bc1004a2e141cc81651272009c14b83231216194c49d804703f6139c35d838b009e0bd464d82f7089e0fe41c78073067a11ac2a48c4910f6189c0a0827105da08bc02f87bb047d01ce4958057127224f449d802502ca0bdc1fc8cb1089e34642698bc1170a0e6401382970646242c329804703f6139c59b804f02d20bd45a58c9b0d9e099c2408177114604c4213805f0f7634a403981ab03722b0462488c90c4e125417684e90f5a32e40e2407380ae24ac17b8025089e24f417a8939127605941fc805f0f76134c5e08b850732009c14b83231216194c02381fb09ce32c464d804f114604c415f841b055201ac1d980a301d208fc2ae86ef05d9017e49582bf08360bdc06482a900d60ecc065881c80b324ac0ff806700c2035c2ec4007800e24aa01ec20f055500a6495805715621a94561871f093a00a45c283231a3224ec01e854d127a06ec49680bb0b020af45a4893919360d5c02c839d06fa0bc42698cb11a5231245e083bf088e16cc485825b1732139c07340599256015c49d893d125a02ec49c838b057a2d241ab8c9b126200a4227809d15621a94561871f093a2e141918413007a15340dd858100fa0d441f0839117320dac07881e3063601641b084e70bc209c4039892b00ae346449e892d017624e464d82bd16920d5c55886a500520e441b58ac30e3e12740dd8b850646104c2c08b9901e20c6c1b084e703c601642f08271084e24ec1c58931089e00f42a6843b08720dc415284d3125e2cd40418bc10a5a05e402f824f0f5a09ac03682d518961b8444f804c80e7134c1fc8bc1001a07a404a82a5047e01cc17682330455025602b893b07f224bc59a852d02f2014e01d823e805324ac012893112760f642f68bc101f6025401e854d127a2b0c38f8ab10d4a127449680bb0b0224e464d83f50dc232c40ba83f107de0e9c13c837d05e2014c2fb821b0626312405980f900510166272886f09a62f0201ec939193624ac02b893d09a62f045618ab1125a160438f86a5093a00f459a8117121606ec1b0892f004e) (q (ReplayFast.packedGroup 6 0x1e9c205402780ae2f040068007169212cc5c283231216194c0fd84e7173224f4004892f00922cdc64d8d19127632c420d8027158202740d78d29088e00a44958005127a0bd41ff81b9036900a6624836701cd009e4958bc1001a001c5a484b3170a0c8c485865303f6139c5cc80091936004c00a86b70e9e135406c849509ca17840698ab100ae00144958d19084e24f4004892f00922cdc2098b850026005435b874f09aa24ec0038b4902f223a401d87ad047e09ac3f5806d05520a6c16a4025925624f4004893507fe0ce200bc82500b1003600381208013003449c8009002e006649980fb127600a4003893109220f641494017871e24ea004c057127624e41c58c9b001a24cc0148bc11a32001c5a48b8505a6002c013801704820e3c00d84ef0e2a0b6c4858361004a137c01b81fb0c4e002413884268013015c495800d126624f449c893b0716009c020801704820e3c003802909de0b6c0128bc116922e14169801b0e2a242c00c8d29001232c464d8d191262189c17681ef0806094426884e902a2168c24a808301b214745604037800e0482012cc4b03ce00aa00bc92b00ba002402380411962009c00b800716922e14169893b12720e2c64d893d001a24cc0148bc112620e3c00d88b30e2a242c00c8d29006e0f8425d802506da0aa424781fb0096189c6258c4903ce07340dc404b99620bb43538233027a0e4c66240259256001402b8037000e2d245c2800b17820b4c49c801b0e2a242c1b08b99126600a4277893b071e106c64d893d1a32251c42d893518920c4c16b82130df6137c20081fb166e009201bc0051256015c0038b49170a002c5e082d31272006c38a890b06c22e644998029126222cc64d8d1906e608344a381cd18922cdc10984df03f600961b380e680330014495800d1782001c5a48b8505a624e400d87151216009c499802909de24c4459893b071e0024020841b1962005c1c58c9b127a1abc16584b9004a0f841b9820d046e0df44a383ab00ce19c45608c49013e0f242d581fb11ea1cd2004c05712560104227841b000e24c400689330052009c294893b12720e2c49e86af001224ac0208027000e2d245c282d3127624e449e800d126600a45e082410096013c28e812115820c8c329890b003200dc0fd4009801224ac0208cb1000e24c400689330052009c2948b49170a002c1698c9b127224f43578bc1009e016c38a890b06c201740fd84e705a204c41fd88a30c4e04e462483370c620e0a004c23f00960b2c25c87bb025617dc2bf838f004a22cc00483e1087a07342838373029a1fec07580870116135a02ec939127a0034157893280b700a449d8007006d00660208cb1002e2e1464d8939001a24cc0148bc1000e2d2449884e705a20fec0a781510d8e189c2f085a31892139406c80190929013e0038b4905a600345e08931125e2cd40fe852d0242043c28986531216139c0038931001a24cc0148529125e17a435786151962326c49c893b05a204c41fd814702a20c9435a84a30c4e22dc34a805c8097015c49d838b127a00a4003823f071e009427782db07c1011e223893a808324e41fc893a804f00144958c61002e001c5a48b8500160b4c49d89390716326c49e82f5001a24cc01489310d5e2f0400d871512160d8419d802706e60e7410682370ce2106c4a382cd10b624d462483130dc20abc020847d05960c7c1be84b906560ecc03183ab01d208bc04f838f004a0e0c17384a903d619f4497847909fe02340c284be804f015c0038b49170a002c0068bc105a624e464d801b0e2a242c1b0833b18c224ec1c5893d126600a449886af1a320e3c1fc83e11962009469480471256001402b8cb1001a2f040038b49170a0b4c38a890b1732005c64d893d04ce009c4a3846b007e132c264804b000e0482025c1fb0d36052c4908217047e0bb4353813903a613f40c94027993624f45e089331892009c0204047925e2cd404185e9021e1394048863504e2011a020c057000e2d245c282d30e2a242c4168cb1173207ec34d814b042e012a013c2af12710096495893b089e106c1c7838b05ea00a400389310d5e11f4429885d10c60c7c21e83c102da24bc35d85790a920cf4137839b00661eea00dc933074200a449d8007126201bc1e5401992560e841c8893b07160ffc2028374802f24ec1c7893b12720fe41f5892b00ae001c498800d126600a43578253002e04ec01281e50e1600646948cb117822e145a482d301762b041e483231216194c49d89390716326c49e8d190996132420681fb09ce013c00d80270a52146c63082d10296011a013c057125600345e08b85000e2d2416980bb15820f24191890b0ca607ec2738b99127a24c449980290d5e094c09d81e50e1634a449d84471962326c49c8d19004e016c06880cd15622b5c02084e108be1164073826f189631242f4813505fe24c42f4893b040209a437087b512560ffc1c184a901860b842a281f10fe20aea013c0571256106c6588c9b127a00340038b491262228c1178131057e08fc1d982ed1212032c013401b92560794003801b046604f40b087610362044419084af095a0ad41448453024a0a1a027c0571256106c6588c9b127a00340038b491262228c1178131057e08fc1d982ed019603a40134047884e100a020c13d03ca24c43958435125e) (ReplayFast.packedGroup 6 0x7e0098b35018e07ec2698bc08037005400386af007a0e3200cc01507220e841fe400f8026001c004800d00ae326c49c8b9903f6039c0a58c4b04e20d1c213859f024500064958005002a0034003893912760e2c269844f07fe0b5c1c7800f125e099c235803f0d7600044958007002a003c497803f08d6099c49d838f12720b5c459801910aa214c1d483ad03fe083417882db0ce224b429386af038100062bc8549027609bc31884650c5219bc27e8001128624b4357817d0b820b34033864703ee08843988506801f000c2098007002a004c0048057127224ec1ea8b9903da134c0fc8bc112160ac41c788b30716346400c8c9b0a5a17a4038800f0d0a24b456085290d5e055c55885a301aa07ec0a58271084e006c49580090026000c02b8c9b09a62f0406a81fb029624e465886e10d76312c59a844306861eb424a835f04d5006e172885510a618dc1d684a9041a0b32007c0070826004c495800d002a002400180570bd224e449d83d5173207b426981f91782242c15888b31a32006464d8cb1169204840fd814b04e2109c0078007002a24ac42a88530b6e0eb4178892c801f0b9437086bb1896020c221835f001d006600c893a802f005400386af0a5200f428580170441006600a892b000e22cc49c844f07fe0b5c1c5838f0032006c0b685f50bee17a4318867105b624bc09d897f0de2079c36b837b08d600fc2bc855f06960204428824b081e0d9200dc0030826004c003801512720f545cc81ed09a607e45e0890b05620b5c2238d290036007c20980570006004c00a801b003224e41ea8b9903da134c0fc8bc112160ac42238d291936008c00a8007003624e416b81e7004a0da408f40258826004c0038009002a000c002892b00ae0ffc49c838b071e006c0f3801d12862b0401f846b04ce14a400c83d5173207b426981f91782242c15882d71166326c6588b370382031c2e885d703f61bec0338221029601fc138843f0d4e08fa011cc4b0046001c49589390d7614a41c7838b1166134c012820d06f60b9442883490c6d009616686130c2e14f2011cb371a3205541a781fa803f24bc59a8369043207ec00f8c4b03ce1bec334401f8006015c64d8d1902a9007600a800712560dcc01582410a1606e4154401b800a0054003892b003224e41ea838f07160b5c1ff892d0176107c13c894306de07a41bd883906da132426581ff003a11ac01f86bb09fa006c0f38221041209042938721055223f428087f30fe20f0a00ec0130826000c02b801512720f545cc81ed09a607e45e0890b0562111c6948c9b125e2cd40b9801d001a002402b8013000e005420980031272326c1ea8b9903da07e45e0890b0562052c1388cb1068e25642cf823e803b312c68c8154803724ac49683ff0176099c01f86a108d60bac34f830d0112008c139822a8033000c20980130012015c495801512720f545cc81ed09a607e45e0890b05620e2c64d8cb107fe09ec357810d125a2b0c05d841f013a09e403a81e91072088c03d81a7114203fc09881fb02961a9c11f4017800e005445985e90bae072418b40159266134c49e4013970a003600180548013000c62f4007926e000e49e84d3000624ec49c838f0031000e02b892b000e2d2400684b3001201f449889330d5e2f0449e84d50026000c68c893b170a0c8c329890b003a030405d8253158200544978b3711921044273893919360e2c35d801b125624ec49c838b003a02ec0038015125e24c4004807d018a01dc49986af04a625dc060893d05ea11f43f580bf07ca000416384a50a52007c495801d017603140038015127224bc49e82f508fa1fac05f800100120f9416384a5126201f4294893b0d760e2c49986af04a625dc1ce88130ac60c7402187a9002d007e0d7809f0cda13fc3a18747003e24ac000892f004a002403e800712621abc49e893b041e018433886810a5e164c0ef84d7071e2154446401f8922041416d81a301ad006e694844707f2006c6588b99092a106c07384e51892178419a81b908d6157413880bf0552028411f84cb07661a9c2648cc708aa1f140ee40159256001c498800900fa007449986af0bd2030c00a86130c2e24ac49e893b12720e2c35d853c802b24ac02b8bc1001a001c5a484b3170a0c8c485800900fa007406282cf03f6104c05d8ac11732004c00a86b712622ac41cb886f09ca194c27389330d5e17a401e893d05ea1d3c26a8d1912762cd40bc8079082a109c49c8c9b012a23a420d831f03de05ec3d6826b00da0b54625850b0709007649c892b178200340038b4909662e14191890b0ca6002403e893112661abc3a78c9b004e00f400e892b00ae0094499800900fa001c49886af004e00f464d8bc1001a2d242598b850646242c329893d05ea1d3c001893b0836006c0fd84e7003e24ac0128009000e24c42f4807d0d5e14a42858384803f31840bd892102960e3c12b843f01a60fe426e823e803b2cd408784e7006e24ac20d8007126217a4004807d0d5e24f417a847d059600a400f801d03fe0c3c24b82ee806f006c04184e50bc2034c4958057001201f411f817f03dd00a6495841b12760e2c49e82f5001201f423e82cb02f6007c00e80df07fe24d444f80e50a161bec1dd8180804f24ec1c7892b127624f449786bb04ce002401c838b12661034013839d06f6))) (q (ReplayFast.packedGroup 6 0x24d40008b4b09a62f0400f81f91216312c41682eb07fe2e640f682b1003a153412080c100a200d45608459079213ac185830d03f60b0c36c82e510f6008449583ff04ce05042824021966a2324022824d007608fc42983a9006e0f82008c92b001e24d417583ff089e007c00e892f022606e4133816906b200fc23580850146062c05f821f01c600bc26481190336065c25b8068801f004c209893b125624e400a800700060fe42278447003e2e640f684d3178207e448582b1003a34640f3800f00c209043dd8d2900422cdc012893b002a24e44958029000e000c01081e7001e0184120820f03fe1bec37083f9003a15341ff8001008218a40dc8011125a208c15482c10a4619da012c34f0085008649c8015000e079c00780610a1624b40208020801f004c209892b000624e449d83f9089e111c00f8b9903da134c5e081f912160ac400e8d19001e24ec0038015127200941de804101ca24b2012c007002a24e449d86e105ca008401280e510a60f3a007c92f166e003c01f80330f7634a41a780438026000c02b8b990d360ba2008c413127224ec003892b00260024001805709a62f0400f81f912160a5c4978b3717322d2c01389210d9e0d1c1fc81ed0562007405d83051582232424a88f30aae1054029400f803a11642098939127624ac01480570012004c00183bd06e600742a6837f07f20474497816904ce2cdc2278cb1003e2e640f684d3178207e448582b10022023c13784830f5e228c42980430026104c0038939005224ec00a8003125600742a6837f125e05a413787af10a20adc1fc82d7166e079c6588447003e2e640f684d3178207e448582b11a3209040b383090d662b040498b4b1192003a021c21f014e1fbc56080c703f6171c11f82ed0296326a00fc015127200742a6839107420b9a00ec93b002a24e41ea84130026000c00480571272007449a82eb1896134c5e08d19173207e40f6890b0562326c021804706ee2cd40208ac1003e052c1388427001224ec001800d1272015c64d814b0db234641fc80011962110c5a587ad1192091c1354047882624e449d80570006004c64d8b9903da134c5e081f912160ac400e8c4b126a346469483f9088e00040aa8b4b03f6010413e4043882624e449d80570006004c64d8b9903da134c5e081f912160ac400e893505d6312c68c892f166e06dc0b48377013234a456083f9088e00040aa80c705f501064958005127224ec1788019038620e447e401d927624e40148015125600140208043127600a449580050006001c49c801500820fe400081d5169632c40f38447071e0bac2698bc11a320f5400e81f90762242c1588ac10792011c072892f166e0ddc4648d29001d011e49c893b00520054003892b071e01040f3801d089e0bac207802b0482142c49781b908d6087c1508176808724b417881c3051a20e447e4041800e005449c893b00ae000c0048013125601044978267068e31242698bc1051602f40dd833f0b72010c1ce804708fe012419e848300220f540fc890b040608fc176874d1935012649d8939008e010402186e1005200544958003127624e402b838f125e208c23f8d29088e0e740b484d31782346422b83d5031e06845a58c9b05fe2cdc37f8191125632c449b8c5f00aa2e14133895105a61d1449a8c490e2a0d1c19f890b0b72080c3a6815f084e07ec2a3868d0d8e0a5a023c015125600a449d80031272001c009800900ae0104021838f125e03241ce844f05fa32c40b48b37068e31242698bc1051602f40dd833f0b721b841c482f90d1e15240fc887b1216050441682030ec6011c49d892b12720054009802900ae0024624838f0d1e0e74658820d125e099c2698bc1048202b4019816705b601845608049034a067c463812c80930dfc181804d0b99011e10f834f03f61b6437486a7047e12e41644043800e00540148057127624e40018009002624ac020892f019205a41a38c4909a62f0414580bd03760cfc2dc83f9071e0a3465883e103f2113c48582fd0406010c11f804710f621e40a087630d4e1d3464d40478026001c00180151272015c49d892b005200241fc83471892134c5e0828b017a06ec19f85b9051a07e44858203008224bc0b4838f07c2032422782fd008608fc41684bb04ce1b842bc854902760cf41c4816b031e120c17681a1033207a437482810db1010e49c893b00520e3c370847f10a60e242a44041800e24ec49c801500521b8401080e5004a0e3c172885307c100864958009127224ec0148013002a001c00180571892134c5e0828b017a2ac43528323121620b4187892d00420d1c0dd833f0b721b8468c83f9071e111c172828d07c207ec15b8126804b24e449d80290026002400a80070006015c22383f91a520d1c62484d317820a2c05e81bb067e16e468c801701ca2d2c130828d004a07ec4858921024d005e49c893b07f2000400b8934807324ec003893912620fe4000893503ce00e201ec93b12720e4400c8237072900e6003892b005224e449d801507be24c42f483f900020da416b80170df6088449685270b76193c05b80bb04f21fc41ed83ad0cfe0f0a01bc1ff05b500a649d838b1271009e009841303e9009600983110645005e0038939035a079c00a80170bd20d12011c009000e000c02b88f30162093c3d6829f04d5) (q (ReplayFast.packedGroup 5 0xc03780008007003c5a48067000a2b0c07f8059000e00242698bc1121631240318931126a01140058b37119201dc010801f00963464558807100e61ba420a804f00de32c401d809d083e013402b81af193601fc01980030046038465c800d00da22840e7400d801a098a005c00f007100260078039125d00160078931000a005c4974005804a0044009800f000e0184010801f126200540228011001200144748c9a800b34640088009008a003c5a4800b00ce1c5400384d31782242c03a8415009e1ba40f7804d00ae01fc3f584b9013a0174002824102e2006401880fd0882050c451806d197232c401a806900550066056892a800b107c04e80490e92001401a80430f4e017a00ac9350002016c01f805f0f4e00a2009c00f1692019c38a84d31782242c00980648023003c4988037007a134c2484009801e24c400a800f1262134c5e08019000e007c008892f166e134c5e0802f1732003c4988b49006a0d3c013836700e60024624806b04121afc363804100a1002600488f2803300046248073024201f200ac93500de0002009c00f09a62f04090807c8023134c02a800f12622f040908011003624ea008c07d000231240394007800e134c5e04007803a003c5a4800b00ce2b0407f8059002231242d98935008a011c68c890b00c601e40278013002224d40078ac101fe24b403e8019000e2ac4006802d1255004e03986e90076013403f807b0072004c49d893907aa0052009c053166e2e64558801302ba24aa011c0231275006600c893a8007000c04d407f84d624ea02bc057047d001600281b5125501f600981fa80f7000c02b826c800f24e400a80e5000d01e600182028017004c00540778006004c281407580060ac2039c0090db101c600981d080df24e41fc893a80db015c3d1406b80261252034c93b02de001a033c01305a50196004892080c700244164061927224ec35d892a805300a4205402b805200ac00a405f80520f8202ec2d91255016e49582f112710166009832280ab0c3c49c4053882621ba028c0291049013e02b8426809b015c3d6404b8b0224aa024c44f1255011e00485b8808b0d1c003404392560a1449d403f807e24aa020c387127100de1d08014806b0e7449c402f92721b8449d4025871e24ea010c2671255007e05d892a803b24e41fc893a802324e449d800f12620fe4000400f882624ec49c80131256015c0018d1909a62f0400e801f173207e40f6890b05620fe4223844f001e24d46258001169600443dd8d290042003c020893480432b041e481fb02aa326a008c003082624ac00980091276003402b8029002a24e400883f9001e) (ReplayFast.packedGroup 0 0x49e800f1262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000000000000000010000000080000100890000000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000000000000000010000000080000100890000000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000000000000000010000000080000100890000000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 84, 87, 91, 100, 123, 156, 231, 234, 250] 0x4000480000000000000000010000000080000100890000000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
