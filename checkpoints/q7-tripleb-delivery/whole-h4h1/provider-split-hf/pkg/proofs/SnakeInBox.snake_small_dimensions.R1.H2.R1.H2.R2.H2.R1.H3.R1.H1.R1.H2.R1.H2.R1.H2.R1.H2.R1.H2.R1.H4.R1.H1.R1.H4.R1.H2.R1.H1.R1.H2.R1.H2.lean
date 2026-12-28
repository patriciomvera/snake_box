import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844f891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e23c4580f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61b43584b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb2d5e2ba)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x20220438861) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd259d338)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1508f0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0xd219c32829) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1288a0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xcad8e240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a228448889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43282d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2023fc60881)) (.fork (leaf 0x15623c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c828)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd9dac248)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219431845) (leaf 0x133836)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e42c839) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe2dbe37a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758723e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x14620c11803)) (.fork (leaf 0x10d18f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12f82e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb6d66234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f4768bd)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd5da4346)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe7dc8250)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c728c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d8aa)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (.fork (leaf 0x15629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43a869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x102145) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e27c4780f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfbdf03de)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb4d62234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d439835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac678cb)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f43d86d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61dc39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1541a815)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x101dfc260)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21bc3384f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbdd742e6)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7)) (.fork (leaf 0x19a2444688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdbdb024a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba354668c5)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021c436851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf63ea)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b43582d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d439835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd7da8248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e4748d9)) (.fork (leaf 0x2022043f841) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2644b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6704e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844f899) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1348b8)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844f821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x106a0b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc4581300)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61bc3582b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123816)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x13225c4a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c668cb)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcbd9031e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x340580a012223846010) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x130830)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5)) (.fork (leaf 0x19626c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf3de0258)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ea1d432855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e26c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10c611266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c437831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc7d8830e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7d68236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x19224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c264)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x129822)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128649276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c698b3)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10e615428)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1a433863) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x108a0f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10c145) (leaf 0xc658523e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d61ec35863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb5d64234)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1328b4)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c71863)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe75c7250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x126645274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf5de4258)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c1380)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021c428831) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc9d8c240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb9d6c236)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc78881)) (.fork (leaf 0x11e23445883) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023c4778ed)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd8daa248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043c861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e82c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x110619268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c48821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xc3d802fe)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfb5ef25c)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61bc35863) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb355f2bc)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x20220438841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc17827)) (.fork (leaf 0x114197) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe5dc4250)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcb58f240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023e470881)) (.fork (leaf 0x19623c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12c8a8)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4748b1)) (.fork (leaf 0xea1942a835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12581a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1338b6)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c31847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758730c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x18620c21803)) (.fork (leaf 0x11318f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c63867)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11b806)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b414)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac738e3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc05792f0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x10e18d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615266)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a859) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12789e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10616f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107145) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb5563234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x1422644a889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a62cc49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21bc2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf55e3258)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x108175) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xee1cc33863)) (.fork (leaf 0x17e27c4781f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668c5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021c434851) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xff5f725e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1b435865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb956b236)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7e881)) (.fork (leaf 0x1922a444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x114a27)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd85a9248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1ac3184b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023e4748b9)) (.fork (leaf 0x2022043e841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11e88c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10fe18268)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43b859) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc4d82302)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x15e27c4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfbdf025c)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb4561234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x123896)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x1422644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac668cb)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61d439863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x121812)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba1540e815)) (.fork (leaf 0x16625449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1308b0)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10a16d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf45e1258)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ea1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdb5af24a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ce12266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c436869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfedf625e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8569236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15226444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1942a845)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da39471865)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc758e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc157b2f4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6604c)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xde1a433847) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e434839) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d638c658ab)) (.fork (leaf 0x10c16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x12620c09803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfcdf23e2)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb6565234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xd5da4246)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x108e0a264)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21a432829) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe75c738c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbf57723a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x19a2b44680d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d82a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0xd219c32849) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xca58d240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xffdf825e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba56d236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc70881)) (.fork (leaf 0x13623445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd95ab248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10ae0e41a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb255d2b8)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2022043c841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeadce252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd1d9c336)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x79072)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844f891) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163e3c68a210f211636417883107a115d63ce8797082515ce4bc8761119a1e222b8c93312fd15a63f087e50825159631688310c1d158e4b88691140e1a2a2b0c10102060f9a2afc97309f2024410e455d89f212da2adc7ab0f5e0f422acc78f12f1155e03980e08aab381c70b449d893a31722a9c49d18b5154624e8c588a9f127462b454d893a3152078c0f116d9152e0788b6a8a9303c45b4454781e22d9a2a2c0f116c911a62348b5e8a8711a45ae454188d22d6a29fc46916b114f62348b5688db11b45a0453b88da2cfa29cc46d167914d62368b3a8a6711b459c4531894e2b7a297c4a715b914ae2538ada8a53129c56c4527861a2af224cc4991559145624c8aaa8937126c54f44c989362a72246ca8f099212345404511899229f2287c96b0b1d0a9e4b482a68a1b24cc285c73d10c114264b680930a0f0e8c079450187320dc227dc9710d2227f434744eb8c561a3a274c97908de138615182ee89bb1a4c30e867489b317fc300898a814b02941e744cf81ee25b225acc7118e60a9639f82a512f11276628800118a5125e0db8970809f25b4079804f01f1125646788cd12e2011c4bc4491906620d41e8447b919a21aa04ac09512e511b659a8439166d11a65a98b5502bf18bc4b8815f12e5119e5a189bf168903c65b0843d16c503be58480ef1615002e0058b1b16122c2c233800b0926129c58d80f1159e2b7c578800b163a2be4581446795c626dc57240f196162c2456289af158d002e26780f1094e2b842498ad3093a2b0c24c8ab308da11a423d8491092a119c0058e151c26290a005c00b14a1119e2338a5e892b12545344491892229da23dc47b150d11a62348a9688db125c55240f1894e124c186849909362bd457b8ae315ca2b7c5678ad1158a2b1c55f8aad153e03c4246846d14fe2a0453d8a6f061e29b2078ca8f15122a2c07884b4899f2be458344c9899229ac2128a6c899311b453744b58bc225b2253cad508762b5a249c30d093a2b02186c4a7096a124c246846d15222a4c5458a7f150229ec537830d14d912d624d8aa0894f1264557449d893a126c24b8aa2893b1264558449b9532000c54d4499954e109c554449788d2124c54a446988f611a4542447b892211ec53a4491892a12445334495892a125c7098e111481125e0058a4e892b119c52e449388d21234541446988f611a4539447b892211ec53244918922124c7088e0f147d124e0058a4c8923119c52d448d88d211b4538446988f611a4531447b88f612347078e0d147912360058a4a88f7119c52c446d88d22984236847b1c16382451c447b8016291a236c46714a911a6234846d1c1a382c51d446d80162922234ca5708cf25a4529400b92ca2912004c00913ea002a232c00913e6002a22fc00913e2002a22cc00913de002a227c00913ce002a003c00913aa002a002c0051336001a21ec0051332001a21dc005132e001a001c005132a001a000c0011326000a21cc0011322000a213c001131e000a212c001131a000a209c96b12ce261a1f3c96912ca26121e8c96712d6260a1e7c96512d226021dbc00b12c600221dac95100150ece471800a8763237400543af8e86001a1d6c741000d0eae38d8002873f1c5c005439b8c76001a1c1c639000d0dfe31a800686fb18cc003436b8c62001a1b3c60d00050d7e305800286bb182400143338ba2001a197c5c7000d0cb62d480028657168c00343298b3e001a193c59b000d0c8e2cc80068643165c00343118aca000a187c55f00050c362ae80028613001c2ad800485ab001c2ac800485a3001c2ab8004857b001c2aa80048577001c2a980048573001c2a88004856f000c2a78000856b000c2a680008567000c2a580008563000c2a48000855f000c2a38000855b000c2a28000855700242a1800a852f00242a0800a8527002429f800a851b002429e800a8517002429d800a850b002429c800a850714d400442758a660022139c531001109c6297800884df14ac004426d8a520022134c5270011099e288800884cb143c004425f8a1a0022125c50b0011090628480088477141c00441fd893a00220fdc49b001107e624c8008832f125c0044191892a00220c7c493001105de248800882eb0edc0044173876a00220b8c3b3001105be1d7800882db0eb4004416b857a00120b4c2bb0009059e15c800482cb0adc002414f856a00120a6c2b30009052e158800482930abc0024145855a001209cc275000104be1378000825709b4000412984d20022093c267001104961328008824705dc002412182ea001208fc1730009044e0b8800481bf05bc00240ad82d60012055c169000902a60b38004814f04ac00040a582520002051c0ad000902860558004813f02a4002409d814e001204dc0a5000902660518004812f02840024081813e001203dc09d000901a604d800480cf01a4000406580ce0002030c0650001017e030800480bb017c002405b80ba001202cc05b0009015e02c800480ab015c002405380aa0012028c0530009013e02880048053013c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d4c2c1856685e725e417782f3052a01741f3487f919e21e644e8a27112921064208a8c8a5714ac58944d589aa376a43bc4d51bb121d62958b149043208455c41bb83762b2242fc8c3113921764b9809304b208723e0c97b0e5a1ffc3e0485b912a226438987730acd1a2634489708ef31de44bb4853840a2704104484d9b6a23446db48498282048c1034075884e01d2421c43b0b6a1fe42e947e79a2e1f9c68c470f882600141f3470b986e098461a465b980e2f8c5f5464f998e1e7c66446478fe2262a31dc371136a0dea2ecc7070dcd11e623c88d912f11626024858912d914be456880c837f06fc4b845279226243c4c544a791a61d7c44a44938fc61f7c4c5446d92e608a4112446988ee05fc22b44678c8e193c1e8426192ea119c130870b12e1119e387896c868f18ec4bf4343828e1cda186c02f03350bd617a89788617197c33083d081fb10942b340f18cb6194c1e840a7814e04e41e740ef92da133c4d680fc81db0d1c1a189888187331c1858cc88017119c42180f108d212645a8846d0a5e149c005830d0926129c5988b1f16662b8c57c80ed15c62c7c0618ab481db2af456880ef15ca2b8c5908b1f158a2b1c07685d912d903be56f8acd15ba2bcc58180ef162d149e2938aed15f22c02297caf90a5e2c0c58c800b1665210e3318b7a88cf2e3c5c6884316fa119c5bf484389322d342a1854b0a77198c5bc44998a76210c2958b19093214bc5824843965e14ac5898b0916162cb459089b9163d14ae24c8af91601126e2468ae8893312342938aee891b14ac42188490932126c420848c9093208455d484383762b2a420c843108225b454485891515210e4bc8843108225b454585871511210e4b88a8b009a2a22420ca8900922a2a41fcc43000e311241ecc7f000a320241dcc8d12ee20ec64682c7191d20ee4bc8755191d20e641c896d1a8e0ea46a248399a8a0e946a344e59b561cc46d644d589ca375c26a8dd489cb13944bf48359bee11946fc45319bfe0024700452f8a4e2bcc29881bb09262b3a293c52f106a2084293483583762b32410cab500fe2ada331cb6f12ea198c5b8421d843a25ca0ddcac5012a2b1a0dbccc119aa335c6638cc919762794658407580ea01aa054c971036e02a40dd481f88760f9a408c29b058209da407c7fd0ff6262a406c89d1452225a401cd8b085636323fac8ad11351fb63a888ab11351fae4bc897111a616643f587390f7d1fae3af87888f7f16641e846d992e21a2c1b5832b08251b5e36c86d70b6d1b763df897a86d725c4343836b0d151b6636c86dd0ae91fa64b98225043a022c1f38235046626223f0c9730e921f2604583e68f7b345c68c834b0fee25ea3ddc1e303311ed64bf88fd14562412113c22712e51ea6051809d04051e8e44b8a11113d12f625e897e8f4325fc499882711f9052619a8149067519c6338896e8f231d444bb478f83ce07a41e7478b922a205c483477f92de05fc3b4c96f027a070c0d04763845604f4104476183d201aa3afc75d0ebe0f42025c0b512d90126025804912e10f6e20f842107cd0f661ed83d9079d17c63d187a9082517b64b685f1065e17b23adc7c112f51d3626883c309851d2e11582248e93087411180ab0e8f08b41f3474580fa03823a1c24f0dd11d066c588751b191cfe3f987f908251cde10189a5040d1cc645a89768e5704fc2d546878d0e25c22c5c421027e1022025c04b0b1625e2394c6ad0d52262a355c6ab0d62262a336c97112f219b423b860d05de06dc0a280a907cd1c8e6ee85031bbd13966ea8dd709ca24744bd47218d1e27e4346471b8eae20cc44b4719938606f22e6c8cd0b991c5e43b887913151c562e388fc8e2720ac41483d08e230bcc4bc470197562f0237fcbf704622fe207dc0fb12d91b963e4897a8dc71cf446b85a88dc310c44c446d592e207044e285908d9711fc17a46c78c32183a35ecdbf08b237021a5cd170696346235acd8b1b1a21ec43e84128d6703f44b640f792da26ac07b46a39202285c483468599d233fa305c64311a61d44305467f9aa2113c6a9467d91a62282333cde10ccd19ee25d84d28cf30f0c25c466d92f211dc17945ff8bfe37aa333c5ff1bd10c6618c897a874b20341d289788c7f18fc316859c8c9b24c4496898a8c7b1344260463b8982274425b4639928a24c4386895886ff25bc338837f0cdd18de4318a3510cd18d63258949113918ce1ca89788c63134425d462f8c0225e2312c4d70c3f07ac25e4319862e275c18c461591a62262306c97108ee1642305c89b146e2262211cd8b08463632272cdd509ca375a304c79313fa1e42300c9770eee28943ba45ff9bca117c6f345cd91661d442e645f791661d4432588988be71b1436183d08b8f1edc2e345d18dd6285c37845cf8c9622722e6c94b104e227a196c32d07a1172e29088990c9625d22e4c6431141171e3da83d0838307044b845c58d0e282434445b78f321e6c4c545af88261c9c3ba45ab880e275c20444bf92fe07ac25f45a992f21e2c51287888b4f25d44a4864b0ddd12fe26984be8b4722cc32188d30a271d4444c42f785ee25e2286c45f0a250f261e183c90a1a25fa2d0c4bb12fd167e4b8815d08e2125a2cec4390d7e185c307459b8d461aa42b4459992e218b4343459786920d141f345958c7e15922c8c1bb12e1) (ReplayFast.packedGroup 6 0x1c2c29f483b8e1620ea420cbfd182520d65fe8c188a7b14f45f3482197a22f9a373cbd117d914ce2998bc08a0b14145ce46bd97062e72331c505172d15365c18b968a6b14d44838d1c8a6b14d44828d088a6b14d44818cf48a6b14444808ce28a2312d447e8cce896b12d447c8cb8896b12d428885350a9a319a25ac4b519451446331851111ea30aa331c59311d630522c9c54511d22ffa2a2c53d11ce2fa229ec53d10822f4a29ec533106a2f0a299c5250cc62eb2292c5050a8a2e62282c4e50a662e12246c9750caa1c1c2eb86e684c7236c2c9419384c6064a0b1c50502c50a2629282888753123458783a910422c9a272c48d0a7a1af458844d589ca1352489c4e51225242e485891292c736246cd49619b0e366a4afcd891b3125766c38d9892b7359c6bc49599ace35da4abcd350aa1255668a8d2892a7344c69449519a2a349a4a7cd131a4d25366748d00929733ac67f49439986336249eccc519b124ee6628cda9273151c656449d983e127249bcc210939249e5f98c08924b2fd4605492197922f7248fcbcb17bd002e0058bb8923b002c5db448d923a1234575491d95ce2bfa298cdef0a61152e6f685308a8737bc6f9453b9bda37ca05bc0b71741132605b8b9e801702dc0058ba2893313245c340b7923a14ec2a58543016e12645a7491d89922e2a48cc4c9171114c66f885308bff378c2ff44d59ba61352489cdd109a921de6e78876921f373443b44e59b521392485cda709c91d266d287489073368c3a445539b3e154a2a8cd430aa1153e6a0854e8cff34fc33f88391a9519fe33f8d56920f3414482ccf11207337c480cccb11fb32d447cc4b5193d151e63785468a8331b42a0453f98d614fa41ecc690a7d20ee6328534896b153441d883d18c612d463a483d907a320a41dc83b19211276619849c8a5330c42944515985e145241fcc2d0a291c2e61485108a9b23d42a6883f184e1c2c61c483f907e311a47acc1111d72fec474cbe511cf2f3c420cbbf106b2ea4331cb950a8b14cc5c0453d964a0ea2299c8210cc6151429e8b47164614ca331c66316e5208658686bd95ce2bea0ddca7b0375155653c81ba8a63155429888351bf914c62988e048aab155435e88351bf51af62988e0289cb1af46de84e51b651af635e8dc68e931d246dd84e51b611d2635e8dc48aa7154c6dc84e51b5d154e35e8dc28aa3154441c8d4e8aa319fc6ad454f8a9e20e46a6454f8cfe35622a4c549107235222a4c67f1aa9151e2a38549096a31f22a4c83d1915151e41d8c988a8315042a384b518f5151e41e8c888a8320ec64b453f8a7e150425a8c788a8320f4643453f9076325229ac5350a7e12d463b453f907a321229ac83b1925127624e85350e16310229ac83f189d14a62a985290e1630fa294c83f189914562a885150e1630f228ac83f189514462a785110e1630ea288c83f189113262648549016e2d2c2a044c98cc62dda1d4c3a90a8e14fc29a8b488753198c5ba41bb8a5206ec41085150992144442043a5874a0ea44b646478e9225ca096c439030e055c09645b19a2e34643de86468b5b109c2d885ac902722cc2894481901a227424089789023000440840b188720f0409b812c80d7109c058808d00d518c6318897e8d8f10e436347ef884e02440354761884e1d82395c4210e551e2e3c5897e8e9725cc0a9874a8dc7113c3f788128c73109c039806a8b971b8c4bc43c987760f22004c0090c7111ee28f85ca85430a7c14d82a108f625e226ec4dd12dd159621c85648b2b10e42ca47898676277419e419f829a05a42034179887a10840aa81c3027e05e20cec96f033a26ec0cf44bb897625fa07bc0f701f518fe418863e8c1318244bc45d18ba225d2057c43b015d1a2e34589708d231a444b844b7896e25fa260c4c112fd1a3634689708d1f1a3c4b846778cee25ba189c31312f51c76000871c88bf117c49e452d8f1225e2232c4650a591bb637689748dd31ba44ba45d38876174a3e3c7c712f51f0e3e1897a82c3057c4b4816084ef000413b45c1812a25ac2e047c58f8a25ea2d2c0030b49238e22788128efb1df44bb458f8b1e25e23c9c79312f11e363c6897891c310e40964315862a25ea18bc31712f50c6e18d897a8773113c1dc48df884e01aa015c425005506f60de8970893f10f40bc445988b2127a0dcc1b912e1068e0d1896e91bb06744b740638006018a0ccc19912dd23660cf896e834306844b7460f8872183a110c22112e5088e1118972843f087c4b9426b800e09aa112c22512e50bc617889788ce719cc4b746758cea25ba3bac77512ed19be337896e8eef1ddc4bb48d188ca254a3bdc77b12ed0be617c897885df0bbc4bc48bd920225fa45cc90512fd22de0048958916b23f44bf46ef8dde25d2458c90712fd21d6481897e8de323fc4bf40f581ea25b2079c0f312d912e625c897e8dd7109c2d645f58bea25b22f7c5ef12d915be37889748a731bac4ba45378dce25d224dc0090a6d00ce01989770ade25ba05bc539016e2ca45958b21163e2be40848b09161e2bf424d852b95c602f457240b78a562c2443a8af915fa126c57180b715c9229e4ba86e9141e1bb20cdc19b12dd223e16082c9079d222606080bf079d221e4b8815303860702442c94d06e1220e5d28695174d22061e383ce81f303e44b64567884a))) (q (q (ReplayFast.packedGroup 6 0x20e6426883892b72a8c4ad4959954625622a7ca530a9d15465298d370aa12b565518d628e5f2a8c6b242818e5e0a044bd40e9820600c4074415b82b6238250cc975091a1c1c32b83d10baa14da02bc19b00ae06822ecc5d912e922a60ae822491471bfc60246df914622a44c546db8dbe1b6c20940e7872a0dc2072c0e7133a03923e2c73914b11f0e3e18a190f892b4e3d887b307a12b464b680b501f12b3e0a783e6912325ec2cb8318911b223444886e8959b25e42c288d70a592b2e1a7835713112b261c283768c3f25fc27c861e958f25ec1c2831894f725ec677834b14f52b164b984ff02ba087a4d2c1bb14ae1494380853311062e4a071c0e3134a039a104c077045a0822540c4e315012b0e4ba85390dde175c2f94ac19966335c55fccbb1936329255ec38506f12aee5518a531ad632cc6538cbb19ae339c67d8d0f1a4634c42a78d651ae62adc6b78d630cfe34bc68f8d0b19ee339455cccd31936236a55bc84d1b0a2a0c4b1891310722ad62ff890f0cce2a82559c5210a6d2ac65568aaf86162252556c74f0ea60f42521c8b314852aae1bd89df057e286a554c52112fe25244ba4aa78ea2226a54fc39506692476455889e8017295c48e8aa717222a9454f800a954f13240054aa583962df2551cd5d105a357a52bcb43028e2d1220ec41d12f6295a529ca5312ed2a866fa8530953f126405b4a9d91062dfa54dc96f005e117454cc14303352a5e4bd85b50ff21b7201cc039005a00aa4cdc1c3133527fe53989ff07cd2a564bc855906d615d2549cb2102122c7a548c2a3072a0cfa547c0d901a60c4a546c043151700bc0154037805a00dc0154a6988e2115a525c8ab14d1172645985c89127224c44888b4853b09f414e462787a203c43138a4a853b0a7413b45c58b8a25c2042c7290b4901b6042806c8bf7131426145f98bf617e44c54a8985862a1e1ca863a950b04841f3430186020f9a349c4f7098513764b786930c3a13744fb86768107020c0364a839b2a365c2118d7b1afd2a0603e8a6494ff35fc6c841d7974a075c5d34a7d91062e4c2a64a7b99ee29e66858d1e87532be41d445558bf216da0ddc555006606ea53bcca5197529d65d286a7174d0386072805501c129ce4bd807906920c620e5cba503962e9a538cd1706b63462537c96f07ce25f40188a0294db28c43994a3d947a25e2518c9790f3a28c2525c491149529ae4b8862b10d20e6c34749659ade35fa143c97b0e5e25941434a6991661cc452e896e94cf14ec2a54a6582860802531c4d3098529861cc80fb02921582419c83314b11cfe68b873f1a31297e3b5875a94bb050c2044a5b9166225a52cc71f0e39287e16282bf079d1e364bc878d143e1562305c8b30c15295e62f828118c1295613e83ce94a734e41c58d3a883b317c3978c608837107420d4a518e5a2112308c6110c1d045e5908b1f022e04741f34a4f8c1e0f42526c1d508b1292e1e886130c1d237e6878d2280db01b446f4a49808a26a2523c18f13111cce4bc857508261ccc3c94a45870a0dca193c66f064e19d2521c467112d28c65188978948335cc6c18d94947f0e7431d4a3d8e7a23343c94a3b921620e42ff890f0a76199c2a5441b8836262251cc8b30c86233c44c49df86ee277c1b94a3797aa2faa518ca31143e25e42bd88d30ab11de63bc8a190ef528c64bc857b11a61e32375c5b30dd5172e2c285ca945f15ac1e84a298b7e1baa3e3c97b082615a42da87c690c32174512815f10c128964b984ff02ba2172510c97b12561f0250ec4f912e5286e05c80bb079d282e11089c3044528261e8865501f9281e0fa81f3120923164628a05914a227a501c96f11ba26f40d149ff92f609fc1a2831a93fb1b144f789e70be527e632c85368c4b25fc27c862493eb14dc50586ec93e725cc1158153044d195632a865107a127c60c183ce93df192432283d093cf15ac07e49dd87820efc1e74745805e1d124edc3cf0f1e275a3b0c0b90ec1275e09a817b11c1275632b88d3112927464b9822d137f022c11049bb82be08824dcc6450d8d26de20985750e6a1e4a439c4f90a0622d20e9c1cd03a6165a438c3cf0f1e04b22dcc87110e6104a2d6c5b90b5926be13086ec844f25cc11289b1044d1c664b887190b2122061e288808e8b09243a2498d92f626344be8079063126b638286f50ba126a601780bb02fa00aa4cdc13f03411896312897e933325fc27c84b7132f07d40f983ce932b25fc26981ef0971264e13e82769323098429b498f8e0a1bcc376498d8386071c2cb4987830214da129c2530dd926160ab88e0930706644e3819a9303068c4bec1c3038e0f9a4b5c07d062525a632588b310191d8604880710ec114be325852e92cf25fc48a881d0de1241e2ea86ea87170e2c3ff897a920b0b2c16683ce9047208c41283d08e5f1cbc4bb49039a4634941a58d0b19da33da480c9750c821bdc377453f81d2269c07145159042249c6018841093a305c28a883b12722fbc29f8ca711b6250c602870b19a6239c3428c1b19ca33e42948541195232fc66a8ce719f6254468889571a462564698895d0a9e242c6b285ff1ae6150c6c185311b2a199c41c890e91fb35b46c048f99ada35f22a4cd611a7a152247acd1b1a5923ae6798d0c91d333cc68348e7999a338246dcca1196d1c2e6508cbc8a7f) (ReplayFast.packedGroup 6 0x33040db46178c2e2baa550ccf71a2225542c3895d121617fc5508667121e20e46ca8d83162a2ce45cccd2312062e5e3f38d02972b14844a484c0971f138c10048378e6220dc41684028c5725c431586970d1d2e365d286af174d2e2e4b885850e0e0daa580c6ff1801299e4ad8d7b0dce300460b883d194a32ec6688ce519ee342c68f867f0a8e360c4b18821108220ec46d88e711d223d46b88d7f1b2e20e426a85ff14ce199c43b855313ef36446c987411ad623e243ecd8b1b1a21f45804301998e3324061830088f31a44347804908f20bba33bc67713ee19d25c4c6f50dfa262a5c3c6b3068502ae11180ab043911be2378418904b209436346b3845e08a44c44087810e1aca5c2c6f30e061bba463c8a5118e2282360c6bf0d820f4253fcd6f14fd2e0e66385f119912e0602382ee96f7121421b889c96f311fc4bc4b7781260e6419a495b984a093c61140b792b602dc4e68b9a816f02dc5d949cd974a2e9c5c989cd17212c066c58b011b1912162428a4f919a25e2411c823149d180e28f8a448bfb25e414a833f02ce0bda101c5fd0c06104a093c201024e080a250c4e7094222e21e9c1e707a6056a5bac07d04922dce1008b71939e07fa5b7c96f006609240d14557879e286c2ab467992de1bdc33c4a8d830a2a325b6c5d50bae0f425b5c1c9038a262204cc2c706e501a604c809f00d202ba506c89f141a22525b4c96d0732013a5b3cb7f0d7a25bc5d78bb103962e442a64b6592e203c43434b638cfe171668f8d210fce340c474404d92e2233c2e24049809a01244b64b61892a125a2c0c5810afe0bba5afc5810afe1c425aecd910e9107560e781d50b2d2d6e5fb823d17f12d664bf84d3097124964928be317dd2d5e2e8853916ab14844bf4b5385360e5419a4959817a1ba2295cb090a560ea2397ccc719921e9c4bb45518aa21cba41fc55112b120f641f883c899313245d9495b816e2ed2397c72f12b5151e3978d748a83150420e8547195d2d462a08caa8d3f1504654454f9a66153a34ec34b12f61cfc34f869d0b611216467848512e126de4db89788cdb1834336475585661d522e4c8cf104e172214ec2bf053925ae4bd84e312d5266e4cd896e951b02cc54647c58e9e1f12419c7571065263e4c78974969f1ae42d98906935b26b44ba48ff92fe245440b88fe8c7b209c4bf882d0c792c0621a8b00969b0f1413e88108f871f0c4bd47798ef225da4fac9f512e92d2e35b86170c8a183a35ec9190d792d264b6808701f12d1e49988b0968b1cb445587769687246c43a4b418d761bc259fc277079d2cf648a897e96771cb44bb4b399a62153a59bc75f12f12cd62c28686966720b441384b896631eb44bf4b2f8c36183a4d0c82712fd24a649488d0933f0f2c1e683ce92af25b407c899f01f5161e4ab89588a4b1494299870103962e42026c04d0b0e25c2359c96d01f22684359406980d202041024ad59a3e19fe56a8d2f0cfd282e5058972813f027405182048133026404f8204965b008400f8116860b33246638305165725e4327897693cb331c4f28cc891eb23d42a4476599921d944bb4b298e8235fc6b58d6e964f011c4b84b258cbe20ac44a4b238ea21cc444f457392f21cf42b946538ca6233c415889c8a1723342854b1d919e03c444a47558ab61baa163c2c712f21d544bb4b1b82ce0f9a04dc2010136081a58ccbeb18012c5e271807d0415139657c84e494831cbc52041b7836e2b02507c031038e06923a3c22b0e8d1a264b8862b11ae1a24507868c8e8b0e1405d874493b325fc27b81eb09751d3627c874c85eb25e417a89d90e211b866c58d8d10061b8236dcbf70db62fe2580c43307ce21ec5804b158e5e35ca4d9c97b04fe0c5207ac0f3136603d2094c1291311269e19d89d906710c564bd831b134e0c52586c2b1055a2c344ba4af592e22bd4306c97912e200fc23b871100be1832589c03d01ed2c461148aee961f024c4b64b0d8dee27bc3744b078d76246c4844b05826208ac39b4b03812625ca580c00308252bfe39d871c95fb25cc11289ab04412bee09a8af78492080257ac0470cd92bce45988a095e3093c1004aef82e207e44c448a7914e1bb413081c095d7051c46c46fb8dee1bec46e43ab812603d203dc4cf00f603ca196caeb009e05241f3431186220eac1964aed870a277a575c96d0202022407c4ae9974a2e9c0ed81e307cd2b9e10080df04092b86082810713112b7e0b583e68cf325bc31188ad0cdd18e604886388b1325fc2688678809b01342c4897889cb0ea42728a93161119262eb86490afe279a56ec26104492b6e26b8312954710f42094a538a421bba51dcabd13c62b2224cca57172625c44b78b7f039612645cd8bae909b213451d495794a6255a2a4caa314a615222a9c84d0aa519fe529867e9233295c48c483b883a20ea41ec41d1079164e52b81bb0b2630622a0c41d0a8124e620e89388993295c2644ad994ae1262282c1bb14ae141205bca57016d12d652b841d037612d229eca57037614f22a2ca5703761512288c1bb14ae10742888ce08cc706ec52b866295af06ec52b8593182514ce52b81bb0a65149652b81bb0a49139652b81bb09c90ea652b81bb07511456551841d109a294c28a49218016248248fc00b123d242e426890a89ab213426a4913909a244a3a4c84d0e91)) (q (ReplayFast.packedGroup 6 0x326c09084df1a061a7c1f3876106aa05a40a5816b0866331c6c6893d0d0a253c0928d0315f202d40628c0d16122c7c60b841d107a20846528841036e20ec61f870b19f633446878c411a4633dc41f8d0b12ba347c2a78b151b06365455a87491b2235fc6b78d2b0cfd049609284430cae0c2c4b8800110e104966958c430d0e34ac6818249150233b44b98c0d182e20f465281b7187e33ec6878d2316722c546c18d95156a1d246c88d7f1ade19fc68f8d0b19ee31046688cbb196632c4175847708e60dd419b86b3024a036c1088adc8b2b16544bf4687871a2e8a2cac6f115c507de4bf882712ea25243a181f712e6079c3258949104e112422384850b2a110c3258485143620444bc8af312ed16564bb8af301ce25e20fbc97f104e25244b9864b088610dc0fb897f104e252432584850d8a1b0c62a897683ef1bc443988ff1296051c09d81f712fe209c4a4864b0b2a192c2218485143620444bc8af312ed16564b98437088627040c7897f104e21cc2248447090a25dc4598af3114225e43ab847708e60e545d4897106ea16541c386b310a6035450c8686961f03d44b6474392fe246c5a041f792e6093c3a181f70dde09845008b0f04451a1e4b9896d0732024c57e80f71416088c0af804904c21a1a62ac8b317822282629c75f186931462c4897e84732fdc11c8bf8989f25d44a4864b0d761ba2626c9f30fc1312e09d88e095e71d445794c498e5a1b7245bcb91116e25c2623c30b153922de33188b68d37257458a869a988b1d2455a4c438b0e25725efc975129217625e4c0a107cd2d76538835507cd2ae60ab83ce86ab345c1aa8d18953b22ac3a888a0916f1c0454e841c901332cc6538cbb15711a8640488b68d37360c6b78d951afe2d7455a43d38d361a842094135826a0f4a11ecbf7047a2fe25ddc43b08252b8e0a1894a8e6b1cd42094aa194d6104a39dc7ad0e7620ca2fdc4ef0bf5299e0a381a094af25e42ac89fb0f2527de1a58cec92b735ec6bf89f6921f243c33344c5898a132c4c4494b89ce24542014723849e1ba2272cae309c9152666e8723129514d63918aa08a4b1c8c66e8a66883b2eec5718524837733745718bbb12b6152420e81bb14ae14d46964ab78e462ada55dc72319ba2aea4d2cbbb15c62692426c7231099239e66e88e68b272b8c5dd8592929b33744a6468599ba1a12282cae30a0914f65718bbb0a7915165718bbb0a89198e571866295af2b8c5dd8ad68a672b8c5dd853287532b8c1d445158e46337428a470197761c02490cbbb1241002e5dd800b17922f7a2ffc7230bfd199e3918666988333746724bc797762f1a5e2cbbb178930fe66e8ce6824b25cc3598989024a077c112815f0d1d30f64a48485103a22ac4508657061625c423b8c3b8f8a25e261cc4e709a61bc2121c243038a068233ec6571156252440e87510cf91e2e413893311621e2c2738402986f0c2c450473592f21cd44db89fb0ab11cce4bc88070af21cca61ac979100e15fc2964c33838a09aa618c73d10d5274e4bf84c113a612e2617c13711c12d260a184d30805042e12b810b169105460a888e0948f0e641b84511880e291c120c4030482101a25acbbb19ba2b8c25a88e7123e144255ac72312262ad2616c6ff17c130ae0f58972985322b4325889691bb1cc446e4c27904e21fa41ac835107930960af8686984725fc48b8b40984304ec5c74c1f9156207444b40df81be089a5f8c1370335048e0b5812307cd0e861d0849a8227048408981a293cb050c5c7491f9962279465947238e4625ca32dcbbb178e247a11fcbf10cb507564bf8949104e22e20e9c1d303aa03b211cc23912e508f611f823d07cd306629086e88cbb19740c08970977b04dc4c24bbb977607b45de48a392e62f8c5f788a2982b25fc26884b883db07b44b94c1392fe13e425b4b37855e25e42c18b3697671d844cf44b792fe2ecc25b49c1881627042034c118e8e214a605c4f91769302658a8d828c6325fc27c8630980f195c43f49f1830a27c25ffc84110752ff60568123044d26c62c18558867b0cf44d8833e937f13e44df423797ee08dc5fc4bfb979a1bfc5ea8b1897eb134c1034bf3828609241044bed86f2278c1bb4be9873a02d41ba4be7873a2f9605a8378966f2cdc3c64bdd89f22172096c13b02592f4e4bc847705860bba572c4e515c72b8c05e8ae496032f5c5f58b0097a316144038794979f1a7c65f458989a20f0c2c489d30981297622e8a5c97970e145e1c0b506ed2f063ab875907a12efe0a18b7497730f3c5dbc09106692ed61e1851f14c52ece4f484bc975b1adc35c83d096b30f0c5ac4bab919e205444d4a238cbe183a434c867144621a25d4c38f17470e041ba4aa386aa1fcc5514ba192de00c40288198973f00cc3be453f820614fa18dc83d1802305a08fc11f07cd0276189809d063520f64ad883c9077256c41d452992b614a249bc95b126d12764ad849c896b256c25a451192b6144228ac95b0a292e7627f808b06712a8e55183e685230a4413b4aeb904e233444f44cd86760ce41d282a50f25030606080410055131e26384cd16d514fe018853e80cf0194033821c8833057420c4211843208444294a41867e025c19a48bd92fe246c3d688bc9297329466081b71276339c4a58cfb129e343c2c38d2312ba2ce4520884c836f) (ReplayFast.packedGroup 6 0x25403f890685cf3344620426d80de25fc4138dc912de09246bd8d0316fe2b6405b8bc70cb612146ce897912ea25243a1897317c62f3437f8bd9124e2fbc602893712ee31dc43c8c071ad619744b8849902862f1464d8bfb12723074294869f0ec234ac251806f12fe209c4ba894912e625e44bb8c0712e21d841ca848308d625bc2428c77028621e432e8743049209b416382d9143e226c0f3833d0e622fcc3b4824314de0d4c0b5848884db25e4037897f104e25d44a4897312ee301c4b889a3072a120c235896f090a31dc0a188790cc219743a18249095225fc4bc8827129225cc4d1896f072a120c23581430e8609243ab85f310e630e4173896f135225e41ca8143049209b425589cf0f1e07fc5798b5300ee17f41ee821914de25f424f44ab92de050c4bc824917e6081c11586b314de0bf45d442e7941e1da417344a991361cc450787690342090c0d681a9095207b42f98bf3044e20cc537822f054a0bdc17e8169131209a420044a992f20e541738972894712a41638a1f1136079c3988bf315023034507876919da305c5ae8a6f107a128c2a444a992f20e5431d44a39b1610cc6c6448988020d345a042e790e630e42fe874707ce01dc0ff42dd84b21422138c43d040501be4ba84d300de14844a4861f12e501be4ba806f12ee134c4b781430dca1d44124848518ea0c2c213819102c225ca0c8c96f0ea231d432e8c7116460c344cf416183d613e433d412989b216e2089c54d0e0101be4ba896f090a25e44bb806f0cba1224245814309a631d44a484a280df25dc4bc8975090a01bc16382d905ba31f42698129090a25bc124897512f225dc03782c718fa050c16284d305ba0b6415f811309f225ca089c1130e62226c0bb867a825309c44a482c5057e04a4398889b105a0582094c4d312de050c1248b4900ae068420083cd133e064409084ed155607c40388c5907020e1c1058273025109c616384d3058a0afc17382708947134c30f897289170b1c543448992de19742908879091219ec0f58972891313e44b942e7905a209c0b0cb33132a0582138c96f0286134c638899f0ec225ca0bbc1ef02c307c41e7411380ae310c0d040ad8cae31cc603406f92f22a1c242897512ee044c269896f028625e429080ad134626a425783950492058433d889b18e21cc44cf876900ae01bc4b9411392f225bc4bb852112ea02b44d189a9095e1214173896f028625e41ca897512ee02b44d1896f13521d5c18581610bfa109c32b84af0a2e11ac138824902ee25e423589a304e209240d481c3038a071c08985fd07ce01dc5208acb05360cec1e7808103de275c251820a82ef068c01889730e8e05dc0a98887093e096412a896d15ba0bdc637829b012a0f3c4ed8b4f09462c12173c87902c219ea0bbc3e70f922b2c050825504d5058e04080a3134d058627c8972822712ac2548af313ae0f3a056c2710a4225bc124848512e2195c603882d104e20544158b490286134c3988177080a22642448bc10916109c0b18af3015a0e544b7802f0176044c545803905ce287462c40ad879e07bc47085a1015a13e40b04c43880610042548c5c901335ac5608c3f19f6340c68789550b0e35ec4048abb1882345c68c8a7118861fe443e489b9136284c44f4c7d915620544fb8a1311351e2e3a8878a98f71fb46c64c798e022f5a63bc97f104e21e433088ff13ee1d5c2f942a782920cd415282a698eb21e4639c837113131c648e889f0e62100a637ca0b02921d1a636c701104131ae2cb87c88e5f331c664872f0f4a262a3dfcd171a3229c43df4c2590ee199a551cca719751efe3fc8aa281e325c407887be96cb1d744b8875f0c5a2d92110cc25044131a633f8ca51a3e32ec6858c6799a2310467b4c6582ee06440d04c6390123102630c64d12110f4e5d28ba715d210ec1e94c5f81220f3a62ec12118b1310e6818cfd188501be048806f02921d1c030820a8f930cfc19d82950f91316e60b883c98b30cfc5208ade80df02443f7814900de0f9a62bc29b066931563a3820a9887343c4aa89030b0e2ce44ae8b151b0630f66ca883915692ea614a82f695bb0b4c19f84ed15b912be0f781f1095e2e8e57983ce8cf720b4413867a9683137c4c44af3853609da56ec171131113b6276825f067d27de40a891c9163267c53140bf8e62227a047c0bf011e03ca408c73116911fb6219843507cd1e2e40a878b119a284c48e478b919a1fb22bdc57b0d15171667c8d0b0b8a27dc68f471f8112255a062c0c512e51a1e5b683d10afe03f2310c82712921a1a062c0c50c411b9641487c48d0f192c57943378e5a22ac19b462183d6302a2d6c5d50b59184e3098629144517b60f98bbc8b7f024c07a459584c214da171c2e304ed13965b68442896b0f44225c5bf169d110e38385d9142a14e221bcc9b09690ebe5b685ec875b0e1c2324375904e25244998b06866f1884422424191b6239a0fbc71f15fd052e1d783ad0dc904963f287c2818b110c21b897f104e07dc4b78975129216540f6897f03ee25d436186c509ca246405b865b178e2d9c5e28bdb124a209c4a488a3126e25cc5f1874317f63074294854112de092437f8bcd16fe37246bd8443086e11242258447090a25dc5e08c3d1ad6270454d8ae302862fcc540818f1162015c0d0824108061e2c0cd8ced0a06)))) (q (q (ReplayFast.packedGroup 6 0x17b44ba8485005a09dc0798941128e0bac4b68399090a00b44ba89770bda09dc07989411426251c3728bad0eaa16cc175897312da2aa41ba897f01ea2f2c41684f90fa221dc5ca40f58dca2eb43aa80950b7616cc3a8897114621cf4175896d1136131402480f504c215bc379818d10021bac3ea87171541063651e8a6d0b6e24bc53540358e260f4444d86130c5a1cc430788690a16051c4978401031e10d443d84330862121c2098561091e10ec0c987ed050625bc0188439006a01440c68616850703dc1d28283072228f42aa89888ba725b45e585d300921e343ce87970ede1dac3e345d392da09642df4555800e16da175c6e50e7a1d444038a57186a112c175852d0f3a2eb438986130e6615a42de85b50dae1f742e9892f0aa903ce13b802d12ea25dc2f686e50e7a1d442428b2512e60bac4b680b501e609643e582ad084a19843ec8049073216fa3e5c7510e7a1b9459282eb12da02d407983d1175a1d542cac96d0e7a0e643e540f38ea22c944b88657113203cc15684250b061f62079c8af12e2195c3a8873d0dca0bac4b683d1175a16cc2dd8755012a1314024839901e513164b88a950f1a16a438187090ede1dac3e684c50b6d03ce2ca80f28fb3216c3c647cb812a25b412c80b501e601243ec85a8898b248c3e542eb986a12d213bc5ed05be09dc5548a8684ef25cc2f682ed05d60ba416f802d12ea25dc2428a870ea213144168b2506ea25fc372873d12de09dc63d89a9162627141e7830b0e2631dc50d81f506f22ac440386870afe1dcc3ca4ab192da2ac407b4c7b92e2195c27285bf04c22acc50a8b569563035403544c58ea22c943728ab1180e2c4c4b84105820a041c57084c50ac12c4e35c844b00962c4a63bc30b17822262262c4c5085a102a589c2ad18ed17b62f6882d104e25fc269897303d613e425d4ad192da2b845684a6592da040c589462b92e21c0c31545ed8bda1214016897512ee314c554897303d6252460942e393462b8c4e28a1f13520f3c171863a945301c4035400596422c7c00281168bdb1214016897512ee314c4bc896f180e21e44b8865d18ba268c2138a2903da1ae44b985ed135225bc124897917e62b8c13689c504560f3c1478a6e94531214016897512ee2994242802d12ea25dc62988790cc23174603896f12e2109c4bc846b0906268c32e851718f631dc12489730bda07ac5148be707021acc1364a6590f23174603896f12e2109c32e8c5312f225cc2f68a868947301c4b884a2945307ac124896d145201fc5324c778eaa112c04a896d18ee25ca63dc96f016a25b4514844b00fe09244b981eb14cb30e45324c5392fe252439d8c530f41128e2518ae2814f0afc0534c77873a2472638c38513bd317632f866117c930f64bf81eb1879316626984b898a71b141858878851f0a3c13b4c43849e1ba256bc17d02f60f3a41ecad710751f4e63d8d8a8dd71f4c41e45bb8b761baa620c2610a6d2c0660088348217042c4b6486b97c62c0241ec7d510d5164e2c9883c8efb1df45138774987b134c60dc99f097130664bc873d18a5305e27c8c4c88bf248c22f4bf589a629925f2cbc103ee0f425e1c99f13a52ef64cf8b48975f1c0437348418a7a1bfc4204bab962a35bc6c18d7f1b2a3644333c8390ccd29e653c854e94bf1dbc52f48d98342267446c4ba989322f125b3cb671789294e5298a0118312de66698c40968325fc2488ab6937b20b41de8ab684d33294037424b84d2092c4c441a983520cfa43bc4e70f8509c65908b1f04e2045a333c4d50aa617fc43b85430cce14c2205c40b137a1012599ca23028e0662265ca1f150d119623184cb070e09442324ae3879a267c50f89a894b305ec5de45ed858a17b450f460596422c7c30286070c991bb632f830b178229622b7c6ed142615ba56ec71310f12ade4bf89490e85287648d897e881b1d44163840c903f10f418042dd85ba25b2207c40f10751ad66c58d8d0d6a10d4219881e93d322ac5d54005800a080a2f6c99f0bd916fe2df896c8a4b154429249c582f617b24e0c39917c9247612c80f2814f25fc609899903ea029a470c09304b203d2408cd83156e258c6b78d6b0e8230f2288c3991785143e2a38d8288fb01242874415933e3052207cc6d1081100620389e908010f7639c8acc835b2dfc4b789711726072c089402d890a25dc4ba8811129200b44138878805b2044413802c80df32ec173402d92de01bc4bb8975102206b420a84ed0cae25c423f89790ea211f44e286610cba050c4a4897309fe12142518b2313820f741218511081e107c0f685f3071a2ef44e8800107b625f45dc802d0339105620a806e902301bc4bf8973077a276426946338ea20b1c54389788a9302f429b44ed8286118c26f8402821b04344c4435992e61bfc60041ad9292121440e8879123a195c3a881ac86a30d441ac8988895f03b419f44ab887a0f9a254c1db07cd128e48e8811113d11b64b9825508d9122660d8528881b18cc1b843dd828625fc3788c3915c61034200426d82862fd20d6cb7912e106a6520805f163503be5d78bc480df25bc242824900de25fc413826d12ea25243a18973028625dc3728879180e2c8c32e8661061625c40d0819b0be606b40d481af10e630e41ee89cf03fe087c03f80c901a2025448380ee87bb217410e820112da) (q (ReplayFast.packedGroup 6 0x216c5698b6d084a21c4095858112ee2f044f3485b90b6186630c884f909e211249cc82f129225fa49bc25912e524be3a3811b0d65167e0c383cf008a167a434c1d107cd1f7e3fe88688ce31f7c2b4856d0ce1248e4bf86bb168523460c6876f0be522a65b88af090ef00e41f3486d8f4a1e9c5c4486b94360de2434c93f1222234225ac55b0969061e0c481868d07057c341849690b7183c4dc81470811212637b8af08d4b1a9424948418c522a9407746ad92da011c12c86ac8773041c1dc483b8f4e262a338c7290ce120ce1618a3e905f0b0c28f8a86903f1d5c5b6406980ee01a23ecc11b00c513ce0f584f90b4104a6436886f02510e8627983a08fab25cc27b815d04391f464b984f711511f3637b8bad0dd11f2e60b89728e972f5458c8c5a8c531af40778a7d0829021e4b68101010d0cae115832a8c2318a430846ad92da0e8c2df454f9a0603cc481867f0a9e2eaa281c74b0fc2053c3e44187830e0f3a195c1410e6d0ca6356872906520cac24985028f8f1aec37b87328f8b1d444558815186d1dc6290894912fd1dbe41787c48edb21d451a86f08eab25b405a896d04b2024c1cc832c8e671ba450086ee8e4b300421a47178eb21bae1858adc8a831a7c2a046e78f661ec418586e6861b05f418646e58f661ec418586e4871b0e041c68bec8a4b117c6878d230a491b9e47b88f311291b9647b88f310f11b5e00d8019003a29ba062ccd508f100b6062802c89eb25fc1de84f50b411a663278c9c8d2f31cc44a468d96761dda344c2bf15e5196e4bc8cb10c9e0902324c30108762e0a315cae50a99189e1cc8a3a8c43092454c4531873202d45f644df927e1be437743ad89be0eb2247c48f0a6103ee04480fa8c2f29c447a45cb92f2201c2e5461392f21cf44038acc8b272f8c2c945ff854a1cf45bb41258b6a04922f6c9790aea26dc2bc858e8ba7347c2a74525967214922e2cb51197d0676018819c8b77207c5c1406b83ea01aa074c24f01d1001e003898a826b060c09a45958e4608022c4c72515fd152e4998c30890f121c2a5456f81220cea2b3c4f9176d080e5908203163d155634b86991315154e64d82408a8b012434644b993d612e20bac175131106560ca86d48a870ea42a64541997e14ee66a845e840b135c03e820489ab35c46bf8d97107213542478531184a154c6c884228a5723ac5b14359979a2f5437383588a53344469145158732024c4ab4503901e238a0efcba503be2e9a27dc3bd09a62762276cbcd0a8a2ffc616883c89cb135c4ec44cd872a0dc2264c82b0d6e184a262c9370a81127624e8540894724dc49c4499893a24e2247c5ff0a85121e2ff853a88f330fc4a64465987e33f222fcc3f19f5110e2648bc6816f02dc5e34435983a14a220acbb1178910062818972877f13ec23c439b882a25fa1c8c8cd16c90e0e272897485db269c26642eb8d82189a047c08f12d90b8e221897485bf2334310429d97ba25ca121c24312dd0a0e4df897284ef0ab459b42738b1225fa114c1eb181506ce1dd817f08ba29a20d7c3cd1389064e28b846483231cc45bd418f877e0a720c6c7530c91048e3d88832820b21ac4b940f38b8a29ea01ac0a3024500b6016896f090a25d44bb80f3006a19843ac8973020a07ac0a184d318ea2524609416b8062040c0e3803b00c504160168485006a25dc3ac897512de31f433082b1055a0abc0798aa918ee21e4398882d169100d6242802d12ea25dc0798973006a252455481eb182503d6420883a806b25d44bb803512e6121401680f312de03d4213824903d6050c2698191105a209c27c84ba806b25cc4ba803512922aa44bc80a7950e0b140534035890a00b44ba897701ea12144bb896f12ea00b40798035017a25cc4bc84270baa05ac082816110f104164b6839d0cae19744b8825908d6268c24182e3110e133c5718517020905ae4bc896d017a2054603897104b2268c2844169870a288207ac71318ba21e2056c71317c900d64b98975006a25244bb8aa9090a00b407981eb182500d607a8cb1006a25d44bb85ed0f16121401680f309a62dfc56c80b7178e2f345ec896f028609246b586e50ea2193c6bd87e70cb6367463a80ad1a5619741858971093231942138bc5193606445ea882d104e102c2768dcb12e61bfc0f58bbf17e609b425d884919da3034132822904e629bc4c48be3003a05a40b5838117d61f4c28a81ad0a562b841c883b881eb17b416f80f515522a1a07ac97512ee17b4242802d01e6134c4b781430dca1d4407a842712ee17b43a882ed05d20b7c4ba896f0286121426984a3015a20b44b889a912e6271459f40f5861631d2079c97f104e314a01ac02d0bda25dc4ba848504ee03cc4a0894705d625b41cc802d12ea25dc2f6827701e600d44b98aa9090a25044a382eb12da284c07a80b504b20ddc04985bf12ae06bc0d980d701b2280a07ac2ad05d625b439e875112e228c459b85830ace1e5c3cd85a90ee21db41d28bcb0f8e18ac34485b709260e0c1cd892f08bd00d6242802d12ea25dc2f6827701e625044a382eb12da2aa43728751175a25cc01a80f5090a1b945d689730b2a1d5207ac71307a2226c30983990ba500d6242802d12ee17b43728975175a25cc13b80f31282251c175896d016a25bc1ba897f0f162aa42328a130ea225c4518803512ee) (ReplayFast.packedGroup 6 0x247603c80e490b705fc42d40fb92da040407d48d982fe27e44b848d18a4e2422454c97907462e0243bc97102fe11dc274487392da25cc04982590d1a0cb2333cd7b1ae235fc4ad8d970ccd04ae095897e90db28cc44b4841923225c45c98b9b1081074634a81d112e121a605e837090cf25bc22e814312fa05fc3ef485b88ba266a3ffc7ff12ed21464b683cf1112010c03d483b8e6222cc0d046878ebe1a1a419c39505462902418c2c7183e25da334c147049e00cc334819a820b2b9448c8b9b01de0412417cd950d5f20e435748258a46147c3da44dd92de190426e47f78ec204d4482435190a235ea003c7f106a21fdc00347fb873218ea3eec761039d1c7e4b681010e3d16f640385bd0fb902364b6808d12391f7e46c896e8f4b01c4355477592da2c2c54986628d630eec1ed8a5c839f22040e7465b9936196a357c913156a243c3b884868d4f25e417889e105ed116618384588673269c19c8979054a233443341d7974a2e9c574896f110625c40eb88688d1b25cc0a9885c8ce710044b98093029119b650d838506e50ff64bc8751119a0ff2314c46711411886310896e8c2f17644b645af92de092454d44e9838e00fc38c43fd92f21cf4403852c87db25dc3a8873108ba2baa1d6c39917d900ae161802a836f25dc45f868c825713dc2d0402b8eea25fc01586bb0dee0ff410b87b10f6627bc374877512fe00ac1fe82170f661ec44f786bb0dee02f43e386ef12da0984023850912e500e64f787c6805700ac3568972805700ac2268832805725dc1d6877507fa25cc60686ff179a24845f18927025a13a46e4897f025611dc3d2864b135a185c4998931125a340c34483950ec220c450d83cf1166326c2128045007200ac524867105be12645e9871100662b945be872f19660a9448c86291286048c05b8bdb11462fec2f9848918b617644c8869f194a164433681b719762be421d8a7108f20b9c4a784651a1e348c2d78a1b1266340c51a8ad31a562ce42a883ec8b5f1db44a581470ce61ac435386af101e17c42d746178eea0ff44b9812d12fe04ac3448761079e109441386170f691e9621f88328b3f1e9441d43ad82560eb44b9815d025a11dc3448761106205c427f8a1b079e107c21089d110ed116e1958068875b0ff44b9812d09d204ac0f681e913ea098438386890b3d093622d8519049a0eb2355c14315ed13a6274844d106518660a081fe89d302f4274896d008e0b744b944e98eea25fc2eb84e912e604b44bb86178be600043618ad312e6234409182a5072a1d843ef8bd289d30ff43ba85d70baa09ac05e8395157a33b44b98c0d0dfe2f3457c8ae5123202dc5ec8be317de3014244812d02561a2464d869f0ec20f3c5248b7d0c522fec62d8ca5036e117c49089250932330449d84791a06343c4aa897712fe11dc41788b30ce201140158033007216343da892d126234ac5008dc90c96169c16f86f5196613a417a82ef0e5e32ec152829505ce048c4818b6d167218442a88833087e0fb43b6894b028e05042b2867307ce1c6421d86ab0d5e17c43fd85ae87db35ec1ca8abd19da34ac515837901ae2c7c1f68b09134a20845ff88db11ce03cc474867f0a8e360c4b186191ad635bc5418d7f156a1d246c8895b0c2e1f4a30cc72d0c322092419c3950c7509ae4bf858d04d520c63448761030d20be1ca84530c75206628f8832885f04ec39b40ad8ab602b2132c1eb12e5097e217826504be10b42b080af07cd1f8e418860e828b1c440a282ee8d07098434140b3816600aa3efc045079d1e9e04887d48ef31a144a7477783d6282a20bc4171af51dd628f8a8689df25cc0f584ef045e088a37ec15307cd19d63a383030d6519c637e87de8beb286c1b945ef8dee188c33a43a184b60e822c4c8190b11160612788a88a071f8c338442982ee31621fec771151104ae161812a87e7054c115821e87db0e54023809304b2222407f412b82561134543421792fe1aec48d876c80d31d1c03483e6825725cc09586ac82e313fc10b412b905e25fc0b8897707da25dc417897f02e21b0c56984250f622db44b9812d0d8a0e5423b8761079e04ac2c08bc113f90fb64688973105e25fc0b8812d072a11dc3b086c50d862f041f982a50256048c1f643f385de012402283cf00022db44fe43ed879e10942f941718c9605c210dc72f05cd0736109821b040d05c649c8973105e25fc0e6876d025a243447f87a1104e1ed4439893102e109ae49987b4825b079c09642198bea28042f74217854610620b8c171150d02be03b80ae839b20bc49c897f039a1ec45698b6d0a6e1c344d68a2b072a0a0423b89770ad625fc0ea8759116624b44f387790eee2d7c3d3880e839f0f3c3c7812c839b25cc417897f127220c43da892d1262100421c83f30f5a2a1c0b8c51d0e661f1c4bb839508ee10fc22988b305be085c05e8a1b13221764095827b16a61834281833d14820be410c83e702e206fc0a08121039e07341258408842f147428c8761049e25dc1ca828108ee0de41c68389042e04ac1e7804500560bd4019886d0ee9085e19e8a41066a0bbc0a7803f0e8e0f9c0a98141042e0fb424f81cf039a092a10bc141081207fc1958429085e048406a821704d626221f9c82f12fe1ec43d98a2b072a25cc49c828108ee0fec1f983fd07fe205c3da8761115a))) (q (q (ReplayFast.packedGroup 6 0xc8c3c9428f82ae275a13cc279051d1b7e36f885e905f25e465983011285089629e86ff1069087610e8225010225f204bc9711346025c4be46a1926a1c3446586a082ab05544bf4823890a2d823e6c75f14d91ee60b382f68ed70e5463544a18802128239cc657119e225238ec58d07a21ce438e876b14ad1e9e59a89708dbb139c269876c8d831bdc03e8c2081bf054c06f435f83a60d7a261c4d109f2130a352c27d0d111a0613d828e8b37166c352429184f60a420a8c97f104e2b72099c13302a1056e09d815a8c7f121446682f48c6b25ec26889fe8c5f25ec03c89e08c031e9c4b9441b8c461f2a14ec97302ae0a72001c00317fd0cce4ba864b0f8d08e657281ac800708e40014039807225d2188cd8312be20ba187c3a517d908ae39589a50042247210fc3bd083610220dbc975036e22b440e8949185214bc31a8979043e25cc37b86bb0b4e09844a486f70d761ec43d9846704560abc3e685a70e6602f4340896d164e1422115c3d106222c3210fc1b71292207461486bb0f621ecc23386231696208c1888b0c836f1eb43d887b30c46205c199852312ea1aec37b89ef151a209439986e90dde25cc200896d04c22a140498399075a19cc07c833b071202841f3822b043e057c5a5882306220c3c0db433392ee22fc40b89170c461cb4422863f07121ec4544838512f218bc36e86010ad615b436085b906661b4c37b89748c7f25dc544851112f225b431f818d12e918fe569863f162625c2317c9770e5a22fc2da87b90b7215b4544862e962725d44bb802b05be25e236dc97f102e308a11bc73312d9000e36d8973000608dc1f34af595ea25e20fbc82903ed268e4b881bf1346070257fc1eb0e6d1bc653a8bbb03ad190e325897483f7190c41388cf113905d60fd817482ab2074378411f823e05541f3489192f60e1444846f1922e1bc257bc3851239269639589a495d3026c3584ae182be288a56fc79d0b1d2abe16184cc95030f3c4408c2e94cf18e41e7459d8c1e16745334a1189ce129445c49ad8cba121450884e8808325c40be82590082221a426ccf71a2225542c3895d135a2132536c827119a225251ec2b1055a28b641388cd155d282633f834b1a3d12f60f686bb129912e64bf84b90979272e1de89a587ce0f6c53640cf8192033c18947cb92de27bc337426584ca1f2a248c949092226e246ac9710b0a235c2cc45d1849e1742004c8d5001124762b0891d07cd202e28e89a48013202c004442d845e10b2139c97f0a3e09ca4d2c397093510b6216850c929b092454046a98d52192c32b897112de197422e86fd12f6138c1c289fe8e8713e43e446a98d5225ea37ec96f027e070c3ef46a98c96195c4b8838514e60074433441d92fe2b4c3a1411395ca044a168c9a5083a25ba101c2d505a22a4c101896c8afb0f442be8a088887110c5d280b715b22dfc5be89cb174d140e281896e86531aa4194468798de25ca1afc6fd12e10d761af835c8a670c2c34341058a660412214c53312990cde214897e83d324ac19b407583d201d24fec2ad147919ce49986728c8b1b0c32244e989d225c2418c2c3106105c623f81708f8f1f1c4ba44f389e625fa092c12512f5137e26f897489ab135433344e589ca25fa0fbc7ab03ed0dd63d683748de325fc45c8a2d0de1266e4fe89748d471a8c4bf48c18ca2266a42dc85b12dd19c64608670825b0f1c0964219843225b2524c2c514912a363b889588e671ccc4ba476f8f621dba514c1e914510b261648a8c89f713ec4bf444b8f5e112a3f1c7e310812b765a3897e8e2b0ac415b897f12661c52566c01d0032075a55ac023003e075a558c97105b60b6414a897d037928164618a049543093c0704a9d919a2a723e2c8cd0f892a6e27e84f116d52a662cb833c80eb024403a4a69881229a40d041398a4e3182052cb8512e9009e09c802701492a5617c805305dd2a164b6809316d1260e4c1896e8f9b25d432587cc916f121444e4113916e044a08fc1bf142a047a17bc97905ee268c17c476d8eda25fa541cd911b923112301c9050c0529f616189d893cf0c2c1e88bc116da279a4adcd7b1ae2256c6bf8d97188916963ce85a4812f028c04b821e80970e94403804b17d929b613f840a93cb08ac0e1849e82f308ac0bc47018286138c5b889e483a32be4584896d0e0226945d28ba714ea07440024a6b8d76245c45c4a6980ae2a121f7c3f1027e0fbc18a809d15bd039601980e280e725ec1c2807314b6039418b80a1159d296e4bd838500e60c4a51fc9790b06234c2d44a3d92f2233460c4a2184fa1012236c97303d611b2103c1eb0d66081a37ec719037e00fc37e4a15837e014424b49fd8a72285429b489992de09240a18621138e0662436c86d11311a0e34189f9938e06e24f5c82d0786233455349e186920c5a4ecc38517cd271640e8c28908321045b3406b80e601aa23dc8cd08f526fe3b889749373192c52d49b79a2225542c3895d1216123c4878839135b36546c18b15167226a61a58d22866b13e419a47e381de220c5b346598cb225d2089cb9112e225bc5be888302250e4e46b8bd0820f25b4083839301f1191632287e293371b0c2b2495792ea1aec480494d820a316a2a7c95d0a9d252e690867e927f0bf4359459580be1a9a1aec14706ba16520cec19d07cd24e60e1897d0ac2) (ReplayFast.packedGroup 6 0x26ec2368d8d06620c944c4854f0a1a0fd46b5427b872a1a2414d827b03632a5422d41ab820225b405e871f072a0b1c55e83790baa175c2c68a870a3e1e441c88a49140222144bb8bc10cbe1d5c561824f087225ec25284b1178a13e4003876102860f3c3468689007e09ec3a38c4d041606c40d5873a8eb7212c422471f820225b42ea85d712f21c7c4a488cd0eb60adc37589768eb71c7c080896d072217544bb894912f21f34325896f0cba1d7c5758731134a1dbc4bd84d10dfa0e143178511049229ba3a7c97304511cee06d8a028e3f08a44b94391820225b42ea85d70b1a280405e89710d9a25e42c2871d0e3e25244b883910e711c7e4bc851f12ee1d3c3b783dd12f60e94564471d92e228042ea8b6d0caa2352366c39515be2214543851f180e25da054c97905de0bcc14d80a902fa0f3a346c979143e252405e896f14920f3c344829b04f60bbc24288790dca197c32e8b0716da1aac38f82490286036c4c0466792fa018c1f3451192f60d144d9450b87322b22265c40514d10e8e4b18666868327c45404101820225cc114429d870a1442080c29d020225c2178c001132d0a764a48827099504060808979119a209c4b984f9000e17fc0f58860820325cc04984f9000e02f41d1871d0bae175440c86cd12ee0964023810301fe0404178897300d631c458984b305390bc64bd82f1096607cc55742f1808e25242c683a312e6024c346885d144a0f9c0af8149052a142c39d83410dd6059c178471d92e602f416e88190d990bc624282f08d9b209c4b88949180e25da16ec96d008e0b72003c007017a24cc4b981eb11da28d4200887312e208a4265cc0712ed10160b2840285db07ac53141978fe20bb2003c00712f217544768a35119a065c185840512e608a2202c87912ed065e0038979119a17542eb88ef11da28d415b875d12ee1dbc38e88a111361aa2003c9330baa175c4b98401017a0e540038be514be147c25881970cae192c4b8896f14b225da0cbc973072a2f944768a3512ee1d5c6038879092225c442a896f035e048c31c897a800f25dc05e897312662db421c8bb7096618e44bd88ed11e2175428f830b0e66093c28b851b094a12c41ca8a010bae23bc4728a35126210043758c0710b2215c42388c312e2288c0a384cb058e0de41c0838915e21d6c3e187c105022bcc2018405032e081c26f8039000e25bc19c8a4918bd132e05e897316da10e45db84b30c7217542eb84cb00fe23b44788a350a3e12cc25286eb09220c2c42b896f0d561ccc3668a2289972db421c83950baa175c47788ed11ca28d405e84cb0ec225ca265c4cb143e147c2588379163a12441c4897112de1d6c5248281174529665248a5900020e5431c8bb912f60a940914af1828e01fc3668af08c730e5455e8639143d2ede1ca897314be2abe0fa84ca94bf17542eb80bd06e20b1c4bb8a5f155e2b7c248897112de06bc3b08a1e94bf02f4499897706e20b1c564897b0baa23bc47688e5146a10044bc876f16da10e45168b3f176e1fbc152807f12f20c2c46688a114be295a5f2c8ef146a12cc0f981f51592132c4bd8c3b12ed126e4b9809304b21a345b3856109360f9a439c96d073221ca5eec51f0ee2085a5e9c26113e91f5641688270fa92f4632589490f8d2e3e5c9844300162ea45ed892515ca06b45eb823f091213144a1847919aa32fc64d869e8e9b24ac624455d872a28ea191c3230a590f6628f874c85ff01f45c7405d92f20bfc17c405380a6017407b4013802e003c009897f07b215725bcc2e716f2247c46d4bc788fe13825e2c4b3058e2a1a406c80d112e0b1c27044f592fe134c27a47f5902a1fd23b1c2490ec518a645988cd0c511f2e4b782b1055a22fc2b587ca977702f429b4bb1918622944504bab92da0e6407c4b95858e0de2118c23112e52e3668b87f11a312b066598ac093f325fc3d68922892f27e424b4b899276326c34f4ac196a232fc56041e583ca2b2a188cb15062113ce26984f2893700ec07f425d84ba126a081c103007a03fa113c973044e1d1c5c2c2ff127d13864bc839509c12d165a2897681d7040c01880ea858325e414d82c105dd2e064b88b9111062cea5bdc8a309112da620084ad116916f63f285bc8227044c41040df81be25ca5b3c973011602041114b65906a25c25b1c657119e22823c3c78715d51e8e163873108821e8a19ac335132d24f61c285f4927724ec49e891f197d2d2e28f8b4a96c32acc54343938e7a0e4a5afcc57079d2d2e1d28b3e866b0e8c049829b06692d1e572854c9687145c28d8988961f011c1ce8b0e87d70fac1f887de8113040404480fe967f241431d43dd87ba25e259dcb9b01dd2cde0f58972966b362c1f04b2792f603b418a4b1989c60caa589ca1f13b1293e14a8a4e961b0084011801d09a2272a110ca0b04410e8628d83a095bf0b0c4bb8add9292209c6034a3383ca1a544b7486584ae2b422aec97f0a3e265c2ae486390ca28cc4314a1597de30124f7c8ab12ed01be4bc8cb10c9e01ba040c08101460cea3d3c8d30f4d26964a489a493c30c2c5e08c1e8de32e3437849c5929227124ebc97912e221dc16187b907cd269618587cc8b9f22b42e74935880213e445c483582a6070c4d147d58aba25fa3e8c57915bd047e4b9815d142a1f443ea8081023d1e4e4a4897e8647)) (q (ReplayFast.packedGroup 6 0xc44cf8bbd149605944b981eb08b501864b8865101a9016632885d8804b10e44ba800700722dfc56c80b708ce23dc47d88f30f5a340c3d987b1061601b45e6872317b200944b984f903d6019413782610e0e1c143868be300c225c45d4817f13e6228c5fd8c0d0e66367451688970dce10d44bc8cb30e620ec41da8485072a16c45b3830100ea12c402c81eb036225c202cc397007e0bd402c8143130501d65bf8ad9016e2f645d488a3001624942628bd512e22f8c0f586ff1a56133450f8c9b00ea18046768ae5035a1242030c97303d61eb427c802508720abc4ba846711f623cc3d987b100c225cc4ba87b10f6623cc15781bf12ed01864bc839500c2287c56f80910ace25c434382d909d101864bc830b000e133428f8ab317be0984030426f861614da032c2c700da25cc0f587ad004a23ec4ba87b10f660c2c233800711e61c8c03284a50a3e146c28b8ab317be09844b8826f072a1e444bb86e5090a0e5c01f82f5060e0c0c0a1820684df0abc4bc81bf12ed0196206897680c30e54030897103d61214274839680c31bac4bb402592e623cc47d8975000e1ec43d9830b0c1e01b461584670e4610e4157803911ee1eb44c88977037e25e41ca8bdf05421b9424283a1004a287c0308bf4804b12144bc8bbb132213e43918439072e13a401f8a95004a0bd4292829b079e0164511814300ca01844c189a709de088c1ae826f16210e5e4f9897909f21f843a18a4f0f710a864f984f912f20e545b382c302fe18343f08743052a275a0dfc8cd0dd608a2033c067004a0f3a036c97705421ecc47988fb12ea1ec44b9803908ce23dc3d68a2b0c22001c1858c4308720b1c03684f90872181c16380070616310c27c8439145a147c1c683c3120a281c22a8441089217ec048819302920e5c06a899116d62f7c2f881be8c0f25e41ca82bf058a0a545dc406d80da18a400f84f9000e0e5436682bf058a2ee44b882d905b626444be86068c5325e451680d510b501b616380070616310c21c8629058e001c621843905861b3450f889712e21cc404189df09662acc036826112fa0f9c2af803102be2cca314c979145a2414503845500da29bc06a46118c221b340d586e5119a25e44b88a49072a0c2c0c98485000e310c264843916c22a1c1bc8abd04c212cc25884ad0a360e241c0897303f21d841e7461192f21d44516874e8c1f17644b8460782a606e22f8c15f0b3903564b8870711a9020e50f82bf14920e5427c8bb9132e1fbc04182cf05b6035406d866683f325e41ca8b6712e60a6c3448291067a0bdc54a828103f10a8647d89750f621ecc185800711e625cc5ef89710a92098405d80b90872286c4ac84f908ce23bc47b8c2b0d9e183c4588bb50326057c28d836d06de1b9424288cd109614944bc82a1007e089c17b41f9952e0f9c2f88153027e05343f4803303f2260a0acc8cd13ed02c60ac80b0807323dc47d88f30f5a1ecc3d8803912ea0b7c4bb403992f200e44bb446788ce25e4303875112ed181e3d987b112de119c4bc88f711e618a44bb446792de25dc3d687b10f6623cc47d88f7007306ac521846711660b1c2458751178a2f0443c84850c0e145c28d84a5095a12c40d5865312ea10e4233839512e61d8435680390e66001c195824f17a609ec50d83cf06f201141c085fd05ea1f84183805f170e2b840dc460783f625c22e1c65b12ed152e5908607163d11f637b8c4e832b25c448e893904b214fc01d8194879319dc4b7408d92da0e74046437d87760f241be854a84c7170c131847c8a9b125424289710372271c411452592e209840af86828a1b06bc50f44918d3e24ec342894f197e3354292445788ba27c422b446d83d60caa22cc183167d0fd603e84d703de2bea1c8cbc113710d964dc8976811b25b4023808c86b3005400681770f490746163875113b225e20a6c77d12ed001e0038972820311ac22c4007820225b438f897703560e442ea85d7000e12444b783f5020225b41ac838512f60e241c8871f035617542eb800712ee12444b78a490b1a13e44a48395140212cc25884a506ca07443b083cf00021a2414d8b6d061628b43758ac305020bdc44b8485049e05343988a9504f6246c1ba84c9067a290454b83e70be204fc5cf898287eb2a1c0d78761143d0d6605e810112da1c7c2ea85d7072206ac0038977092225bc1ca89df06f212cc25881b083a304044b6871f035617542eb800712ee12444b78391035d06c61478761143d06ae28f8a88800f13e40808b090752246405b800b017a25b42ea85d70b1a1c7c366884117b624945c98395072234ac57c8a01058e2f14543888506f22af428f84b1094a146c28b838112f633b46ce8c0d12ee326c3c8849917821d5c5138cb308721b0c32f86eb1586217c24288cb049e0744080896d140202f438f8395058e2214543851f0baa0de44bb8bc10cbe1d5c561824f0bae1bac24287910702145c28d84a509622f141c8858d000e29240d58bd10cd61914136815f10961d8435989db054201740d841d192de2df45e886110ce21bd42a6832b0b6207443b08649000a0fd45eb823f091210d460786f706b10fd61ac894318b61a145608ca508be32ec4a882e719ee34446918b390aa209ec1e780450e2213841778d7b052a116c566830709da19d410388db0686239c307815f1096) (ReplayFast.packedGroup 6 0x18444ba85f312661ed400386e9049e25e41ca827b0ec203cc4bc803f152a1c4419883070ad6088a079c265052a0be41778619044d030e4ba8671155222cc41388970eb21c6c2f98c0d113a232c1638d2b10be07ec4b885cd12f218445c9800b196636746818395018617344bc8395155222cc4138897058e07ec4b88611052a0be40b3833d12e5030e4b98be3046a1bfc1f9801900362b3401f8a9501860bcc38882250536326c58f805f1af6126438c882f07560ed43998bcd0dea110c57c85b1031e1d8424e848917362f3c07780c517aa253c5f5831b194a32ec17384651a1e240c59c855101fe2c2423e8663037231b40ab8bff079e286c120817d157a03cc5be8ced0cfe06ec2a38d83074518660228ab881ff096404980b501fd0eae4b6825907550fce45981fb12e225e43568979072a22cc41388970eb21c6c4ba85f3181a22740fd8971076a1ccc30c8b09092a096404980b504ca03fc3da856108020fca30cc23d116607ec5c98bcd08862f8c50a800b046a12242628b8915f212745cd8671104e2274465885f0dea16c4127874712f20e5468188970eb21c6c2f982c71a5625c46598d9d08fa09946e487b50802211c496885710b218146c6872f1af6198c20a8bd517d60c6c2e280c5129e18642218a15091232cc57c849d1736198c20a8bd517d60c6c2e286450d8e19ac3328d6b16fa2e9c2c3883d086e329c6318cf9197618a230ccad311fe1b746b5858712ba242c247890f107236546c18b151672348c687853b19da1dac03e86188c531194688854e88fb232c37a85b115f234ac65988271b3a09844c88bbb000e2db455e8dc90f6a33b442b86050d0a1914363894f0cd619946b5858716fa2e9c41e847d0b8a2aea308c48508ee2272307c4e316e918360e381c30ed5181e45f8a508c0325f41a6835316d506fe4b788bf037d17be2f7896e8bf715ac18387468be312245c4456b927e19d21d3c4cd114509761d3825c837f15ac0df4507808e141a2e8cbe118d916e646b873d0f2916764b98be30dfe2fac39245938cae14da2c4c3a901de10544e685428afb07e45cd841517022dfc2a142a192420a8216dc4ad099a249445182da84f70afc13d445f99ae117a232ccd708c911e666b84788abf2d4449d454d96a23302299c69f1275149634f8cc08a0b300c62d444388862f62277c44317b5002e221800a816f02dc5ec44cd816e2f6a256c0b700150b46168882089570b445eb44a595ca1af224ecae512310ea61d486bc89031afc2ce433f917e0cfa112c4811019047e08f8970820b0414112437d905a0df2248cb6d0af911f6082859280db13e4036405980b225d2233c8cf0a9911663a6897a88ab2c3c4b643a189060e82220c24f0d8110d6535897e82b7079c0ad442d89b610b220dcb5912fd103640a8a9c816305ec058440988fa25d21dacbd112e90a3e0f3828e8763251c3504397817a17420fbc75703ed0e2615789fc82371eac2c440df981a2b9448c80b701be1f8c08d435d8d721adc5e0433f8c4616e4396892b108909be32588b310d9046e08d826e837f25bc37b841a835b2ea45c98443037e2b940d642399726110c5d4811b181a12742448239037d0c0e1cc88e085432494150426f893a09bc24442db89121272150cb7b093909be5ed88a2846b25cc5f186ff124d08ce3d3897083f30ea448c41bf97b62f5c11f41b192922074297418f92e62f8c37f8a148237002c5ed892481bf25b45858a930a0903562218bcd00162f6449240ab92f227f43af88cd0e262252054c18f1435023e27384d30d4501d640b893480db10040ea4025804a25b41cc80750a3e18ec012806d00ea1eb44b680b5073225cc27c8093140e02ac196408382ca29a203ac97511e601d43d887b3145a1d444bb407592ea25dc036802512da119c47b88f30f661ec418586e5090a125443f854d12e201d40ab897280eb25c44b68399011e25e450f88a90536214444480a9099d01b647d88f30f661ec413089750616001c29b406580a60f9a01cc24f0e6500964ba803908ce23dc47d88f30f5a1ecc3d88007004a2b4c330806500da19843e6853312e606ac33087cd0ebe147c00389770cc2233445087310afe1dcc621803314ae163c15283a50ace11645f88b3e80db25e41ca81ab00da12cc25884ad094a146c28b8a5315661234127826112e225cc06a836f00ea0074011808280eb02e43d68979072a2d9c4b9897115a6109423388f30f661ec44be807502a620d406f8bfd093e05ec11a823314360a6c17b833f15de10244f0897681ab12b425987ad12f20e545b3897315a6198428b851b0962109401c846711de23dc4798a2b0f6625dc5e086e5112e121439881af0c7203544b981af072a2d9c15f8a1f17720244300855f054a0b3c16d8295134e088c0af815310c625f41f382670062018c08c811b168610ac52640d586f20e241c080d50ec225ca06ac3cf053607e41488a95095501b6330800700d9020e14a87b90f9101d64b8846712fa25e41f3803f00ea0a6c04183ce80eb25e41ca82ef00ea25da041c17b02ae070203ac4850dc901b61ca8425091a14dc4b8897304c22a1c27c82bf132e06bc50f8aab1772286c2af829502a6020a032c9770cc2109403286610f9a08a44b9406592f22f0400387230356278444b87390e6225c4269889906b2))))) (q (q (q (ReplayFast.packedGroup 6 0x24d432f866115a610740d78a1f1772109c15286ec832f209c4a486bb123601ec496893112e624d44bb8c0706ca15fc4fd88cd0ea21dbc43c8647164a2bac502830b16da009445786df131e04e42db809504c6203c0cb88e287430e843a18acb0c011bc64b7898d14051b7e5698b4e8bcf17545a785e704a514d649688270a961b7c302436580920c0c4b9426984d214d2118cbf904622fda184c02300420c0215cc2b905760d9216ac2d506120d92373c01900360c0205fc485017d032e0658a028dcb176c2ef85c08ad325ec2b486c0881b1aa420689768d9f1aec3d887b315a60c2c59744c78a761a6434a415592fe1aec0aa43618b8623a203cc97b16d6131c4be807906c20c5a366cab500091b1e50d8a6687370e6c05c8c708b3b343c33f89a916721672360c5b30f5e1f0a35fca0703651af65e38978869325bc5be8a7506910c1634a8d0f1a462ce40fd8b150cfe360c68f89631a161abc67b8d9505ce0c1437046b992fe24cc45e4303860625b2323c97f104e25243238a3d08391ade32f841c8bbb2de467b4225973608920aac94902a917360f686bb182917060c0899a865f1aec4bf432197c617344b942638642177419782630b810a0e0b182828b3b15440fd421d98f216720e0c973079e2b5c0ab821d03811ace4b68889011a0f3a234c2c308d11a9617384648d43286c638450d811a14321ebc97f09a22f0a032c96d090a119c0a2871102a60192033c3d700cd1a7e2e2845e8d2b329417945cd98f21732347cc79175d1a360c087328623112c05642e39966329c63182e319761194687895517320c42344c4c908251a1e16181748d0721a4374467787961a9233ac18102fe29b2335ca1f150d0bce2a682f28ccf30342e4466592fe2b4c10b466393c6281c261465b8f66085a32cc97b19de2132329c973012613e43bb4647919a2c92289c81b165d13ce6e580071b91068e279897e805300a405a896c805300a428981a3033225bc323896f1306071c22e81a312ee0604398875110d9191e4b8845d11a6197402a451380a2016c07b40558e62144c4bb40298052015407b464592de0f3c4f885ae86f7147c1bd46438e0e24045bf8102875307e41d48b9b16fe2e4c383890080f71ed4012890880cb01ec032440f92e62f8c37f840e8c53147c628461989a6116a22fcabf08bd184637f874a8b9b2fac2e4c6ff06350c462c38b39062116fe4b683990b7d16663f38d031a15165e07b89728afb01f456d422384c2088a2b5c0070ed915964b7845d0df90796010801f0032093c37b806883bf2e945d381df03ca075a293cb2d03ad149632f88968a47071c01f806289bb25e41618af4894b3294292449789a2274a23ec24902861174238c17f141d03a607486ee883729cc354803914dd089e113897a883325bc37b84dc8813329c38543f3805629244b743ab92f2235c4d843a388e210620c5c18b0cb225c21b4c74504bd015e4b7845d00ad0d965c1897686030c0459542e3818a0b8c23c435f82062e045bf43498a8631b2198cb910af90c1e3788c6c85e714ec22f82e3923e32ea168c96d073a299214bc24912de26e44ba404f92da024c027428d81da0cf213dc96f08ba1eea12fc761079d085624288d312e209640ae803b00b9074e4bf81eb083505f64b98093144a273c5624175858e0d92098c1ed04c214da081c4a501de10544e68b4681f725d432b82e2816725f43ec83e680bb125c4b8404d8c861fd2021c0c30a46147428c844708a61134021804d00ba09844bd897505be25e403e838512e60c640be897080bb25cc4bd897505be0e1403e897112f2192c356876101f6012401f804500ba1b0c36289e7000221c41e7813109c602ca07dc97b070a01f44b8871903a60c62059c597062d01765dd855c809b010c4bd80c312ea0b7c4bc864b0a4617243ab87590be601344ba870714fa25b2026cbbb0ab9010e061897505be25e41ca8447104e278c28c851d0a4600ac4b889730b921d5c3ac85f3104a1004499804304c21c1c4b6809316a6013414b828d15a101364ba89730e0e25b4049826112f20e5413d80b502060172021c0c3104e25d429182df12f200ac4b885c90eae1d642f98825126610044678973072a192c2268453088e278c28c851d13ea169c4ab8761016601242cc804d16da057c4b6809300862d4c1e7878f189502ce12782df12f2192c01589710b921d5c3ac85f3177625cc16082f5028a17ec05986950cca15945b68ad30dba25b42848a6501ee03ec4d5825708b60f9c10a8141093e097c0ba40b38be62eec2008971119e25cc347815f0c5a2db456986dd12da299407b80fb15fa0f9c3c78141016603442c0405d808625cc3c7864704460174359427b84c21c1c2df40c38186192c4ba423597fe075c6364227870a25aa112c0ef154a16220fdc547102106ee1ca801d052a2a620bec349068a0d7a07fc5270c9a22e2079cc6d154a0b4202ec05d12f1030e061897b155222cc4138897058e17344bc839501e62af202ec29500b903ce4b980c312f6209c4598aa9112e1d6438d836912ea17cc05e8a8d081201f44bd896b09c609f42c0813b1435030e55488b3104e225c3ac871b12ea17cc0fd89710b9a030c49987ad0f6a28445b484b10a2e146c2598973104e1d644ba85f312661ed400389f504c20dd416389791166) (q (ReplayFast.packedGroup 6 0x292424e802303021a3437986f70df230345bf8103099a228c16d848917121a144bb8c9b180e21e43978bcf1726230c42c88471a5614ec5a386050b6235ec6c68d0f0642253c6918ca5167232ec2a882e712ba33dc6858d1f0cfe151c0fd8d831b92135447a88e9048203d458480b5066a19cc24d4023929225ec048839512e6046435686bb1236209c0368ced039605c401c821912ee326c603887916ca121427487c9004629241ca81af06660b3c537829502ce159c50f82f68047008c0ba802c80472524695849d095a209c6038b93173603bc26689251146128c35d891b00f621e44238d8d10b235ec42b8119196602444b9802316fe2d1c10e8b89179e1a140a284951612098c3ac88970e62175c07e80331131098e4a48af9093a209c6038b93173603bc26688a3168e08745e782171b922f8c6ce86650d9e13246b58649000a14ec082826884332be424e89490d76246c413807b125a24c45f18119196625cc6ce826104b2264426f86ef1612303419983a909e617542eb856b1a561bcc5bf80ef0f6225dc64d84cd11460b6c3758c070e5e12244a188c310b2215c5c98bcf0d0a1814367810501ea20220b8c091149225244bd839512e61aec48d806d0cbe192c32b86610cca0b646818ced0cae192c4b9865f129225ec3308665047204640e58af9093a2ea426688a317262dfc5a3821d17121a146598c0d06421714048845f1a1e254c35d891b104e01ec4988007135e1be449686ad131e25dc3978c9b194a32ec17389031a562ce42a88a4904c62a1c12c8b0904c2094c569839517c601b40d786d7043225cc0ae88270d7625245b48217137a12cc0b8828307b508661678d7b0fa60864501803305c20ce45e042e1993625dc4968931104e36745028605101e03d45a282411ad6153a16cc97704c62a1c25884b316ce2d9452481af05ae092453742d7872a0a541488bb88433070c1d041a990660f6a08cc41d12920b5c41389490432252441388cd05d2252435d89730122209c1b282d9093e0e140118657030204644b9826106ca0e1416c8091072a1aec4a4865703020fac16c809112e60b840d443eb851a094c1f68a730dfa1b5c0cb411996ca0464250862f023a065a174c87912ed0b5e199896e843325a44bb411d81a61b5a08ccb65072a25243b5803f09d200c41f5848308d60b5c17480950126148c19e811d023203b410c825111ba1e1a24fc3850c1a071c0e184a10c5e065a20ec0910d5a25ca1f5ca9f0c1a0ba42c8436592f60b6616c8091005a25bc4b980910d5a29244a483950d76209c48d8935119a25dc3a888790ede2c9451e864706ca0c2a16cc091104e25240ba82c505b225ba1b2c1af0673109c20e86de85b302444a482c714da098c4bb428d817a2af2048c091104e25244bc88cd0f222832048c96f12f22524169867512f22524146896f07da1bf4048803111310b4e3a88976851b25e44a4896f119a209c146818110f225da146c979129225bc1f686fd051a1d444bb428d904e252435d891b00f624b44988973126a25e40118aeb0c8e001c3aa898f12ee231445785b7131620142c7420d8d06010c4bb41c1872a2af20dec74514a9058e15c824080470d944a480230c961f1a016ca87008625da011c827009225244b78977005a25ec1c2816312f20e54011818102f621e42428973037a25bc4bc897b057e0da20dec2ef053621aa011c16312f200b44a4882712ee301c1b280490d7625cc0d4897b070a25bc5398023049e00e432f80d3032e054c0e180bf103e229a011c97b070a29cc1ca896f0dae065c01186fd110e1bc4230846304aa096c0768abd01922b1a069c99d04a2091c1ca897b09d2120c23580ed158e0cf406982d30a4506a64138949058e0e544bd838512de29cc05f81bb032e29bc274824704a2120c23582d9051902fe4b7815303861bf405f81bc832f06ec1f3416392ee2524413802d119a2c8c4b787510cea1bf40488031113102464bd807d112100b64b78949104e25dc1b280490d76246c03d8973126a24c4496819712f20e54016818102f61a3437288790de61be424288c310b2215c423864d101e02443b08a1e812318fc177859f05362b5c04883390fe2238c2f485e3130d00b64b781cb093a2dfc08184cd1292209c4bb8c0717262d1c63c823f043a326c0cb8cb3179e25e45248395095a2494251853312e61aec48d893506ca01240d481450cbe1984016866515a6093c00385e7135e17f418586ed00020a944cb8567038100b6024819712ee12742568b7f020613344928c9b12de072c4a48827180e2e4c5a38c79047e128c10e853312f232cc5e781a90d7a29241ca89730d76246c49a865f0cc2199456985fd12e625bc0d782cf14de25f40a986fd110e04fc38c8731090a00b444f83eb1782127c213820c828b25e40d4896f14920e544a48827180e25cc35d891b126a21e4242871905de05144be829b0116058c3c78a0a883b02545af420d841a2d7a167c9730116058c5af81f5141506a64b78a49072a25244b986bb104e246c49a807b180e367468182c71a56098c43c883110da121442c88471ad61cc438c84e91af6363437e860d16ba33b4342894f0b0e25741d08dc90d5e36546c18b151672348c687853b198e0b3c0d443a1838a07241ca81930741098e15f8395129225cc35d88271236) (ReplayFast.packedGroup 6 0x7a2044c0f51612011c05a808909b9065e3e2819119661be465d821a82972dfc5a340358046070c35d8107006a25ec4b7817f0aca1aa401c86d700fa2242040c97b032e02f42ae40358386041c4bb80350102051407fc65b0ede002448d86bb0ea2233441381d5061624b43998bb10de61be440780ff0b6e20142c787d10afe199426487350bf21b8a0a2c023045225ca050c6bb1236209c03d892d131e1dbc004830b0e6614dc5d886f90272203c2db88050b1e295c3e8857f0bbe052c1e886e30d1102060e18977006a1dbc48d80230d76041c4b983f3151206ac1ca865b010202f42eb8bed0b1a0e2c49a807b125a041c5b684390386175c2c68a0100460b0c1ca800912de05fc2b289730d761d44466830b089a2ec4399803909be0b5c37986d714de16dc07f87c906b6290440282a511c6176c3ca408180462a240d58977010200d204bc6550bb102060e186bb020e263c32d80230a321474161839507e611dc3b78009123625bc0bf856512e603ec0c88751119a209c0ea830b00da1134274824f0df22ec449689910a6e1f2440780ff0b6e20143f888e30bbe1e541528a4114de05140ab82d6806b070c48d802312de05fc2b286bb020e25cc4bc83f3151206ac1ca82c317ba196c3d8830b00da113401a803916da1b5c21c82d707ce022c0408b530f1d00d60118979151211344b981c312361aec0368bdd0f6206ac32d830b104e146428e82c3072a0fcc23b896f08ba05fc2b28977020e03ec0c8803509d2093c4c88bc10f9210e416b83e7012e0d3c1ab815f16d6120201ac1c30d76041c4c7802312e6246c4bc8a8917ba06ec67687b10356196c6e485190a3a0e5423b8cb312de05fc2b28d6b03a634ac5bf8ad90396326c4bb8d7b181a340c07d8191104e0754185806d074e2e4c274824f0df224b44988991176212245ae87c90e5e03fc5e78b47171e113c29d8321129e343c65285871a4632ec59c82e719ee342c68f867f0d36362c3e986e1006a028461941bb92de11740bf855d169a286c09d87df00da18320cbc97b12de05fc2b28385037629cc0cb8a6f10ee1c1c1294107838625cc08386ad12f20b7c4bb40858f7a2e343df856d0f3a0212083c02312e603664b68259012602d40838bab12de05fc2b285310eaa0e1c06c80d71536280a10ecc9b12ee25e4658864f0a8108661838bfe841b25fc5038c1283f702d428541d38c862ea20e1c02312fe25cc28f81d282fb24dc0be41918dd2223433086b681a7141c4b6402392e625dc011897f01a60644356864b0dee22cc0d68521014d06b6399835d10d906464b780d3149225cc0118170828b2d940a289a282e325fc5d981a2828b071c0a240818116020450541458c021f2208ec021003e006405a8af681231ef45c6809082330fec37e40d3804625fc4b984f912f2034c32589770ea222cc466886d1136148441684be81df205429740ed8cae1852001c0030b85034e011897f12e613e4069852103d612da069c97912ee25cc01180a9919a25fc4b784f9034607ac3b0867b028609244cf8b23061902462aa869c80eb32c44bc85c5098d008e011896f1292024437b882702ea1aec1ca864b12920832011c023012225cc35d894901a6209c08e817b00ea0afc1b44075823232cc4a486bb12e6024401180d3104e01d408e8c0d12ee301c356868d0dee06b424481cb10f2230c465802d0df21bcc07f854b17262dfc57c8d9d1ad605ec11c8b890696340c1db872f171e253c0a280391492121407680ef02a6119c58484290b8a007c3e98d2b0b0e37241c2839506f202a45f18d7b01ea2aec1718cee81db0e1401880ed057e155a0a2ca49072a09844c88bbb051a18e415f878e823b25dc43c8485180e00b41ca86ad007213a407781c316ca04fc4c8883b051a0b1c43640ef870a1dac0cb84010f6a29ca076c385072a00c454a829b0aad01d6011838501220e5441380d312e61ab457c834b0396046465986bb129236746818831051a264403a817b0d1a261c5f186f30dee1be460680fb0e1a2dfc5c98ba9035a08e45a3848906422e242e28d2b13b221ac584829b12ee307c43c8759090a2a54076839505360cf41a2826481db372436d8435125a14d442c88570e5e03d46bd86cf018a329c6318cef129e0bcc53d859c80eb25cc4a486bb01a6008c04886ad072a20c41468991122e01d430688270dd203ec5b2876b09d200c40c886fa81a7008c04889731292197c32586570cc206041c280ef0cca05c44a486bb12e6024457c849d0cae192c5d484cd03962e4c5bf8b4718f2326c41380230cc2197c0778665093e33bc6e481811a5608fc256892509460d2c08c8cb31b3a340c13082591386095412d8b09181a12245c48bcf0d0a253c06980230cc2252432b864b0cbe03bc33289730302024435d891700ea096c12a81450dfa04743b540d39ad6161c06984ff094235ec2888be30642329455d8cbb01ea0c1408b825108c61da2069c38514e60e5407680d304a2094c3b5828d0dfa2ac423084ae81db0e1453983950dae280c3b586fd08c6118407684af06322ac4064837882e32d940dd8a7314de034c0cb414588c611841fd83f7164d03be4b98091004600b65248677035e265c3634023929225ec048839512e6046435686bb1236209c03d892d12622f8c0368ced039632cc6ce8d0315f2))) (q (q (ReplayFast.packedGroup 6 0x2ea40e581af168e133464d8c0d18f22e3c11f8489043a001c013896f009225ec26883850bd6179412c816b0b82221c4ff4007961200d40c0865f00821aec0038933104e014a020c5cb12de072c5c98b7f181a064c4bc873d14ae1e7c3cb897b070a33bc6958dcb0c523674032851b00de006400d801d00621b5c13880b3048e10a4370804080cb25bc4bd84d113a620b459180bf0c6a071c01886d700c61f7c1f28a8e806b25e43a8897300ca29b428f803480cb25ec4bc8751119a25cc01d896f0c522c94055842700c901e64b6897b12e601ac0138979007625bc0d7806480df25bc4bd84d1166e09242be807d028601e4105406592f60e140de857c8077233432582df0c52204a012c3bd000a25e439e88cd0ea2009c4bd802507620e2452b87990f3625cc27b803b0cbe019428f806f0d76001c41385c715d6263c457813880df25ec1de84e512e501961d884d10b9a274c31e80071266014e2e3898f11a100ee4bc875112e600ec4b783bd09a2014c28f8a6d09c9014e1de89d30d261afc536403b919a192c16f88130c5225ca012c047077a00144bc873d119a1d44013897b09a20e144b680b500de064c5868973035e13dc0358603007621e402a863d0456146c0b580650f3e0094029406f92f21d444bd896f116611ec1cc8bca808302244db403b927209640c086570daa010401d891c80cb25b403581af161a0ef42688041123a065410a816b0a7e0154029816f048e087a020c13f0082108451083ce804f009c554897b00ca31c2013c97700f6072c4a48dcb14262aa4023897b09a20e146778d2b1ad600144bc8cb1119a1cf43a8864f193625cc0d7827313a630346ce83bd13d60f2c6bd8731116617d450d8b7f06ee2b641d285730646012408184cd05b6228c4a184890d0a087418185cb17262d1c1908ca500de19646c586b5166a0f8c0e38a5b004e1f7a03dcaa912f60194638897712de22cc4a48a13155225ec4bc89eb00f625ca032c949155202e405d83d712e5011e0028097008e019404e80a712ee24ac40a88ab03ee1cb43ac8bad01420acc30d865f0a261d6c38b40a780ca011c1638aa9150d028625a80ff12d902760028155014225cc4bd802d00c902064678657113901e613f874680e71bdc32581ac80cb025c4bc878b12ed011e002809700e6046c40a809d008e02d44b6844b061627bc44b4047812e02844b9809d00f201cc4bb8815000a22ac3c58c7d0a4a225c330831112da09641ce804708ce01940ab8080813b0014554807900e60dd44b980a680f3025c4bc878b12ed01ce0508107012e00140aa8973102a25dc4558c7d00e602844b9897b14922aa44a48c7101720f5a039cc29112e060403c800502aa02844b988cf135a0604242807280f302e4524897b070a06bc268899f1436287c13c827d019e0274189897d019501ce4bd8c710a36145c5248385035e134403c80730232296a03cc99f143e0f3c13c837913260e3c03c4107812e25e43c5897681ff0b1c4bb87591782156c2d9816917cd0366342895080f30b9403c87188143025c40a80a112de192c33c88ad0dee188c193800502aa036407f852102ea25dc456864b10da205437b81ad067e1d9c4b687e50b6a276422c40ff81b2025c40a80a112de0014083894701fe25da083c5cf119625dc07fc81512de22b40aa864b0dee188c193897303d60dd449585ef03ee1f2c19f8607175a1f942da83b310de1b4c1cf880f08b22bb405d839a81b3025c40a80a112de192c45686f7000a05544bd80d90a4205d44ec896d035a25da06cc0a112f60e144ef896f0dee02f462789730c4a25ea050c09712f21e2c4bb4097812e0554002409792e608a2044cca500de33da040c2bf058a1aca03dc49712fd00961d286088047096c4054005804a25ec002802303860ed41c2853112d900960028023005625e44bb82df038500160e18949004a008c4b980050072070c35d807b004625bc0bf8565000a25cc27f875480f725ec4b7817f0aca0e1420d4025804a25da01cc3bb09fe0a6420f83a2804b008c4b7817f0aca117400283bb12e605740e186bb123600940e1802312de05fc00283bb12e6057427f86bb0a3e2f7432d87b101b20c2c01c86d701020a8c0d4846e804b06cc41382c700f62164044846905960b344bc8081132e0d0400380250986109c050408992e6001427f8754810303fc4bc4005820e070c1da8004806b25ec1c283c309a20f6433181f306f619b44c9827d063a0c52002c1c31292008c002803503861aec0838973010210344bc40058386041c4bb800512f2051407f40058046070c35d8107006a245c40b807b12ee1cb45448bdd0f6200142eb8b6d0c3622ac42786ce800b303464d8b7f15b212b40e186bb020e074c2668925093200d41d384890a66008c4b9891715122f740dd8ced0d0a1ec40d5865b1b920e5423b896f02fe159440b807b126224b45f187411a56072c4bb8d7b1a06263c04b8b9309d22d744a7814b06421a546878d23167215444ae80051936303401a81c30d76041c0e9896f0396008c0bf8a8917ba1ec40d5865b012e2e4c0a58321194a15944b9847709d22d744c78917037633b440b807b126224b44bb8d031a3e342c0cb8cf6800b19fc2a38d8312b61f14185819111ea32cc4c886f911d22be4397824101122c8410180050252) (ReplayFast.packedGroup 6 0x29844b6400380062e5c56a42d592da25e42c288d70bda0f741d7400395aa252c68b8d1906aa23a43f9800282db05b44c4423f824206620abc5f902ad04460a582bb022102fe68188df017e29c41aa8d0b03ae08fa10cc53b043104466818ced12f6237c05f81110f7d09ce4b68b0b152614f20a5cced0d2a29dc676897b11be02fc0a5873e84e311740a184cb14b9086614c8c67048e09c2082cb91020a075c13f8b4883b307643ef419585fa0ee20a9cb39019f14a42cc80ce81e72c245be854306922c244b68c6d0d9a03ca099c88113e204ca07fcbc102a5028607f81950141046618482d5047a0862050c27312c2028408c848e851b0b844b24119813a0a346c882e1023105be53f816e85c31d046b5400b8886002a16dc4ef00150b6608184ee85af07e4277426f8d3e29dc1358c671a16033c2e9826e837322dc0dc42d18d1e172416842d3981a199c168c5d10a0908f618486e704790b3e5658b9c82732ce409c42c59052129a15fc8df04e104e62a8813884e3161c59c8106832b35ec1388423032906ae3908970827306ac09c426f95aa15442878961014e123c04e8279165205c212dc4090bb904e66b58138847f096c6334181847e2e5c13741079812041c0c040d392da024c06985450a110ace1908c68827303fc09c80990566123a0c0c0a704f2060215cc0bf16722b5407f8139014e123c04e827902e236341a889648567023413c8171084635ec4b2422591a62e2a0aac6a518ce0894123815485330d2c11f4225869603620aac587167205520d5c50f12c20264247808d0e8209e20aacc09020e025c13c81548207127408181aa83f30cc40fc82248143365c05041719b2e05c2146cd970e910a0e6ca80a0812f365404b42799b2a05c2139cd711afd09c66b788fc8197329c2a640999b3a0262053cd9d014d031606280ca84df11e4065426b8d0a032a134c0c5129d08fe23c8950800f001c11f426598f208fa115cb7908c9082e5bc8cf8836b09840da820a82f705ec4bf4153902a054a0b5c16b12fd088e28a896c822708ac4bf40f381e6044a032c2b100c904a626281288443088c11041ad835a25fa12bc58305d5043e681834b11bd042e4b686e10216095c08780f884c72074623415391562d8a09ec153027909764bf8933102e24543d686a284b70c8453b41598ea2056212ac75115d5094e40a808084a323ac5044247869614a209ec13d13c908e65be896f193625dc21b8241156a29d43244235803225cc01089d113863132011c475004504363f6843108560432115c6c50f6e22d20b4cbcd12e62f8c37f8168843f07dc185886c82d305a45ff421b8af216920bdc5f304d500d60bd8034842b25e423f8045058a1382088cd0b0dce319a087cd8b1b1a200c3e98431021e0442106c1ed03d61e82105c0490d21080e3b8882d13da301a0f4c14315d1074e1a9842c83871c4c43f41bf8e121c0c2d841b383662d4a088c111131106f602480f0812325c439f809109d506ee5e68a7106aa08c411a41b3880213e43da41959b2a06520d6c9490f4106ae24e835e835313bc4514197943e0e541bc4195820e2a0a0c8cced0439060604e848e82eb0e94564415789b2104a081c157020505c66ce883882df36543a4416b89a2306a0b4cc6d0a4e03ca0a2c96f028a22ec249415b92da02d41684157954a2cea0aac08d091d052e68582b918cd05164b785030c3a166c1e4413992c2041c2118d7a81ff35bc07f4129996225e44a186990a6502264bb8c9b0111046e5cd8414823323e46c94107962a257a07fcb151b09033e6888d248197343c4a940bf9a1e3492055c4ad1249002e00589248153248449240a79b92242a050cdc9122502766e4890e8133372c48540979b96244a046cdcb121d01ee2d1860b16a9008e27e802280f3278c10640738d8225ea02ac45d00a901be2be897a80cb0ab40df4053970a17ea020c62912fd00ee27e825c806b0f040ad402595520262003c10309550016003897f000a252435d87a10f6e209c38a830b1266075401286d10e6500964b9800712fe252435d800512da02d412c8375104e1e8438a897b0f6e0e141858035011a0e7453e8be716262e540ba8157004a225201ac007000a25fc41386bb12921c543d087b706ea25ec1c2896d12f20b4c2988a2c804b119c4b7400792ee001c01289730082148428f8035000a0dd401d896f149205c2023c249028601dc0134041800e00141ba897309f207ac25b403b916601ca01ac005089625e41c488cd12ee07dc375402d92821be44578928804b25dc4b986ad0049009e0f584d318a900960028973000e0094290851f12f21d441378375015100964b68973000e00141ba80b5004a25b44b98027000e00141ba802d006a1cc444c802f145230f201ac97312f223343a8889b03d61f52016c97312f2233432588b3154e07ac3ea402792de25e4459875108f60014003837512da25cc05a802512e625bc325897911661d4423d88cd154e07ac3ea4025841a291a003c977000e25ec0138025006a25bc0168972806b1bdc32588b312e60ccc31481ac804b001c013897b12da02d40e889d9103225cc286826f12dd001e0138cef12f6011c6b5800512f232c43a8864f119a1cf40128d7b00f20ec41c483fd0b96295c4b9804917262be43cf87990f3600ec24e896f16fe)) (q (ReplayFast.packedGroup 6 0x92411b897502860e7c1c28315044e09fc4b987010f1e001458b89710e8e195c07580bd016a0d844b64231858e1d4411842378e8a25ea075caa101d608da04cc83f01310526049839902910c0e4bd807d09ae0e140a74293981a0c6a145c1eb0c31021e0438bf2850b001419c896f0286183c6768ad7079e1e3c3b4803517e60c045ae8d7b0fa6319c53c8106845b08b40ff428386620f9a11cc51f04720d1c1e1423989f225ca04fc09f0625084e0028212844b0a2c1428292843325c432b8224805b1ff40164097800a0c0a046c08d012e0a0a0aac2390b85009e10c802702a905160a2897684af001412b897e84c71e4c131897e82b3192c0ac401f803e25ba0b4c00502d101664ba805912fd0ece2b4897686fb0f0c1be897e82c305844d0407380e625da1d8c95712fd049609289768653137c4bf42bd804e189213cc3cd004e265210dc41912ed0196032897682af25e4403873d057a15e42b682790b52086c464815685cf228c15085f084f30ca44008728813330244ae809904f2023604682e681ab2e4c4b8800501a902765c98971000a2f34221408d813a009c04643af92fe1b142d6405f80be25fa028c05112fd00de01b897e863b0c744bf419d833a25fa06cc02701b10c46188897e831306244bf4139804e04e204bc027012d0266013809887532b744bf425584aa25fa0b5c02702d501e60138078874f27144bf43a3804e0f5a020c0270081068e01381a28087010c4bf40c3818625fa1d0ca2d12fd0e7e25e897e836306c44bf4013804e004a1cdc02709e906de0db897e872f009c25c438f872e25fa004c00912fd0e2e613897e871319cc4bf437b918225fa095c02702550dd6338897e866f009c19b436b8ede25fa1b4c02718790d9601384fa86c32f7c4bf42df85be25fa1afc0270c610d760138c1286b7009c4e943598cfa25fa1abcad312fd0d4e561897e86a3009c30f42eb85d625fa091c12312fd0d3e0138998868f009c1a3434b804e12ea1a4c5a712fd0d1631b897e867f24cc4bf4327804e1302191c92d12fd0bb6486897e84eb1ecc4bf422f922225fa114c93112fd078e362897e83c31ec44bf41dd928a25fa0dcca1712fd06ae01385a0834b1b0c4bf418592fe1b143d9876c80bf017c4bb82df00862a244bc405f904e25240c2805f12ed06164bc896912ed017e41389490d0e010c543405192e6252441389330f5a0834047832a807b007400d896d016a00f201bc97715ba00dc3b08972806f050c1ca824900ae19044bb8add072a2b7c0a1824908ba11c40188037072a060c4f8829b0cd6111454a4037834a01440f0805f03c6016c0ee803705ea1a9c242847305360f3c0c281ed068225cc0af81ab02b506165448641072a26fc0c289bf0c821aec37b87c7151a165a0c2c24d030a02f405a8616830b0e344c4897309b608bc191405788ba00c40c28057053627c20acc65704e9009e4bb822903721d444ba894915d6056456e82df14da1cc44b8896f0cba1bf4002830509a609240a18339113200bc4cf8bbd149605941f38077004e25ca0dcc973067e25e44bb897504522b744b8834512de06e4109ca49049207ac269845b060a06bc4cf8326837308a41a2896f0062007419f824912ee25d456e897103d625e40dc85170a360ce4136846100a624bc29141b9868a08a44bb897515ba209c19f8979129225bc4b881c7007e09240f58339060a1b5c1368ae305da1cc432e820f042606e21a2c22912ee25d441389791292030c24589b8867f25dc1148975000a2b744b8429797820a5a0fcc97b00fa07e219cc96f00622262114c22912e5053e0a78316866b25bc0c1827083772b543f381ba859b003c00882cd1279027e573809e84e325bc1248270866717cc4bf432383ce10ba02cc6c300b10aae116807706450a4e155829310c906763b7817a830b06645d08594809f0984383804e80d3050c3074037830a02ec5454021817600da00fc24902fe1dfc0ce40198032007c0108068866311740a1840514b909a65c8862a832325dc4bc864f1962326c6818bcf04d203141a5819086430c84248803306190c9e1e78a1f0d010c8e42981ff09ce07b443a4231838225e20a7c14f00dd07e604f806e81c300145e68b0903f228dc118409f862e038404f8ace847b1a5429d823d16010c865178490863b25243b78a2c86330b041e7403d8ac200f42cb417185ee2a5458d40a78a1e2584053817105cd0c564bd827d044d08c6118831a831325244b34037859a062401b431192ea25242c94111806625bc124811116dd0c364b7845d0c410c1e27186b0860b134c1ac41bb9a062b544a581bb06c109d632e86d712e10016002897482db08ec13a816c860725bc5be8ad9170225c44418b91181a2d1c19042fd92de00c40f18a02826302d429f872b09a20bf2043c131010d0bf608e89ca85e709240a1807d0a7e009a115caa304550ba634f891f0a7508ae64d822a822327240cc410f821e0442162c9750e0e195c4cd83830baa0b1215fc779057d036606c85290b0e2ce44ae8c09013209e404682e7890e26fc247404792ea00145c8896d15262c2c6068429159a011c0eb411194ee340c08842e59936096a0dec971119e10940de8a8a85c7050c0cc428d92e21cfc34e857a84af25c4469825706d505c604e8279051a05c2170c0490b0a) (ReplayFast.packedGroup 6 0x25cc05c80bb074501064b98040809b25742878359011a35ac0b7404796fa2d1a013c97317c61842012ca370525001e012897900ce001c4b789750c9625dc459875110d900964bd8385062a01ac037802503e207bc0cb4025804a25c4003896f12f625d4325897711660c54035838513be138c03e806710da020412786f7013d0096037800712de25ec4ba864b062a01ac1c289df0a36145c4bb807d09c6019c012897b00de0c54035838503e207bc0cb4025809a00944248b93010228e2012cc9b00de30340038b7d15b200145e680b7015212644bd822704fe138c03e8385062e0c5403589df0a2e146c02687a903ae2cec45184890a661cdc093896f12ea192c4bb88b31a56019c6778b4705a21a54252805b035601ec0138bcd004a326c4bd84e31ad62d6c2368be118da2ffc023839b1af5009e012806712f60e1418a806b00fa138c18b800712de25dc45989df00de145c4ba864b000a146c02681271a56089c64d8c0d179a1cdc5be8ad9016e02a424c827f0f52075c59d88a3091214cc5a382d119de1a54252805b035601ec13383e7007e009c6bd8417082221b42d582c70ea22bbc3654027804a25ec113827f022e326c0378c0d000e2df456c8bcd016e2cec451848915f22d1c16884a519de1a5405484990a6625d44b7897711660a0418a806b070a34ac0338d6b004e011c65984ed0ea217dc58487830ac203943bd408192ea1d640e8896d0e0e2d5c2ea81c280f7200c0b6886d058e0de202dc00712de22cc03380251ad627ac1de83e1196635ec6c58026809b0014003896f12f625d43258977116601f42718385062e089c0a3814107f20f941f881ab03f208ec12782450cde00cc071804d02e6016c080898880df25dc003896f062a01ac4bd83850086277a035c00712de019c035897312ea192c05d897b14361e3c21c844112b2078c033800712de25dc4d0839080d7001c4b789750c9602d44b680bb017202f44bd84e300fa0e140338977060630ac4cf8315062e22cc0b58a1b06da145c28d836f088204ec5ab89730e0e25c4002898510da2c6417f87370f521d441f380cd018e014c01f8063034e1c42033c97b137e019c0358c71017202ec4cf8315066d01ae4bc897b00ce13444df800712de0e144ba864b12ee22cc4f5832700fa09e418a831714360c7c1bb40678f2625d2012c02500ce1e4c4ba4067804a019c003896f074e25d2033c07b12ee01ac4bc897b00ce25c4002807d004a001c4b782c7070a25cc4ba864b00de030c5f4896d0e66160418983fe80f725ec271406f874e06940f18bc080d70094003896f036225d2033c00712de009445689750f26094a012c973004a25ec4df82bc804b00944ba800712de22b4129404d92f6135c03e8317029e2f22012c97b000e25bc4ba8067004a01344bc88150d0e0702026c8150a5d00964df8c71070a00944bc88cd0099019e4ba806712f21e2c4bb406780d625ec05c80bb00ce26fc0b5406792f630344b88005179a02740038b7d016a2c242c482a1114612245c985430606135c1c2862f03ae0b442af806b00ce35ec4ba896f01de32cc0378a1b062901be05a8d2b15f202744b88005179a001c5be8b09114612245c98543060625ec26b8cef12e62f8c0b486ff160a03840658aa305ca08ac08b8299048e04e40aa825080d707ac4b9406780ce07ac4b9406792f60e144b8847f12ea02f44bd84d700fa001c4b7864b072e053c4df806b049e14e44b98261025613dc0ae811f07aa019a035c971000a01bc4bd807d09ae08041ff4027800e25bc677897b14ee011c01383090dce04643a38be080ab1cc444c4007800e03ac4bd897712ea1e2c4bc8815115619dc02a89710cae02044f489bf091501560028a4902ee2532003c00712e5011e677897b04b61024123829916720262003c975053a00144b88657046e26fc4bb8105008e03ac4bd8977046e25d414e800512e2001c32b89bf09a2074405a806b162604dc467869704fe0bca023c96d01f617540e14007820a0b540758977046e25ec4ba829d000a25c410189bf12f21d444ea81f312da25dc11b829d000a25c44bc807b16fe2e4457c82d911a603ac4bd89750cae26fc02a875113aa193c65880ed040634ac6b58c0d19de2a4c05a8131023a14fc6bd87d310560b1458580df000e250c2448c9b179e009c53b8303008d07ce002897112f2195c38380fb0baa08cc1b383d105e20d7a082c0ed01d625dc11b897b12ea0a7400289710406195c6958b91137e35ac6068cef055e0ac41c1896d16162a4c05a82d7020a0a740028237137e25c415780eb12f625d432b82b1070625b403580b512ee1d642688b13026e233c34b827f05e504164bc8cb10c9e01ec469805516fe04c457c811d0a7e35ec06f80070fa6250c2448be3020a17140138c9b14ed03b60758977046e25ec4ba829d000a25c4101835f01d625ec4ba8237137e0a7400289710cae093c16a8977040613441c281ed03ea07cc4cb895914a61bbc13e896d04c2102c0e88b1312f203b44ea8837150a0fba16ac74512f50a76075897b07ea0c1418a8745079d08de11b897901d625ec1c289df017202ec1d18972846f03ac4bd84d112ea0e144bb8973177e0d6c00283cb079a1a8450d8377074a0a7410cc9710ea225b410c870700c20b52075c0eb0f2625d2075c97b00fa)))) (q (q (ReplayFast.packedGroup 6 0xbc3988305177a267c525816504920a2c4b9404f92e601d4606803901aa18cc03d875112f2326c24c80bb046233b44b882151af601ac38b8485008a0b1c1ca82ef05ea001426985170a3632cc695809d172607ac23681a309f2014c57f83e907c62f8c0c7804f0ca6282c6b58d8b091220bc18080e1064a345c033407b80ea25cc3b0899f034501e61188cec808f00140f5896f0492011a03ac06b0e2e12145e084390ea232cc4bc8d2b11161d64163803912e200145e680d5013a2e4c003805f066605ec4b98be3031e25bc5bf8ba90f6a340c37f8761146e072c524840110b20e541e7872516a635ec0a1829b098a2e2404580930c1e2a5419e8b09193633b40b88543179e10f463682d3181a2ffc11e814b05ca09ac59c8d0b0aa2029c56a852b02c61efa035c9bf00d501ce39888b3067101be0038333031101ae3c9806312e5019e53b8c670d3e0362032c005060a29241b4403992ee25cc01c897509a607ac27c835104060d2a031c1eb06b9013e4b981eb09f208d2023c26d0426014c4b7801d007e0ce40e3803108c224bc031404192ea195c38388d5143100e64ba83a912ed00b6016836512e500b6020896f12ea00141248793008e07b44b9802d08fa00e40f48b3109ce0542016c9730ec20104002897712ea25bc3c9804703c607b405881a5178225cc0bc8bf3009e2cc40a8821f015a139c016842513b9013e4b984ff0ec20c744bc847f05460e545488a1f02e1011e0238ced12de25d43c98041000a326c5e68b7f15b202dc0558c0d093209246b581cb12e6063c0bc84890a66019432b815917262ea40138695009e25d4032865f008219841ab897300720cfc449404f809e340c0be8b5d04d6237c4d08b09107e1ed42a1840f04b6342c69582b880cb25cc4ba8793008225dc032803916621e8201cc96f08ba09240a1817f0342072412185af049a00e43ee802310ce0a7c16740658f26268443c88590f69013e3c98b310f41011e4b7800500fa09243808972808325bc0028249028625ec003807d09c611f418381ff01462b1a016c73114960ce41ed401b92de05fc1384015919a17da001c0030036147c027896d003600145c88979008225ec001801505b626fc6768c0d12ea25dc327897119620cbc50e80471286019405280731a0601d46b5802d12e625e4020897b000626fc002897112ea013c4b68b03073201cc00d8789016a0e34298851d143a06144bb836b11ae01d41dd8065065e13fc2ff82250ea2114c21f82df00d625bc037858b027e0764125402d9af62c0c0338d2b12e606a428c851d016a0e641c68c9b0912042c10e8191017e161c59c804d0ea200b44d081d505be2ec40368229071225bc2d8833b03be0aca03ac97912ee00144ba835912e101ce020897b143a25d400189bf13f21f3c03987db0fae2cc4002897112ee28fc5a04065800a25d432b8970809f000c4bc801b008225ec28f89bf0075011e6068c9b093100ee002897112ea0cbc24680610cc9006e0018977000a25c44bc89bf12ea195c469887902c225ca00ac0051722040a001c003166e0d744b9401392e206fc04882bb0519000e001800512ea25c41d48976800725d4009832f000a000c4b8896d0e0e01044bd897912ee0dac0308b6d0621004e4b9801300360e945a5863b001a0054228834e803725d44bc8003000a08644bb4003808225ec03c803b1662006c4b781b7012e2be4001403b92ee00144b889750036086c4bc8af9172225bc5be8c0d110601e4549804700ca063458584290076000a023c04112f6011c2d9897500f22d02023c977008225ec03c8a1d0f86006c4b7808112ea0dd437b800512e2190403d80470e06025c0a28af90005011e03c8975003625bc19786f70691000e0208ced181a001400d896f16fa2b645c0897111062e44277897500f2011c132848900ea32c42e28d2b1ad602d404082db025225ec4bb8375065e1bdc54989790c9e340c1cc80c51936161c0878a771672319c685834904c21c1c4b98be31616024c02785bf04e603d407c80490006170c08488e9010a23d43c980a0810325d4002897103ba1c241d8407b92ee00144b8897506b225e203cc0b5148e01e200dc01b016a291c03cc97300f1006e00d83990c761fdc4b9406f8292024c4da839912ea00144b8897712f20b842ac857508760f9c02780e912021a2c06e82fc80d700144b888d312ea195421e89731716095c27f809304c20cb201dc977008225ec50e812512f215d44ba800512e2234c3a88a3104ee0ecc5a0401b808225ec4ba801b0f26085a00dc00512e225d4020897b16622c0c4bb897906d609d432a80b50a020b2c16383ad06c60e1c03588d7143a0cbc1ac8793005a07544d087a3089202944b98401064608a41c4803b0b6e17fc15383ab14ae156415483d1044a012417082890c5a165c00d813f050e0d14086840680d702d4228850080cf00145c88af90ee9016e5c881028083016c0fd804112ea1e4c00289710cae016c197896d0e0e019c2a4817480cf001402089750f2625c44bc8657065e25b41b085d5091a1c1c2c287ea80b726fc4ba800512e2195c4bb804107160e1402d8531017a03ec4b6405b92ea25dc00289790c4e28ec1d28218808325dc0028971008225e402d89bf12ea1d444ea816112e5016e4ba897912ee00140fd821902ea) (q (ReplayFast.packedGroup 6 0x8600a8020805300540144019802a006200ec0150039028e00a8184814300542b8409f802a017a04ec01506d500ee00a803a813700543c94099802a2682026c015009900de00a8036812f00541554059802a016204ac0150621024600a80a0811b00541314087802a0972042c015129225fa041c0150d71010e00a804281030054413897e80ff00541c74009802a002203dc015071101e600a837a80ef00543b64075802a0ca2039c015156d01be00a836080d700540ea4065802a0d5a031c01506a5017600a812280ab005447f4053802a0c8a025c0151439011e00a8228808b00540f1403f802a2cc201ec01503c100d600a81b8806300540d2402f802a0cba00fc96f12fa007a016ca650e8d00564ba8239002a25da010c97700e201dc03e8b310ae2005c41683c7078a22043518645030e109411782ed005625e41b589051436008419987b5104a0774466837d005a030406d8372805b005c01589790e7a25dc598857112da00b4002897b00a100b62de81570e1d00a62b88b311342023a00ccb310ae2248c12e803912de09240a1845d00ce2974198804f080601c44338a69031627c400c8001025e1c740144019966215c4491825d12de019c038803908ba050c2018249009e0cc4534897713e204bc0008a5d00321d4c19985d90051006612e803912de117459885711246050c201806700e20924027833114d227c4097800112ee219c52e802d005e1e142c187810666006446c402f8f2e1cf446b80290e0e16f436c402d966215c4491825d0072235c1c9802f12ee0dac59885711246097401c8583033a0ccc4b981130dba20b4018818b0c8200b44b7403192ee0dac2c1833312e601241c98c410b7d00be4b683990b721e3405a803d12de09240a1845d010e019c52e833107ce04840cc80db009500a64b680b507320de401480db047e0f9a016c271004f01dc033401992f2235c39e82610c2625cc29680490b7d005e4bb8015807225c40028bcd01aa02740038015056e0ad4000882903ee1d5c6818019002a1d5c4148001007225c40028017002a20a415a82b7007e25bc1c889730059005e4bc88cd113622cc02a84d312de00bc4ce8143060a05dc04d8ad7133e005a00cc05f0f260dac4b98be3031e25bc5d4829712f232cc37f8031006a28dc0a180190e4a079c1478d7b05fe082464d84c5171234ac6768027000a0cac1ef813c804f2d74180826f181a009a01fc03912e200fc0d78972807f00e44b88015000225cc018ca4904bd005600a879312e600b64df8062803b2cf40c24015802a25ca00cc03912e20564039886c802f25bc39888ab1496020c5de4015805a018c02e8017005a007401c8971000a0d946bd84d308da00c44b7801512f200e44b88045000a07ac00c8b7d00722e4c5a3824f12de00544bc803912e2011405d88b30c9621b46598d2b16fa2b64606800503d61bfc5e6809d1726001c08d88a30912011c28b851b12de192c4bc8053007d011e1a1866f15f2326c3b28bcf17c6009c53b86a50ca603cc5ff82410416033c09c80790a55006600c830100722e4c4b7864b008e145c28d88b3002a32cc4bc81eb0dfe2be40328053007d0196606809d12e200145e68b7d15b22e4c08d88a30912009c5f18d2b000e08143298ced01e61a7c5ff82e5019e04e42a9852a80bb00e44b88005005a134c0f5846d002e00744b788b30c9621b400a897900ba32cc6068971000a2f3404e8b930206228c24482e700ca326c5e74065981a00145e6800700ca326c0138a7680cb1a940c0405d92de1d94180864903ca0dfa023cb7d168d00fe43682c70c7e058444e4031802e00b4213899f0345007601c8971000a134c23681eb084e09240a1819317e609b4023801512f2084c5248065003a00fc018899f0a360d2c02981cd041e02cc02e846b040d011e2138193007225c426983510346058428d899f008e00bc4bc8899119a2c8a016c03912e2001437f8017055a109c5e680d5013a001c4d0805f04ea06140f18be3031e25bc5d4806f09ce08bc3da81ad146e09240a18c9b1ad600b45df84010452340c39284a31af633b4299804f00ce01fc0358971000a326c4b78249179a2ea451b81e30dfe001c39888a500e601543e980c901a2088c2ea82931a56129417482bf16ba16c43b48705130d01ae12a8979196629243568bcf075e241c695887d0b76025429d8b53057e0f3c56b878f06aa2c145374067828609245b886aa809f01dc1164017807225c40028bcd01aa0274003830b00d6013c4368731115622cc6b5802d12de2ea402a80731af609240a188a3006600bc64d84a300ce26841d0889512e62f8c4bc8cb30dfe183c51b8ced0e4a2e245e78d2b010a0a4c1748a770302161c3b08395002e001c4b9803912e2001459880510ae20aac3e983010102041a00bcd03021e0a1459c8017020e01d403b87d280eb0e844bc800712e61d8450f83cf007225c400281430c1e33b46598bcf05d20c2c4d088951a5612141248075009201ec0bd85d701f901ee6598979134200e44b88005000e043c14d8b39067a0bdc08381671b1a01ec6084085807225c4002824912da02d412c8495073a119c22a84cf01a20842040cc6702a501ee42381ed0f6901d64bc83cf143e0a6c177406780720c2c035804f10da22cc4b88005115601cc269896f00aa) (ReplayFast.packedGroup 5 0x60c019811100be09ec254401f800a25c45448038802300144b8803905862a1c4b9800512e200e404f896f002a009c4bd800d005a1c1c4df848d0022139c36e80a3007a019446780f1088e010421c8049072a1d8418c401192e600144b8802d013e005400f848d12de009c4bd814304921c1c01c804f005625cc00a809f12de019c03882490286013c013897b005a00144b88039005e25cc1ca8015013e25bc03380710492050c027800512e200e4006802d0e0e0b0c21c80610ca218b41e7819700ae0a6c34080db077e0f9c0ed8010805f01945b6805500020cd4322402b91b20164138806500a9007e246896f004e25ec0a182490e0e00e405e88d900b20c3403280c90dba01a200ac00512e200e400a897b005a1c1c017855d017a025200ac0990056027c4b7801f002900ae002865712e1007e4b9802f01060e54025802d000a25c438380390586026c03788cf00e601b43998bbb00761234051803d150e01940788453088e10e403c80490bc2176c0de86c90582210c2b783ce802b00bc016800512e21c1c03a8395009600e404f896f08ba25dc161809b00d6233c03987331776029401d848d0146011c029803d150e01940788bed003e0054175401f88a6111c03c80490aee1ffc33482f50826167c393814c800b007c002896f1512010c4bb401f802e25d2002c08712e600144ba807b12f62924042808100ee25cc161897500f625ec015845d1492024c00f407781562fcc01f808b00ed024e3ee83c50d01021e00b897480f70014013405197820c82016c017005a11344b6839d016a005c1618370805b005c4b680b5005a15744bd402d805a027c4b7402d92e600b4124801702b6050c04d809900f60284043803f012600540284093811e025c141407b92e6027c04c809b0286005c22e824d049225b416482c3073a02d40ad82dd01261d844b88225119e195c03d82c3088e1fea03dc07717e601ec4b982c3016a039c14889c108a6304406d819a80f7115c4f880a706821f7c1f3815f052a01ec4b9896d016a0b744b8839d03fa28cc17d81b501a501ee05680b10a3a262203bc97303da06cc3c7402d813625cc0a1801708ba00144b8804b005e25dc124896d05920b0c1ce80b500ee195c01f83ad0a02024c02188cf08a601ac036819b00f62d4c06b802d0f1e03dc024822081630e741c0834d032901a65b98972804f01a44b9401b92e600144b78027003502b64b984f103a5017e44083cf111e1a02008c96f04921174171400f85962912006c00d001e004402f86448157050c1248bf3009e07b461c40a9943615240f68c20814f1e3c3b1807102660f3a02fc01500bd))) (q (q (ReplayFast.packedGroup 4 0x5400f8024800b001c4b98001001a25d404f896f001e1d8400b8977013a25c404d84ff026a1fdc322829f16ee25b410c8061074a18ec2298004803325cc0e2897d16d6022c5658115015d003e4ba8017001e25c40108975001a25cc0038003005600fc050809f013208340478018804325d404f896e803300643d283c5078e1912007c975013e25cc001800712ea25bc014801b0042019a003c00312f6001c013896f008625da003c973000600044ba80070ec200b44bd838506e6241416382cd001e1e3c313896d061e01f4013812d184225bc4b8824f07ba1904015870700c500b64ba802d0c96000c4bd896f004d00b64ba80b512da00b4383897112e602ec05c802f000d00b64ba809b005900be18a81ce805b000c03f897b00fa0c54054402b813625d200fc6ff12e500565e680038002000a008c001196100360008978800b25d450c804500a100064ba8973000a25c401c800d00021d844404001802200ac4b98015002200144b88039013e25bc0f68bf3003e00d40188045001a25dc01b80ff12e60e54013897b0286117401682c3000a25c4229844717820c84000805d014e0a941f3819f05f100ae4b980150ec2027c4b781ed17e600c4022800512e200e4013897b001a050c1248977005a1c1c04e8585155a19542b183210922) (ReplayFast.packedGroup 3 0x72426d80188003005400f801112ea00340008003000e34ac04d800f1a0635ac4b88b9111a6195c221800b013e02644bb896f16fe2f8c0c78c9b0c9e1d4401384a31142231c6768943115e001402d8a370e4a087401080891a1635ec0128191021e345c68c8a710026161c59c87f9001221f4585804d0a8630340dd40258022007c00a80031a5600044ba800d000a35ec0078d0312e2027c4b7802719da2e445f1897700b600840448d0b0886063c51b8725043a193c0058c9b0946250c04d8d6b0ef2161c46f8b3915aa024447a88e90b86013400a8975013e2dfc4b789711b163634219887b07a63034134840e8043)) (q (ReplayFast.packedGroup 1 0x1c0008975001a026c00e88cd013a0232000c975002e25d404f89730ec200040968905004609344b78645028605fc23e845d078a0a443ef87470036) (ReplayFast.packedGroup 0 0x12ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004000000004000001000000000000020088410000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004000000004000001000000000000020088410000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004000000004000001000000000000020088410000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 82, 87, 91, 101, 156, 182, 218, 231, 235] 0x88004000000004000001000000000000020088410000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
