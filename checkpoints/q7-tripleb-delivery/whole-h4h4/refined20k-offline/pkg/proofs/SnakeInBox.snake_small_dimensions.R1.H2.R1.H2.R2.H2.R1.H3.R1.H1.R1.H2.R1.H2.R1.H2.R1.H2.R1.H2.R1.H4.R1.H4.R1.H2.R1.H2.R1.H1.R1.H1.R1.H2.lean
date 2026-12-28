import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635469893)) (.fork (leaf 0x1c619c32863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee15c1b817)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d638c6586b)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcf597242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0xd219c32849) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e43b869) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x129822)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ca1b432825) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc05792f0)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x5d03a)) (.fork (leaf 0x19226444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf7de825a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1a432863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11b806)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x10817b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b8a6)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc39837) (leaf 0x1448d8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe35bf24e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3382f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12222408809)) (.fork (leaf 0x10e18d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1d439833) (leaf 0x140850))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x123816)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb355f2bc)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2844f81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1b43284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfbdf025c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1a432845) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2844e88d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1de39c6786f)) (.fork (leaf 0xf61cc29833) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c71863)) (.fork (leaf 0x1d61ec35863) (leaf 0x125643484))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbc5712e0)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5)) (.fork (leaf 0x18622c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf3de0258)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be36c678cb)) (.fork (leaf 0x14227c4e891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xcb58f240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1308b0)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0xe619431843) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2644a893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c437851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd159b244)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb155b2b4)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239434865)) (.fork (leaf 0x1be2844f897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da39452865)) (.fork (leaf 0xfa1b43584d) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c63897)) (.fork (leaf 0xea19431825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b817) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61bc3582b) (leaf 0x13a844))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023e478881)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf1ddc256)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1bc33847) (leaf 0x115623444))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe45c1380)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1de1bc35867) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xffdf825e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2744a815) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb5563234)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d5254)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1bc34867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12789e)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1b42682d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11f88e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x13a2344580d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdc5b1360)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ec3584b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4e01c)) (.fork (leaf 0x13224444809) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de4258)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1bc2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcd593242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x14224447889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431843) (leaf 0x131832))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xba16c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0x10c16f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122894)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe95cb252)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0x1ca1d432845) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da394628a5)) (.fork (leaf 0xda1ac3284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x6704e)) (.fork (leaf 0x11e23445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf8dea25a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3646b897)) (.fork (leaf 0xda19431825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf0dda256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21dc2b837) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x13e2444788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xff5f725e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea35462895)) (.fork (leaf 0xe619c31823) (leaf 0x10760740c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61d439853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd45a1246)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb4561234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023e4748b9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xed5d3254)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ea1d439865) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xda1942682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc4d82302)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfc5f13e0)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1a432825) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1e61ec39833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb035e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x126645274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7)) (.fork (leaf 0x18624c41803) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf4de2258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6a8d3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3ac718ab)) (.fork (leaf 0xde19c2782f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x121812)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xde13c1780f)) (.fork (leaf 0x11018f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1025fd260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd259d338)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21a433829) (leaf 0x138840))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb255d2b8)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x105159) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1be2844f88f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d439835) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de39c63867)) (.fork (leaf 0xe21b43284d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f23c)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2102202402803004)) (.fork (leaf 0x19623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef25c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca19431845) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf61cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd9dac248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba56d236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c460881)) (.fork (leaf 0x12622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xca58d240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1005f93f0)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4c897) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1e61d439833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6565234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1a433827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xe21bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc6d8623e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744680d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f8ae)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca1a432825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x5702e)) (.fork (leaf 0x19224444809) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21a433865) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728e3)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x106a0b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xce595242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a228448889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x10a16f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738e3)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea19422825) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b435865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x6604c)) (.fork (leaf 0x1922a444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf85e925a)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca1a432863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1722d41c835)) (.fork (leaf 0x1ae27c4b893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61dc39833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x124898)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021f42e83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf05d9256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c23746d89d)) (.fork (leaf 0xde19c31847) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc33857) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x10f18d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfedf63ea)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a895)) (.fork (leaf 0xe619c31843) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61d439863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x123896)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11a804)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe0dba24c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc4581300)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x13a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf03de)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1a432845) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2844e81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109147) (leaf 0xbcd722e2)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x85)) (.fork (leaf 0x14624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf45e1258)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678cb)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1dc33857) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcbd9031e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10d18f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x101dfc260)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c698c3)) (.fork (leaf 0xe619431823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2744a893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021c437831) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c244)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a433849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb1d5c2b6)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021e42c839) (leaf 0x1468dc))) (.fork (.fork (leaf 0x104159) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2844f88f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d439865) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x79072)) (.fork (leaf 0x15623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfadee25c)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xca18c22825) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd95ab248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb9d6c236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023c470881)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf25dd256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc39837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc9d8c240)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61bc3686b) (leaf 0x139842))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x110a1f)) (.fork (leaf 0xf61cc3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xee5d53a8)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1a433847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe25bd24e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc658523e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744888d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12f82e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca1a432845) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf61cc2d853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d88a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x4f01e)) (.fork (leaf 0x15224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xcdd94242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x102dfe3fa)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69893)) (.fork (leaf 0xd619431823) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1422741081d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c437869) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd0d9a244)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021e434859) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe9dcc252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a859)) (.fork (leaf 0x1ca19422825) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2844f897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da39462865)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x6a054)) (.fork (leaf 0x15623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf95eb25a)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3646b897)) (.fork (leaf 0xea19431845) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc31833) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd85a9248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8d6a236)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f478881)) (.fork (leaf 0x1021fc3d86f) (leaf 0x148860))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf15db256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc39867) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x19e2444788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xff5f73ec)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1c61cc33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd4da2246)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1ec3985b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1a433863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1be2fc4f897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21d432835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12781e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1da1b43284d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744688b) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfcdf225c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1d434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2744681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b124a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61ac2582b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x87)) (.fork (leaf 0x18628c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee19c2b837) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x121892)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1025fd3f8)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd619c31843) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21c434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb2d5e2ba)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12a824)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c6585b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c53867)) (.fork (leaf 0xe21b42682d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1962ac45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1b434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22844c889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12589a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbbd702de)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x20238460881)) (.fork (leaf 0x14622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12c8a8)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0xde1ac2782f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x107163) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x10e1ed)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x104a07) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12b826)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce1a433847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21dc39857) (leaf 0x144858))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21bc3582f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc758723e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ca1d436865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbfd782ee)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x5b036)) (.fork (leaf 0x15226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21a433865) (leaf 0x13783e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e43b875) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe7dc838e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d638c658ab)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xced96242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fa27ec9c10d821d02275c80d0df6181a26ec475145e11da269c6f513061c5a267c80b046913064e28329145a0c92194c329138912f637a89ca896b15044e544b385a20b2c11944b18896114c05a8481047110b616e842c8947059c237445d92ca2542222c1cd1379110e004892f12f6269221fc8ad115e08d221dc9c50f7224a43eb443787f6152221ac63f137110c641c84308867219443089d686a70d4c1aa8232886320ec11f442f8c8626e2216c2d5046510ae0838109047110a63f887f50469109e1a8834f046510963ed89c4841b271c40c820d10390c663f7831887d70f6c1f584218fde216220fc32f066a08e220ece611ce10b161628ca6881f0b1465243f7858a328a1fac2c519410fce1628c9e84ff09fc5dc43f184fe2eda1f7c27f17690fa613f8bb287b309fc5d84287850e2eaa1eac28717510f461438ba687970a1c5d243c1850e2e8a147c28f17190e6e1478b8a87230a3c5c4438b851e2e1a1b4c28f17090d9e0058b7c85730ae4595436585722ca21b1c2b9164d0d7e15c8b2482ff05fc58542ad855a2bea1aec2ad15f10ad615a8aec850b0ad4575428195ba0a041428ace86b70a045654359936e1e7a1abc9b30bbd0ac64da82b0868721545388858868326ec055831d87c203e218dc805063321e44294311869608ca187c9c509ca0c2e1548320810f021c11942f9848a183c3fd860685ef03f44dd42c7997632f4155c79d05562712162cc9b00023272161c1c913790b064dd80f9005a03fa15fc929137a016c4e242bd916622d411a42bb93860bfc0238306856f2c0c58282998c32271a147cb81048e2e0a143cb9f174205ae4de816b0d5e2722141cb8f141e2e4213fcbad04d22eba13dcb6d16d62d045038b4280172cbc005828905722d9c13d8b1b16562cec00582b902fe2d9c13d8b69169e2d445a08b43166e2ca415d8b1884f72d645ab8b1113fe2c4a005c2bd057e0ae45968289163e0adc58782ad16020a6413f8283050e0a3c13d800b1cde39b4548400b80162a7a13dc27b15590a3e1478ab6850f0a1c562428385062b5213fc27f15c90a6614c8af2857f2cbc59f42bd85720a240bf8b5316aa2d045a18b2f16762cac58e82bb96162c0c4fc8b0485030a0455c824315750a061408abc85732c8412b8b22851305fc15b8b0c82ff0ae415d8289050a0a0456f8ae115b22b345678ac9157a05fc55d42bb856a2bba15cc2ad15f90ade15b82b505322bc215bc2ad15fd0ad6573800315d10ab657a824515ed0a6613f828915c509fe141827f15a50a0e143828315850a1e147828715690a3e14782991cda39ac547429980162a72147c27b15550a2613f828515a109fe141827f15810a0e143828315650a1e14382891cd639a4546428980162a6a143c27b15510a1613f8281157d09fe141827f15610a0e14182851cd2399c545428580162a62141c27b154d0a0613f8aaf05020a0c7328e63150d0a0e0058a94850309ec551427f84fe0a047338e6515110a060058a9684ff2a9413dc9b51541002e4d88a9280130024528800a84f30024527800a84ef0024526800a84eb0024525800a84df002451e800a800f0024513800a800b00144f3800684d300144f2800684af00144f18006800700144f08006800300044ef8002848f00044ee8002848b00044ed8002848700044ec8002847f26dc4d989d2847326d44d889d0846b26cc4db89ce846726c44da89cc8463002c4d68008845f002c4d38008845b2674005422b9326002a113c9370015089649a800a844722440054215911e002a109c88d00150846445800a841b1e9c00342098f46001a103c777000508163ba800283fb1a5400141f38d26000a0f5c62f000d071e3158006837717fc00341b98bf2001a0d8c5cf000506662e580028327171c001417f8b8a000a0bec0070b8600120bdc0070b8200120bcc0070b7e00120bbc0070b7a00120bac0070b7600120b9c0070b7200120b8c0030b6e00020b7c0030b6a00020b6c0030b6600020b4c0030b6200020afc0030b5e00020acc0030b5a000209ec5a9001104ee2d380088273162c00441378b12002209ac587001104ce2c08008825b15fc00441298a160022093c5090011048e283800882430fcc00440f787de002207ac2c700090396162800481c70b0c00240e18582001206fc2bf0009037615e800481b70aec00240d98572001206ac2b70009030e15a800481830a1c00040bf84f6002205ec277001102ee0bf8004817305f400240b782f6001205ac179000902ce0bb8004816305d400240af82e6001204dc1710009025e0b78004812b05b4002408782760002042c1370001020e09980008103030c002407f8182001203ec0bf000901ee05e800480ef02ec002407581720012039c0b7000901c605a800480df02cc002406d81620012035c087000101a6040800080cf01f4000406580f60002031c0770009018603a8004809701cc002404780e2001201bc06f000900ce0368004806301ac002402f80d20012016c067000900ae0328004805300cc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a5e123869684fb001c13e432386462712183c30713850c1618289c286030c044e1473584f2267a195c32b13890c8619089c48e5b25544e5472b80122692394c94f13951c8e3a089c08e3f255c4e5471d92a6272a38cc951139503ee07d89ba81f303e44dd453f8a7e272a333c667137519ae12286068cd319ac4dd46638cc626ea332c669137516ae33289ba89171cf44e044878e7227021c8c0090b550d8e243848b13a90ad61c8836316ea2ddc5b68b6b04f61c641b18b7504f62dac5b68b770cee2d645ae8b47165e0ad238cc9b9021e2d5c5ae8b47165e0ad21b1c3630e321c741b18b2f056a2d24598835f039a0adc1ae82850cfa0d6c56389ed15911c761b18b43168e2cbc15a471996822d1c59782b48e2b27043a985ba8e23219c1a142e985c60ba4119470d9396260c37a862a8ddf034c06882328ddb26e43a6861708691bae4dd826d00aa03e2203c407046503fe07f89ba8cfb19f456d45558aaa38d236dc5551c650d8e1b18b62856f0adc58341cd839a2c5236cc92112191b5e4e1804300c60c0236ac9151236142a365c21d14220882364ce0f12563842361c1510176087a35ecd11066e344a35ccc410e56310a35bcd5f107a358235acc410e5a310a359c27307ce1ac633080fa840b215410285d88d5f0b0411c46a993860bfc06e83008d4b1efc17288548d3f32041398c7e8d3b313c6208c4314491a6642089d686070c0c4e144f1937203a450180e689d313c44e2893109d2272234ac2a908f11a4e0b384768d23270c2f6c30713d60c0a02ec05d0bda26ea347c9190c8d07460e889bc8d1b09cc3b189bd137613d402d82c28d13058c4de468788662162341c2930902113a340c9b901e227ac076467f92a61fcc4e345ff89de061c25f4273938217fc13989bc8bff1da44dd45d18c4e198a2c0c58113950c9e19389c488e71b14363823486cf100c262844a851f11cc4e4428989ea17fa143c2430ba10a0e35587250e3109fe3fd87f70469040e4dd82f713fa040a0bfc85714ea214a005c2830cfe09fc14382ad173a0a3c0058b2f02fe2cdc1b3827b1695002e1b3827b05122d3c5b2800b16fd19fe32f8bc685072f645eb867f05062f2233fc2ad17320f541f8839b8cbe2f12156c39b0cfe0d8c5b282ad05122d4233fcb7b06c62d845ab8b5916f22db45048b6a86c70ab45a68b2f056b0a0459942ad850205fc59c428186c619fc34082ad056a19f41404681856e2c2233fc1cd162d19f633f867d13762b5c2f68ad88cff27144de8ad900be2b5a33ecad700ba2b6233dcc8d000e323a33cccc9000a332a338ccd70f7e3362336c66d1376366c1f38d988cdb36641f18d9a8b73381426b8e068aab16e471885551c5d16e62dc89ca86cb394413c8e52857339640048e5a851305fc59e82b9039a0a2458d417f86ca19b415b817e8cdb073458c42b796060adc4dc80931609197e5dd89c10d922ef2163ccbd058e27241578cba8cbb024432dc9c710ce26e232ac4cf046a1ebc4294653937a076c0278444839b2c440568b1283932dac5b6868b0d0a08fa04bc9bd0392025c0e6464f847e193612b82388c970a8c171828a8c93000416982910515191e4868a731211191647688da891f37a42478dea8c87200430686068c83271c3208a77103d190640b89c68c7f0d1419f82388c5f028c11c462d9abe358442389c68c57272c4a78a7712a90c461a383108c5301b4038821a8c3f020403d821a8a87150c4e54619938a107c11c8051098118164e589810c0722944a7460186d603641b8431d937624a415f831d138917fe154846e8bfb227444f8234838f26ec33281c70bf319c411f41e783ca079c11942bb93860c1c15d8453089603942fc45fb8856010407545f9816a08e22fbc641137117d60c385f3829a075c0d145f183ce02222f7c7b10f6e08d202ec05d1379179e24084830471179620d8419046517864e28327065627cc1f189ba8273001409c81370591177e4e3881d14d6207a0e3c9bb0cca071c33145dd883e0c022edc059064d176640c89c68baf08f411c45d584c61cea2e9cde911ce37aa2e7c845109208fa200c5cf0802241a2e7c907115627222e6c21b13ee087a26bc4d71385172e241814f089d1726241814f08a1171e4e482a10902171623c8a1508e5170e439887f13ad1706346868f13ad16fe306863a8b7b26f44e2858709de155c19081c901aa025c11c44cf901a133a2ddc9c10d761bf439d45b99c5e38c44b389c68b6f27043b186f50e7d16d63a9873a8b6722a44538234864b0c944e245b197ea302a120cc410482310a2d7c88110bd16b652a866a820304044dd45a99042271a285c9770a15169e4de81d3142a11122d1c8d514da23622d0c69f0d2d09d670c82751c35167e6f48deb11da23bc11f459d820626ea07ec9bb13f603f2056c0ad0c5226ea2c6cd351a8d09be6d3826f1b51161671d85848b1727243c982070afd162639f89c08b0f271427783248a43148472245858a42390a2c1c8e111be275a1f1c88907c627122c0c547143e14f22bfc8d7139115d64e488a50ad7260c35588d08acb27244698a8511ad1586360890c8aaf26f427784448a5337a42428dea8a4338fc13b8e408a23198c4dd450d8dfe1bf411a450b92fe275a284c6fb0df208d2283c6c11219074e0e989bc8a0b0aac4e4450183d6) (ReplayFast.packedGroup 6 0x8fa48ec299137123de139873e91eb076c021854491e71b0448c8910880f1e0c3be4405880a101a478c9c91305238601c80cf030a1cf246fc14f0345236e4e5855303da14fa46cc9b904b6023c07448d78312121a133c2670e7d05860b0874488271054209823291ab13540a9819b8336285c0ce45f183ae076c11c45c58b8a2722054c0a9011e17c2469c25f0b6d234602181db03411a3e360868e919f096c0a3819c9197272c4b0889b0e3122e601d81910e79228e17582ed0465228645088a3046922c63c8879c915f1ef4429489190d2271a447c86910ce270c4dc84cb008a0c0214ac295138520266b78d531a6e34fa3edc9c908fe158c23c47d99b8e377a3ebcdc71bb50fbe6dd8d8f07dd1f566b28d788f9f34ec6aa47cd9a76353a3e5cd171a590b1e1638d008f7333ac680467b99d6341a338c67b0ce11ede6238c5a8f5f311c63045558aaa30c23d0cc1b18611a7e60d8c36883b1074605436986d22f9a33ccbcd17cd197e1b48be08c9f2f345f045fb87e61f6c6b343f387e61f646a843f387e61f5c69e43f387161f54697438b86b61a7c68c435b858e19e468142c7858e0d6c1c583f319610b1e1638cec86b717ec1ad87cf18e517ee2dc87cd18b916e62be87cb189115f62aa87b9186515562aa87b71839155620e87af181910761ec865f17ed0f661b483d917c50da61e08369179d0d1600e801b1372032c2fd4035801e00341218057096600d219fc3450fc61fa419f864e87db266c3d042b387da0aca1c6c57d07190a061408808850b0a045ae82850b722dca1e0c281078210745af427584ea15523eec7dd0aa91fae13a87ea911b1f743f5488b9bca37da444cde71be9221e6f28df490db370c6ea48439b86374a41fcd8507ed20f66ae8d729077356c6b948339aba35c2418cd5b1ae120b669a8d489057343469148259a1e348a410cd0f1a49207e1f48cf6858b319c162481d98d20b1240dcc3f18a5206661f8c54902f304c6134815982a30a2005c00b1805203e0058c0090132d741e0428190120a0459a480996622d2215cce4905710fc672382b887ab3924726439b9c8e3932156c2ad17d50ade1568be880170ab40058bec856b0adc5e842ad90120e6c1f883d5056a0ab45cd4809856e2f523f6c2b717a50ae672582b88a4338f429045559c5a15523f5ce2b0aa91b6e71486da8fbf389c36d42759c0609d23eece0104e919f66ff867c8cdb37f433e440f9bf6103a1fbcd9707ed0fd66ca83f484df364c137866d1b4109be1378dae8fb735343eccd390faf34ac3eacd150d3f33fc33cc2c719d10fa665b83e887a332d41e843cb99660f2a338ccaf07150b1e1f986710cf232b41638cbe8cf319e466646718ce2336a162cc7b05890d7e63b835e86bb31d41ae467b98e20d6a1f9c7cf07e619ec637869f190519ee33d8c908f9f31643e6cc450f9730bc3dccc190f6f30243d7cbf30cbf2f7c1ecc36917950f065b8828486d316e432f83d907822e4c5b783688cbf197c5df45b996b610765988b44839b2b240e64365958e073215cc41d05720d9472b42b98572397a20ec41d0b720d9472a45b98572397213ac2751c2e16e4706427584ea388233ec67d1c2a16e4705467d84ea387a207c40f1c2616e4704440f84ea38721fbc3f70cda36921fbc26f1b650fd61fa866d1b450fd61378db087df0fbc3368d9e87df09bc6d643e987d20fbc1638cc687df19e466a43e98ce2338a1e8c3d107d20b1c66243e98cf2334a1e8c67119c10f2e1e583d1058e330a1e8c67919a10f2e3388cde87170e2c1e582c719810f2e33c8cce871719c466e42c5858a0e2c34f8c8a871719ec64c435f881e0d7c34f8c8886bf19ec64b435d87ee0d7434f8c8686bb19ec64a435b87ea0d6c34f8c8486b719ec64942b7856e0fbc15a8b9707a10ade32f8bc2850b0a141f483cb07162e52142c65f178107361af81cd056e0d74142835b0cf90f9e6c58d8910d2271a1f1c3e307ce26ea33fc5530ab619fa09fc247031e058409f46999abe358431686988c8b27243c686448efb00043d787930ef9181e12286090c0d184612286110c0d09e613c899e8113091404780888d2b27242b686948c97000432547ad848e0ffc0a4813e8f571ce44e04643848a190a3d4c2450c85168612385a08be309142f8428b80020a441fe828a801300244d245bf8b7e26e23d3c2450c0d13ae12284ea85bf0b5c16782df063627123d2c371145e0dca3d1c07b00da0dba3cfc06f00fe0dba31ec37513fa0dba217c9b90c7a295c217418184d2120c0ae81d7029e06022a2c19f141606822a0c9cb0a8a28ec2a040fd81fa0402062c25701891dce2a289ca8a7b14f44e545478a8e272a237c46f1391001e00387728f3b00043be479991a627223c5c8db13911dee46a89c88ef309dc4cb4777800a1eb23bac8d113911dc646c89c88edf1f5c4e245a584f21692076c0ed137118ee31d89b88e7f1cfc4e0473b8e7627023b6c81f138d1da640d89c6888721fc221476780020a2a3aec81d138d1d3e3ef89c48e8b091c09f4741848a0222073c0e7137103c607889b881d303a44dc40eb81d626e2077c0ef13710bfe17f89c28e7b090c01a41cf839e26f217ec2fd13850b2600282c888e311c44e4447988f2272223bc477139111d623a89c88e6f09a40c041cb839626f203cc00300f1))) (q (ReplayFast.packedGroup 6 0x2b8445689c902962b7c0c789bc95c31eec2cd89c70ff2145c29785250a6a21543ce889110ce26e44e184c515c2270c262808306ce114406f80af047201042ee89c50efa27240b189bc95c32b844e184c50efa1e54237828f0952129c3a2843905752b864e282cf0bda0aec57084390e8a063c4de4ae188a2051456e4adf8d121d1256dc14b15b52b7656185dd93860b3c2ee4adb852a0d9c4e14ad982c611ba56bc04113ed2b560a5821895a7000c11f45ed81be038c2f64655863621e43da865495a3016c4dd4acf937a073c4f881d0959b051c565c25b04312b2602d85bc958f052c225402b8056040a131c26304312b164e082730dea2542561c04104712b060ab89bc91e3058c47847518e961d440cf4abf81b203d4229889508f12af62c48273088905060c581410e8a055c4de4abb85ee01bc07c4ab995660b043008238956f33ec68e8ce70f712ad64c18728956726ec08380a101fd2ac6074807501d52abe1f0866f81560daa2fcc66f0bf129660ce80b1033d19964dd85ab14b21992059c21901660872556c10b021a2752555c0f50471017e3d9899680bb017c02e89c495531204553c29308912a9603e8075042d2a8e2a98366954309ec1e08a1316ad265e4408852907f22441f1838f10b91f76134823e8b53271c2d48768856b1b245ee89bd1792077c15a8be517f10d961b287dc87cf0f9c41f43ef932e0f9c1f7440f86ca103a137c3e704dd1fb636487ec8ce311fc33843cb88fe0f2a2dcc6c9039a16e463043d188fe0f4240fc47f103d0ade36482b6953f1b2415a4369839a1b241b442ad8d920ab21adc6c908fe07341ad42c7839a1b2423f82c68aab1b240e685548afb1b240e6857c87e7073423f86c907e50e2e0e686c908fe0e2c696465f839a1b2432f4a9d839a1b242dc8c5a87b31b240e683d887831b240e683c084f71b240e6827a902f002c40b481580162052446c365111909d61b282748fd70d943f5467d86ca19f2336c3650cd921b64cb886c9087265c42143f587ce0fd21fbc3e71b0e0fda54dc9971b7d2a664cb8dc082cb05943a24a9784660c4454ac2a706d500de0ce803703452a4e11c85e705261132282c913122e275a157c2af0a0903be07789e901d92a463ff880104692a3e5438a8d81be08e2545c04504b62352481c9030e7527f643389fc951331041298c4289fb1bd427e4a8786f60e0c4ea4a7b85a60b641194a7393961bd44c2872892d725ac37a4a7196da19dc5b54a5f93821bd44e085b70ec6297c39c441d839a1b245ee841c94db219c42a4a6b91361c7a52dc25b01d1295e198833313a9294643c885e949f107c14f832a85330a5414c85d893ef26e407589f701dd29360a9804509aa069a525c6bd1a0a29066728cee947b346c68e86bd19ca1ee2516c5210fbe16145164a3588e6241a519c3e311020c82407c1470441002e364880f0016077c5ed400b856e002a4cbcdb5115636da364cb8f02aa2e421b2c6c91392265c4de41cd93860d9402481cc945b393c15c4a278c4219aa511c039098e054c0ce42898512272246fc1d711bd0f261e483b6944302b4313836e943f260c4528958943b0f8c43e837494272db40878b6a841308243b84a0f80aa01644dd88811389282615483d306e9281e02b8a00940b226c4ac4a0180721cf20dcc6670372198a4ffc9cb130a1c7233ac9850af20dd2339c6730cea275a4fec6170bb116a652b85a8838f26ec11f85e9038d18764dd866f0c3a199a4c4c4d502a62354225803d131127ee27384be8f4f18843d3400992fe00224fcc9030e5123763cd88dc93db0a943b3486f90de271a4f5c03d0e7914464dd86270a2113762f384dc93cf0274045420984121dd24f2c0b904711c86313872093c737c46f985291bae37724f0c77f0f39078e5f781e317e10a164e4815d09061372140cc410e5e310a13dc28104f60a124efcd1b13bb33bc68241df97de077c5f849db9abe0e1c6b049d9847217c401f8954933326644e249d393920a3c516847693a3372c6ee49cf8122179a4e6c5790ada1c724dfcc17183d26de1558374936b054c10c49b38aa615224d8c1010c0210aa398cc410e62310a2e7cd5f0b9e35824d7c15308a100264968008935b0a9c23744f789ee26f24d5c2e705c208ca23fcca9052a32aa23ec47f08f9268e4d189c8935315b44c789c8934f2db45b589a5824a04ac11c49a3854e17124d0cd571ad9022e0458740933f0914119499d80b223824cdc9151236275a4ccc79b12521d3a4cbce0f09ee384223ec47d13a91c9e393823e932b182c33549938cd2296c2d54991898e17fa4c4c29104651f9e0b587748fcb1f9c3f289d6930f0334067823292f7248c489890e8f0b1e143be49739386132c02282fe92df0334067841292d715b42bc872892cf26e401f812b01d525560cf8a0d0349254e35485f1033d25462438a5f0e7d253e0f781ed114525362658153129a06340ce494d8996054c148893b0339252612f873e9277062c119493987ae032c1db45a38b46272249bc6bf0d7608d245bc3ff07fa08ca455c8b71396105e20b88ab139124d644d88930b0215b44e44933828e24c60b1874491b326e406688d881530d2c06680a8925f051c0c1874492570c0451483048b431aec2d04925912e226411a4407912e101a2bdc5710af61ca248fc8e311ca) (q (ReplayFast.packedGroup 6 0x27f22ebc23b0bad1cce4dc804504b6039a23bc46f01b611da35ac803100e08d2346c7bb10062152344c8070c4a19aa1b1c6890d1904366208c430d6a1ccc4eb410b821604341b1842a8d3b314434e8c2b186920a648f8770902727141938a2b06491e561408731047d1b5e3fc85dd90ce2152030c9c3098a1772023c04700c2039a343c867138d018e03188588b0f029c3a04557818e032411940318a5e145c2cd80311386155c2c34485890a125c4e4823911da2b4a2c3c9c10dea161c262814b06ce114414984850932271c11c89c911d223ac4de89c1031e23444a8875f0eca10cc343834310aa1efc3ca4557828e155a2eac6a90dae08e22c4ca991b9d155e01889c10a6a14bc4de8557027e272453e84410ff2271a2c3c7f9138d155e4b089c689d3125c11c406390aa0d0c1f18062855727242738476828303e450180fa827f063c4984031829600c40c789bc806300c4297853515c622944e440858dea020e4c28958806304fc28b852f0a6a13a401889b9048e04fc26780830a2e14bc29285350a66052c0428141031e26f20a0c9c10ea616dc4dd874515c62b7c4e4874502d6091c4e0877b055618f43cb850d046a189432189c6810b27042ab818b0e8a05ac4a1893d028202144b089c6810b131c22880e1047200dc12f858904e61a244de85a30be202122abc6f503161d144ac88f1137913a6274814b0e8a2b7c12384cf13821bd44ac89c306ce25844e344e9831e26f21b7c37114560dba042c9c500a6155a018c14b006204fc12384cf0a5e14d4042818f137902164e08ae313921102031c7bf0ed100c6123859b027e133c04189c10a2e14bc29285350a66250c49e89c712ca25840a585cd123a13a41f1885310b2270c3df889115ce1314149895108a209cc05d823900820c042c3803100c6021425481ca89d3271c4b289610296173441489c7137a052c12384cf031e1d14571816b1392168c3b88a5f0ef60aac4e284e9137617541ba805b046a1894190866b10261a92414c18b098e096c3a28451006e026c414491d8a2e14bc4e389610296131c225482981c208e238bcad1137917563cb89b6827f271c09f893d1282166c28b852f0a6a25944b089c302960d9c14985d51386052c26284510b9a02ec11c80410b0e063c4de45d593721ef4536458793861d14571816b1392168c3bd8771138a0aac27482cf083e17744488ada827f020c29285350a6614bc09f89c10de904fe4e0818b028e1d140b58587100a251c2ea89c90ef60aac31e836f137602b44de813f0c131d8c38b45d582c626f22c3c74512b223c44de456580b6161a0a2c89110a9036605583708107270437a8083028a166c4e387f9048e270429785250a6a14cc0a580d90296166c4e387f90a5e14d44e185d50c121594448885510b20d0c3df83e31052271419a8a5f137626f40278586905308e45608745031e26f22b2c6090a6a14bc0a580830aca063c4de456593861d14560823900822b8c4e484c50bba27140b589bd11e222942d140d993721c4443389c510aa216435289c3123a252c1f189c513821d140b5856501b2254413986571051252e321823503621cec3a980d909de26f248ec18f137920a64dd8759937a1da456440d9938a27040a084cb083e178448280d90e7608e43ac80368acb02b41f184e909ca15944e482ab10520daa3cac27307c61da64e289bd00a613bc19280630aad185602880fc8c132704292852f0a2e052c4e189c70ff2037c06c80f506ce2584304849b08f22254220460981ea036406f89c3138217b42538abf08f211022eac18b008a132c46744b7815626ea041c1450106252c29a852f0a2e24fc0a584b7031e26f225bc4b7138e1fe44e0874515c6272453e85d5098a270a2eac9c70896114406f8295015e23bc4768239000608fc42487690b52185404986091372086449b85d4896f062c3a289bd0d12055c4e48a7d098e112c06f823911a2270a21ec74d0c2e18ea041c59b0a2e14bc29a843d0b36271c3fc85170a5e14d404187bf096e214c42a821110ca270c0a587f913821d1457189c9137a1bd457289508107271c3fc89c10a2e14bc29a87950106021457189c9123a219443089c3151a270437a4a8d92a22b944de491d93821bd42cd89c70ff227041a189c510b20f8c3ca808512a209cc4de84ef14be26ec02d85bd0b0e018c222443d8316051c3a2891d13821bd44e387f915ce21540c5874515d210f412f89050e7524764e48163137910f64e38219043e026c5468961087a1d74049c09312392a362638037151a112a574c9c703161d143fc89c1114223c44de4ae189962b82573c18b10ce26e44e180450996233a572c08311e225643af876512c2256c4eb84c511d2114256fc8f113792b76028823895b721641a185e091431ba44b289588f2b14bc29a814b0e8a063c4de41458b36271c29785250a6a2b6c3dd814488831bd44c18958887b212448f828f80060e0411c41458f0605a40b788a10ff221543ce889110ce26e40a2818f137905162208083051e270c448878302d205bc45087f90efa27141678144851f10f44e9828f0f2a2712220c9c302d205bc45084c50e8a11044e1877d138a0b3c2f68adf15b9110634489c8828b270c2208447028a107c1834ae38d121d12570c04503392b7e0ab89bc95b7145c297853515b6) (ReplayFast.packedGroup 6 0x1f761c088450fb919be2bb866e9763344431f8d12975f0d746258c5e890b34442428d12975b22441cc834297570f8c4294807816e08e2364caf51b9517ee03e823888ff201c4e3426f8292112a0e6cb7504de1b2423f81cd0bf635fa1aecb7506b919c65ba867086bf2dd41af481d96ea2072162cb7505890d6e5ba835a858f2dd4163438b96ea0e2a3eec7dd04712ea64528ba79252243a5d2c405098a12fa5d1c0d300aa1cf25d0c9c905521a54057846e92971ff44e3408387c628745cf894a80d72014041406980d201ac1b54b9f86ea01cc1b54b9d8ada15e4396445d93961fe422e4b9b939620143944b998e9a1d0a5cbc1ef06a2029c0444b9582a2120c22849bf8d6e352a34ecc4f0d3a1ae44df41339376016c081412d826604b42284b9391220efc42a87f9138d1fa668887e91a2515462a885a497231d1c3aa89d6971f22444b94b8d812203ca5c5c0af08f12e1e1b384c5170d2e2610f821b04be024c31d4b87816a114a251c4fb1252128a4f9c9c5065627cc1934b85938a13d402d8320970726e40838afc97032504361823896ff1ab434b4b7d88e627025bdc6e3143d2de627d849d12190c663d983189693272c5a4872896ef02ac1eb836a967f272c44d8b3e96eb31b412f8c6a855b0ab45ee8be496e734a469387fd138d13ee27d84f7138a24a44e44aa382a62a8a5b8c9c5053a0dd4071832896df0edc1e183bb13a92da614d8766894727242b784a2912f063444b4b6783ba07644ea4b65913614344ac4b638c1a19aa5b0c07515da2bfc0624a61921e298448342c193760f5c1604b5f93920a2427a82a9147e11c25aecd571bc235b458c858896b72f2433c8bf917f6077c5ed864e8bbb09fc2ee498b8cae17744e3472b93161caa5aac98f0ada1dd25a9c7630ccd2d4623987630e852d3e6b48d6b0d6e352c3e64b4d843e250405b841e96732ce41434b4b857e0b0a5a4c7f9138d2d1e1de89d4968b2a4438b4b3f8ff22a6259ec80510fa214a59dcc41049e310a59cc04913852cde3dd87bd0a112a664b0871e944b1d8c243481b9396154c3b94417939215b420b82889033206c40c8c41188630e45128c2a90db1ef448448438022005c18882a307a60daa38fc9cb0e3229a438f46af93760c441eb86010d5d0f9e1f3886c87ef0fdc43643cb87ee210a1aec35d07950ade15b8bfc855b0ab45ff486d953221b259aca991ba10fa61378d651afd0f461e8847f07d233e254dc3d119e91da61e88cf284df09bc54d43f59b060fd227dc4fb137916f63b485bc93db00544f647818f121e0238bc16f0e2d24d60b888b30bde0a543ce458b915624d2103c2070f26162c52e878a96670f4c1f18b3096231fe44504a6b82de2c424dbc349136d13f627e89c0949b29ac4e54a0784b6293244bc0c9140d1e1644b878494031b9c307866a9267060c49948b985ba22e2349c9c90ade1a4a324c055140117b62f689c2890b1f8c31f87e90fb9104624c8484827f104409f434787fa0d1c153864892a325444e0492b9256270a203c7f7080d19e63f6867889d7183431284ea9663219c42c40ff9376027c07f46898dc21a22596c7bd0f7608d2595c9810e3d2ca626884cd13a92c9e4b2871c964b261438e4b23824e2752590c6e90e312c7e3b38232963b06ec11f4b1b82a6085a58ccd8107e92c5e2f789c4962b22ac452853e93db104c4f646a18d421a5a589c8a513952c460b487f10f2e1c5a587ca57060d2c36204840b04651a26307868896170f6c1db442190ce1082584c9bb01fe27c40804b0787ce210a582c2a9139101de0a98076940303240c28a009607174c4e4405d80ba26f2580c86710b116764dd80ff13e6167257fc06d00e2087257ec9b901221a0257dc7bd0f762b9a57cc893125223ca57bcd6915eb2a6c6be826e95e71d4c4924af1859e270a577c1150cee26ea576c07b0102087203ac07500fa0872529c9b9086a294c2fb4aeb8d821d4c573874295d31d8c3a14ae78de61bc411a49a78042007c5b68b6b134e04544dc8a7113752b7e32b885510ce271a564c07515912b4e3b189ba946f270412f89258916299c39d47d599fa1f4467d4781924a1e043ce47178bfa1e0c3ce465d9a2228dc68943ef8faa0fba28ac9bb07c2016c08040778a62145451d80770cae270c42c8ad3138d195e3fe89c6836327043dd87bd15c608d4378873a80ef14c428a862914760f8c03b87fd138d01de0d8865d00ea01dc1a1821f138a097c572865d10aa01dc10f825f15be2b8c4e041b18a62145451d821904b6086c03e825f137227041f18629138e219c3888855138a06c410c825b13722704314860d0de619ac513871707c6086410d894900fa09cc32b80fa83632b6c53386f1091606c43dd823495cb27043798ada95c71eec2394adf9382122c39d8a6695b7270439f82730ec626f44dd805b01f52b4e44888670cba1ccc564c07d04351dce4e5853f14721dca560c9c10ebe1d2439f4abf9376220433148a98d8a22a44834aa191022a36433885e94fb27143cd843a945f06944f781a2821f043c34289b894571b84312899493fb182c370868881df03bc4dc49b7938e1ff438842db85b6270a4a5c0e30471250610c8077043d24c661586b9186a312a48ec9c909ce11d451782aa91e326e45a18aa091d701fc3d248e9807e076c0d3480792ca)))) (q (q (ReplayFast.packedGroup 6 0x12ac256858b137232244e18ca11376314445c849d0d22129464a8a11158e154c0728427170e10ac654869101ca26ec21589c510fe0f8c4e487b30c3a1b044e18bad0aae21544c5848705761d9c432874704e6028415780fb00ba109419f87e512f23262654cb0901420aec4488854994b25cc02283c5078e3292653cb6704b309640cf46a18d5a1a82652cc190a8a233c64b8b67084e157c2c04ca381422c22650c9bd09de27142c589b9095a0e2c02f48b980aa032445c4c9f846a17ac1434c979126325a64ec26b05ed07c60f88160993707b44974c9993921aac477879896eb2dd41194b7b92ca2dea01ac03b0069325e4b08440992b1bd45dc4c9390f21ecc42d4c9184c20f1c2a84ac78aa62b1a311c2350c462802163c2c706b61f2c647c6bd19c916961e185a4914322944c088a0991b1ee43e54c8b93860efc17f4c899392129424e89cb114a32242c589b91396270425686ff0dfa322c2c589b9095a0e2a645cb8f165a2152644c9cb15461c62643c14113752c864e589651641321624a878a986317bc6184c83857a18aa640c9c10d821ba439d4c7f93762214313866698fb052c3a24c7b965a1b5a63cc0a102260dec0624c7792b61c7263acd110fca344a4f0c78913c131ce106823e98a30d241df8938838f31440e34c718de631aa4c5c9c10d821cea479c3491315187644988f281ef270c02480f6838f18740e34c6f837610d24efccfd138a270c67386bd13bd31b6433863a916317bc4584c6b8c4a2d8a634c3b70f660f8c433885e8c2710c430985de98cf1bc437985ef15ce17f462e4c618126185c10d48b18f0622744584c5d8f0622c262dc67d145931664ed823918ab357c1c08d60985307b46144a3d99fa27146788d05147929263f78a488c3b05dc0bd878c838f18740e34c538b86217a147cd5f1ac2276c14785ce98a305d40bc878c8f4f18343d34c4984be1d4c60542539882094c6214c47965a311643e885e984f309c573478d9392247c3c585a30f1a30ce355823e9853051c3a24c1386921602551c15315452f5e3d98aa097a70b1c3e54a55939230cc11a474f938a109452a874e8b17162c4e047e38fc608fa39ec9c3007a1cf418b830296eb109c3254b238fbe161207bc2ff060603dc5914b738fde21f45984aa38ab62584225458b8b161fe45514b2f84be1cea0e6cb7317a62cbc0e6441d97a62cbc20e47cb96e61f2a2dccb2f17a616e2416cb73105916365b9858c86d32cbc1b442c7965e2f4c1634555965e2f4c2aa457d965e2f4c2be43f396e62f4c5978b7507e5197e597865e953b2cbc5e98a9c84f72cbc13d45b197a616c240bcbd3102d002e5e9800b182630a2290cbd70a4116165eb8584987f2dcc6984c1197a63042607cbd3181d30f65b98d32984f1e4c38b4aa38b16054c55184a5093a12b425784ab137a30544fd89c9184e30de2ad85530e31309e225896108812a8e2c586f494a309540ec81a290df270c437830694931ecc528445582a6154c22a49a98c2e1d344d481bb0c7526a64e1874d0dda309c217458b93962a8c3fe84a5093a12b425584fb1036054c2a98c190b02236c0f784550b1615b44d48a4913921dc43c586ad055e1d9c119824304fd16b62d68666986716cc35687749863271444285eb0edd2a8e252849d095a12bc25584fb154630c461989c48a97272c2a5855f0a8d30ce4e587110692206c0a98bb90aa630642c088db03de11542c5856d135229244e485a30f161ab415789bd0ece08cc12182350c1a1e9c4dd8c1b138530c6252849d095a12ac2ff89bc97971e6c3c5486f90de2f2a617c3b9161d2a8e252849d095a12ac55189c50bfe26f2393c7250e4d30b64338854813f027c07d4c27809221bc17f4c1d82921d12551caa30e22272c1a484a5095615b42c04c1b807a2e8a60cc1530aa6112a551c9c91386272c3d881690f261c5c5514a5190ce29421c5c9c3077e25ca1adcbd316e62cbc1ad87cb17b20e2a516cbd70fd628b260ac8ab114a27ec4e44c0d848230aa605c14d145e302605b821e980f272c2c081ed084d30166268c170f41300e48c86c1121130064e587f9119513de27b84e7120d2ffe4408bfd8f66215a3d7c7af06b92fa60228be897ef22943864bf589ae24225f9c15d08f52fb61f1887d06d92fae4e18239083e0a341824be982922f9e26a819c97c703d405d8238809700b402585a687bf0f7c1c84be1817202d40d24bdf9386135417e4bdb93961fe45934bd999f6197467e4bd797ae272471b898f1c712f5e71b85791c7120565e98c11102915962b289c48e5b272c452872c84a7094c127823897ab06244de4161829205825e9cc05180e1bde4e086f697a3272c1a48571177d2ee65dc881a977f272c5df853c9423114c508844e979f012c11c46c99ad21b2249dc5891bc106360c6893a979b1edc3384061938608e402080609797012431d4bc78aa6087a5e2c4030aa626ba5e1c5f1029e06823cec2350d6a1e72478ca91138d0f6659789bb16ae29c41ec43c1965e0f044784bc18ed234224d7c4c7135d2efe5218542977b1b9437382349777100c40d4bb98dee27025dbc41f0496295a1e0c3c104f629c45ac4ad99392104c1548ad88d2f1b1434b4a6f8afe29bc3b84bb5852a11fa5d9c2930d0628442294b478bee10d4529804904be06721dcc3b9168d) (q (ReplayFast.packedGroup 6 0x30b442c89c50f7e0f8c4e180a302a613543dd87bd15ce097446b812715a509764e189b910ce28bc2a2825f009216fc0d840a38366028a093c57111ae060c0c28713084e267c557411f938a0a741978328814727144fa81db035e075c09382370146047a07bc9bd032e02744dc8867139213ec4e08711185a21644e287bf0f7a1eec1f184f913862b9c30e80f71392065c4dc809d138230b44e1861d10ce216438889bd1aea13ec67e89c51856077c5a083c116b6303c5e48c5709fe2f7461f864f0a26277a07bc1530aa61354224852704be095451b825d12922b8c5b185bf0e1e1c2c07b84950ee1149e4e287bf13861354158855302a611244fa88d5007a273c12281ef03621d344a086c3023f107c08f82388a2716c41dc44ff97922a7c156881518222d041e08b5b181e309440c8c390d3a2074673881f13861af44158c5718c60d7c3b48d091a3e30f44168d451a96355c41e880916320fdc4dc8bdd0f7e077c4338dd7139237e42e98c9709fe221c7128b59111a14841ea84d505720ac42c287df0cda37c46f08b3515ea10943e587b90ce2149c289804911aa28dc5ea89b9146e1b1c505825f1392224c43387bb03622b9c3068b630b7e25245a3861b03761c2c38788288a4f1ef43dd8ae708e62cb448686ad11921a5a289c9b90c1a2d041e0864f0b6216fc2fb874d182e2a743d08b6b0f6e1a2c281c253000a1e5227fc7bd0f762b9c4e48763110621d43d38473165a24343a186ad0e92141218bcc21062d104600281c8832b1624712819487730d746108c5f062f30ac4988c3518090c361ba8371053a18ba182cc5f06b90236046874085670dd45cf8aaa85470a8c1b542b19386010c19a8302847b2d044dc89bb16ae29c42aa41979392272c45289c10e1906566f08df10cda28b209dc9cb114a260c59b862a824f271411e85d7083e047e14e83288223047c4ea409d938204441d5839707420ec41da89b91392270c1dc8591013a270c4dc84fb17aa10443de89bd030a049c44985b3048a273a093c3b1075613ec5ea84110f6627140c18185027a06fc0de87bb0f7a270c1cb83a1076a219c48684d705fe06540cb818503062b9c46b873b0ec61d344dd80f909b602b44e7823316c604d411a851316fe086446088c50126176204ec2db137a0ac418b809d13d60c1204ec2db024e270c4dc813b10ce0c3418b89eb09aa0b6c4e1833113720bfc024809d083e05342f98a5104be275431d854d049a3182158c12702760eac1d083b1139213ec4e284ff0f662f5c28188a9082226ec15986c718361c1c4e7855302a6135400a8245014e112c22482350a3e03943c982b106d50ee64e588a50e190c160f6813c813b2e7c28f855f026a295c52881470466023404e874085b72d3c4e1413d83de14b409a82328223272408889c113962294386413585461d9a088c9bd138226e416d813d1392270c08884d503de07b437b89c3059a27d41a483d309f623d439e823300020a8c3b3852710862e7c0568b6308e6104451b87b30be60ee2088c9c9027a0b6c4e089bd026a224c4e189f509f2138c4dc834907a613ec64b8543161e135c26c89ef121e24343de87bb15c62b9c3d38b63015a0c1412a89bb13860b340ec826b145e03e407d814d028e0e64377811702222faa587c13d05b626f427184f91392270409a8c97161d0ee65b88238860b270c16683b914ae0c122a1c55f0a9a150a617c9c3059a30ba613cb9f083d267e15782a3133e2952587c9c3059a0d240a98bbf14a2157c1dc830714ae154612e8550826b270c27c84e30aa6054c26a844914a223444e184d502a6154c166834907a62c3c12e8135185d2c3e2a989c3059a0d24587855f026e2efc5bd821e826b157c2498491026a2efc11c837116f618a2587c3b90aa22c3a39ec9c3059a1cf401e839905fd2eb64ef8c3e969f0c1c4f783048a0b245c4e485050b0625e43b849cf8aa6054c26a8b0d089521962a68a5685b713ec4e48bd5138210443dd87bd05b626ec3b18ae711ae26f216dc4fb13922f544e084110f761ef416d813d137a016c0c281bd03060d241e98ae7090e1d8c26d823305462c343b3461d9156224c2bac4d51831136e06880a701f11046483890b0802224c103c4d7183104f64e48865138618741eb89c50f6626e443384fb069204f44e189c50f6613ec5ea890b120e100426d8a7f183104f64e08bd70e0e154c0a984d50892112c45584010816102437789bd14a21de412281ef0b0e029c046847301262c245a3868513921e4c3be84fb027a15d42088206827b048c26a8153137227045eb834907ae219c4e484fb177e04f42af898f077231a453d82450b0e029c046847301262c243be8793168e081c64c8685082121964e588a513821c323bcc40b161a29ec60d470793820d241eb87b31392101c4498907121e25ec3638473122e272444987b310ce217c6138ac116c602b443f88731392160c2e1896912f21dc43c58707055e1de442383728fcb125c24c82388c3b27144dc8bd7137512be4e58b0d103503be4fb89b9007e273c07744a58576139c4de44259a82354c69b8b4e857726f44e084ed191227242c589b9094a127425684af0956270c65089bb1172329425584ad0b1626e464489c3194226ec62889bd09de27143d9817f07c613ec4e089c9137a13bc4e287b30c3a) (ReplayFast.packedGroup 6 0x60c1194313953a19c205ec0bd13862a2c4de40bf94d611ca05ec4e9062626f44e284e309f2270404e84fb017a270427d80bf120e2714189890f09ae26f404e89c3059a26e45ea89c909f6263451584730f2e27843ba86ab10ce270c4dc874d0c2e04dc197863b1352012411f82571786107a274c4fb138202fc4e4809d14d6241c23989b918e1125e0c28c1a826f1dfc4dc40bf938a13a418989bd09c613e44e0809d09f622ec05ec9c309aa154c0a98449077a0b3415889b9139226346388a55146e2354024803d139e07bc36188c51282086409b8239083e024c0328067185e001424b82db017e02f453788690b3a1aac5554a5582a6270c26a89c917aa11cc5288797190a30ba45dc9b91382027427d8a551176243252ac9b918e22b8a344c7570e92160a334c6691bd1027e4dd8aef013d13a64dc89c10e9a02743dd87bd177a1cec2398688862726e44de89c51386270404e84fb185a1efc3dd87bd0626301460984d5056213a44e0809d137230b43dd8c1309f6243445d44e982a6154c2248a55030a273c12281ef165a13a252ac9c309aa27144fa84fb0aa6054c4e289c9131a31c451b8a55033a17cc157803d0652273c20f81ef128113a60a989c9146e1ab4361894109d229ba45dc7bd0f7627246388ae7165a2dfc35688bb14dd304e4dc89c1013a11cc6384c058f7a1eec4dc8867138610f45de8049180a11cc3444c05965e23525fcc7b3120d21be1aa8353161a07c23bfc86f060516e63bf876c86bb16e41ae443d887a26e25fbc553161a14fa5f5c9c50f3630c24dac55313692f9e5868c1897bf16c434f478790ce311a3bbc7870eed27a60d189e903410ad615a8c0e96b72d6c6074bc79a3a30fa5dfc76315292d3e2158b08963b22ac1fd8b20962f33bc2844309877e0c22587c3870bcd2ade4e584570e3d2abe53d89ea955717e42fb4aa18552309a54cc08106d92a1e5b6811b16d50d461f08350941b05b42ee445388a62834226485d90c221cc42e47618ec21cfa500c4730dba28920b0c18302c104763108a00822304740884a43931e260c326c9cb06922efa1a0c3411375167e6f48deb0b3e126424b864c858f07241634141828226ea51ec04317bd07c60c181f0945b09b407c4141815609b40a04a11807a0c0a4efc7b31051267e3d988288e731d8c39c425983b2096236fcb351bc11a8636f86a0916b113c52184488fd3339c4e189c519fa1af464647e39a22344c3f487e290eb37841fa85888327064c31d481598de18ea3dbc55f09691c1e31d8b1d086919764de8bdd03be15f22a8cbc9137a2f740ef87b68a8730fc32e8ab68a13341430d44e1890e032c5694317862e090462540ef890210ac077438587ae1c1a1becd5f1ac20df41c289d488c301145f3445b939615b4609424f849e1cda22cc03f0349115e45985090f4e0af2103c829040d048e631835e813b270c04e84fb138221d42a889df08ae2054091809d1386115c4de84f51516271455089b8824726ec1eb845b120e272c4dd834707ae116c37a8123090e26f413981830a85048e1eb845b115628dc508812302a600dc4de84f314a2116222dc15317aa26f427084f311ea294422cc15308b2272c37a8461133e172c508844b0472116c2ac80a1150e0db240ac5511029115e4ef855110ea270404e84570aa2272c4e088cb0dfe1bf4596445782a628b43df88c11372272c37a846108ae2a8c45a871d147a13d44de4a3d938a17bc321870f090d28b64e586c511fe26f422b84f50dfe2c5a4efc9c3013a277c38889c509ea26f24efc9b9151626f222bc15313961c6461b8aa308ae11224cfc683090222ac61b84488aa321d44e1809d09f61f7c2a8882917aa28b454c8a2d013a26f427a89c5133e0f5c5eb89ba933f28b44e084fb013a21d43ef855110521b1c5ea89bd142a13d42b689c3133e2f5c4e2499f9376267c0008717055e0d4451e8c1b13be326c119499f97aa28542398245147a267a54cc9b9008a0efc46088cf11b229ea54ac6dd0e9a1cfa0cbc387032d28f650a82d914f6277c64d4a2d8aa226f44e18c2d151626e22a8c09d137a13d43d989c4877b16441de855094171b6c4f7c47313cf2b9c3b1848693bf15b423183510825267e122856d0db61bcc4dd8b63183602b42098c9b152d24c61fd85e708a923160a98bc69183270c0228c8a90eb13544e1485b8ada08cc2138a9490872fe46074829921629fc48344619156115c38f855b089111662308459142120564e5889b15311f7e1fd8c1886a30d4438347dd81420e1c1b64165828e0592370c4d508a9183e30786e08f97109c4f682328c37346c61f434184da0d02303c091083d0bfe30d8606828b322c0a282fe8f6f193c2d8479583da07bc119473d80e202041b743a187c60e8442d409d9386027454589bc827b07b4298813c819b03344f3431387c60c4c42c889105b51b863708a2685930cbc1644707814e0daa36dc6f30f4d19a63f28dea8c5f1bd4243421d8dde161a10dc21b141608722d1cae7015a2d8a2c2c5b11841150e0df818509b608ca296c5b10f41149e6af8d6113b6065a289cbf7139513fe35588ef0b45103e20786db0b0912563dc84850f9509766788d04832f21243ee4127815a19a207bcd1b187e34fa051ca3d187d02764dc84fb10ce02740cb89bd01ee07a42b889c10e22))) (q (q (ReplayFast.packedGroup 6 0xa4445c82329433014c19a8812921b24344dc86c10ea61bd439d49ff85222e944b9c18f046524361a489c3077e0b942cd8b0b1376297a24ec1510b990ede1e983b689371c745428718875f26ec06589bb04da02ac1eb8ab885771d3439d420789f626f44e082bb075e126c3df849d0ff21fbc3fe87fb139625cc27784f5040e27243de8ae30de216cc4e18a3716fe243453782b102aa154c46a88c9089200f42ba813d139e147c4628c69043125ce24d87b313891ede625835e893b270424d83af0ff612744dc874d03611c0e0c0823889370ebc27d89c1137a126c38184ef09ea272445482078fee1fec23982068e070ebc15d84fb1382271425587df1386135427d89c109360ebc15d84ab078e30622bfc8ab120d15362a687b68ab31e2c52e857e89370ebc3fc89ca875f0aec4e089bd075e27fc273849b0ab2272215dc2bb09aa270a351c47309b208d2200c1750d461c0a1e3c7f70ff611cc20042bb937a0aec1e384fb13821fdc3fd847312e613d44e48a191052224c3de8b2d121a2b9c4648b7e943326f44b984f5139227d44e082bb0fee1fec2398a1f14321efc3d987bd165a0ac44e185b315ce2dfc0aa88b513ce26ec1f0811f14ee286415d89c1093a26e43fd874d036129de51b855311aa00f44e781ef1701286627d89c105761fdc1e387fb08e6287c2008c1892e713ec4e082bb0fee0f1c3fd8473143e27143ef87b30802306244cc11b04711f7e3fb87fb0ee311cc4cf449d937a2a2c4e142bb943e0aec23487de878f127450f84030aa631743fe89bd0ff2151c2af83c6895b272444c86ad0ee10f1e4e184ed09be28642c584ad137225cc02283c5078e329c4ea4a1f943e272c3fc89ff9382272c37a809d13fe29cc4558aa309aa270a50fc9c1139626f427389c9143e29dc3964c9583660bda50fc9bd09ce0aea396c9cb0dea260c39646e38dc6287a644c01b19110f9e58c83e69913006400e89d8990b347c4164c6f9a6e1f3211ecb41137226ec5ab823d14e21ae65e686b9062531ae13d855085770aec05e4a7593960fec2b684b48aab0c4c2aa86b91799064e53a819304fd31a60328a6b06dd081e596890b0802081a170c2e10269319e16b8c5087770eec23e4c6582e6173a508c9c305a22842284c9c519fa1af428445a5811a08ca2acc9cb0dea260c386871d11562a8a1eac5590b490ae61ea82b898c702840804c618ae2109c2a44c5f887e11023f3c2af0fcd31762348403098e30621e4c3bb079130fe1a48c3e988f18843314309808a0c225bbc2af0f362dda61fc3d701b10fd66b483f4987b10941fa428185020722585c0cb1615306e54d8d08982335ac1fa4bfb92c2309a252cb2f043103662b880d888d3129423447279376031c60d438b93860b5c1c547038dba1c9c3814bcb92c211021f8c9c913022f2a1cdc39b07e12c7e30685d8962f25840354a15859a2c2a3f8c89d0fe1277e13d864e9163347c5df487586a62c7a29ec3490a791a9e58b8d3e8c4b01141df80e888d302744e0846912c2226c0424469813a13ec5fd89c113be27143538159116221d405e83af18ce189412289c3187a2f544de8a151822033c4b78c29130e0d4c53d8468987b13ec4cf44698ece11a42c049df817a13d44de48b1813a0c644e280bd09ea26f243ac09d10ea02f427a89bc90eb29244e246a79162277a34dcd6910ea37c234bc89f0de21a6c353869697331b745cc453d8ada14f25fdc0bd13722fec04e43af89560eba618ca9d16e930be07a829d06d9309e44a84409837029c080405180a201e218bcc17183e1a7c18b4c139ab235b2607c04f0bcd30163248b1e968b02ac58446eb8dde1baa189cc170afa2f346068312918321f442c43af980a26e44e1809d1382303c05e89bd09ea27145a288b106321b1c633862518220ebc26a88c0982326e41df825b008a03a4049866a981f270c27d80bd168a267c4e284f5137915762ae854d0a812ede5db824914ad22c636288b108e5301604e8a49017a271427a89bc97f729244e284f513792d161fd8574966f2cdc0354ad98026003c56c4a0d82d205c45a2481d82b228323c0c16902de1e021e8c81d07a10b1616283d0903f207440f4521858a207a1eac52107a90e6e290839a905b30f44164be3987a35125dfcc3d1a850ade15b8c10855b0ab4608435f98ca0d7a4c7cbfb181d15e62bc89c9131d020e43e8082944b28944e049e793ce270254aca951381079654a89c082cb07940b244db89b626ea39cc73913812e5e54a89c096f31fd46354b538ff22f5a3f8c7f118b92b4643c89c507c621f4568832495a72d4c4dd471782d21c5a4f6c01113d924d60b7893495570fe40c384c713f51a865df89c08c1f1fec30741f1881607c226cc8990d410ef626c83bc806b032401a4a9d818e2e5a537c4d716f1168637888990d5a16821acc2af06b1109621289c694d702045f144938212076c027807889231244249842a94ab26ec5568c9d13a918564dd81090c2928ae0f7808f043126a612d89b4919f032c569873e9177014408d82f68c13189c304486f939607a44378bf68eff154c29f467188560bda2cec25f0e7502f605e89c31392229430e89ca817b270404e80bd14e5125e16c8496817b02f44de8a8b138506e63b181b889f3060c46740bd813a02f452489b8811b026404644e9830a) (ReplayFast.packedGroup 6 0x54c0ce45b18dea1ca22bdc95514b22f3a264c9cb100a1812261c9cb13022e6a1aec25b14450c5e26a89c2862b272445b85c4822f26ec2f3847d009e09ac08b82f6861f053460481a683ab0f043f68be51086193c2d88317182e15f41ae8c0d0f5d03f637b895080c3018416789c2815f27244dd805b09de059c07e861504da1a4c2b78477020e321c0578238827b26ec4e48abb05ee042421581338bce0a7c23c40d787a6014c02c83110565018609e806111560fe44e4870c815f02944b980ae80c304f44e58061114a1c32030c9c3098a04f44e581d513762b1402d81330ff2035c277830f06861c4444889b9060e0cbc18a8c87050a0284030430f939207544dd805b061d111e0a8848308990c3e1f0830e867314342bd41d5827a272c52f41338d82111c09e89cb03aa26ec56283db04c2032c559813306722294386444793721d4c49243398212016c27789c907f20aa42f382850fb611e4196842b0ae60ce455643d5893a111a130c4c30b2609841ea41d5827a272c52f419182a62b2a09ec13d13721d4c3608924827b04f436e855309de064409e86f70806035c4e184c509921b0425f8595146e181a0c8c18f0322109c0ea45498fde31120eac18f0322100c06b81d50976154c09e86f70806297c29f41d5986226ea09ec13d13721d4c360873a827b15244dd813d0806035c4e184c511722b1c61840b981c60cb2057c0b9015e07522a4c9510ec504f6360813d0e961cea09ec40301ae04f42a485950b1e2dd44dc87391376270c45c88931939152620184ef170215244dd840301ae06440c78b75186226e25c0c4bf098a270a2a4c13d1136312a09ec73b0a92163c2ca87391376154c06b825f0ea626e44e184c5117204f43034b758ea61cea365c2731701181e4e186911456173436581510c0d15262a9840301ae13bc65087f90a9212fc26289c28a9325844ac85790322063c5ba84270a912dd60f78b749943100c2778ca1080606440c7881b01ae100c0f78b74994312fc26289c29897100c6254c9d939226ec02d84ef07c21a5439189ff16ea042c3934c9b80b208ca312c9b904b61892486c32f12192fee3fc8bfa992f16344184a538c1a294a648c6f70e7531a62eb8ade976f0abc3bd44c98b1e1322593c3e307b605fa515c32f066a28aa592c2710721299e3b18a6695f30a7c197832c95b3225c1194a678de62542515c251176d243614e832a86c71e543bf40d781ae0b3c4e140d781ae0d8c45583f913921c3244cc9cb0dd21172223c5d715b208e204fc9bb013e22621b1c6c101ae272c5158a6706c62294386436389de26ec1f0805b121a035c4e586f513920c3c1b189bb00b613bc1f0890d01ae272c37a8285088e26ec37a842b09c22b14099444793721d4c39d43638e2226e4142844708561c9c4b989c3117208cc1b1848694cf035c4e586f50e7128ae06b87f913951c563a987428ce3272c37a8b2483c3078411c462380a60c9228ac9cb0dd22c9a223c291138510a648a891085f708e420f80530659098e214862281af035c3a986c10e76122c53340d788061c5406b8a2b0972206a06bc447137626e417d80c9153a0f842a9840300b613bc48689c305221b044b985570f2a28dc63e814b02ae14541398a67190e1cec050874b01ae098a28ac48709161b74131894101af035c03042fb88061c5417d8a2b0972206a17dc447137626e454e83e10806016c277890d13860a4445c89730f2a08cc63e81570ce210ac0d5851515f20284030823905f601e24b9c19112e52e8605780b9159d2e060b582c295f30bcc17a89f684a30944126823895bf056c11b483783da24ca3fec1df10851c8e4e4856d17411aee5c8875f0e450aae0ae82aa81e3024407844478e2a111c4dc86bb0ffa20dc2cd8adf0f761ef450548378e2a100c62546bb8aa6100c3a988370b361d8c24589510d7e1aec57387bb0bb920de29f876315f11e3e31384310f1e263441b4b61965a217a57cc6f70e7d037606180dd064d2b660488b60888f100c22349378f662be2223c4470b361c5462547178ad22752223c4030e2a111c51584b91035020e44083e309de2724041830e888f1c5c3fb87fb126e111c0bf87390de22cb2223c4ef11022b6439c8a370dba2b9c12189c31432111c5c04c4b95b2206a25ac1e90ae212d238bc4030e2d0f7e2b483de974b017402d86628e2f2bc43608716945707b40f782e88e2f1c5c0bf87390de21bcc59647178ec628ac44083e309de28cc157832509161ce451b8ad90e961bc437989c3066a2cb45d284470e2e090c5734ba593860cd45c04a2b8d8228aa56cc6f70ec62542515ca2b0dee1ce2041c9c900b2014c440856d05522b645d085e1084e020a515c76300b2014c2458a370e96270c5c084478aa6111c14882930b9a250451582390466026c0c787449703270c2a98a29052629dc11c815312812ae626585fe8993132464845d18ec6174238ac6c10e2919c64dd890d0ce129de0a885cd0176114250fc18f03da058c63e49ff939215b456c490d818603741964715921a1c5452f8a1f13862bc44ff471593721d4c38a873b0dfe31ea4ffc9bb117213bc54e89fe93a7274c4e44a5d8186037419149d382ba120c4e9449d847612724f9c0c301ba27ca50fca5f158a1bd439d8753137226ec02d83e1153a321c05080311386)) (q (ReplayFast.packedGroup 6 0x165404989c70ff2258436b808310ce1d7442c820d138a08141f182b1061e166c09489c710ce1fe442c83e30106271402389c3065e15944de430f861e270c134814d189204dc51585cd05e62d1a187c23900f6208c3de8b6485e7205428041378d2204da0aac12902aa0bcc4e341558b3604a44e180270a2e14d42c785950436055451589c50106271a0aac9c302aa010c29a8517004e086c25d8129008e14cc292859b061e166c0948083138d0c3e4e2830f09de26f2187c9bd061e1cf44e38ad108410c3e0f989f30106271a179c7f912c2219c14c41f3937a08e42f8809b159d055609480471386132c2cd83011122271c3fc808310b20f8c2b289bc825326e409480270a2e14d40188091159904a64dc80470bf604a44e189b9008e22e44de4129953a08ca023c9c10b3626ec0aa84a9094e011c09489bb02aa166c4e38083138a13bc4de4129825226e44e180430036006426588910baa281a094c9c70ff20d0c4e284e513922fea023c9bb02aa129c254859b1386132c01385330a2e149429a858f0b2a011c09481f30b36020c4e341f3938a055427789bc8253270c4dc81290bda271c3fc834310b227141f1887d03e504a64dc804504b60c3c11c80750122086c3998a5f04a2092c1e28545025227520f9ca1d063e2dc2023c9bb02aa129c25489c30996009c28b853511220bcc3548301008e166c0f989c50106271a023c9b9008e096c048830f04710bce0f989c50b36270c02289b90106271a0f9c9bb02aa13bc4de41558b36009c29985170a4a14d40aa81f313821bfc37e8b2c83e7241439c415583e62cf44e184cb059e26f40c3815514be234c47a8c0b04722bfc576836e83e72714440817f138d05564e1832f053a055444085e082ab05fc4e3413f8e7e09cc2de408b82aa07cc252406b82ce09b411b402780d6009c14a808b137a0bcc29a89bb0bf614cc4e188b9087e26f40a3813e887f155c119808f0b0d022e04589b880d701ac4e2859b00be1fe44e342f39392271c4b286e285d3017c09ec6c50d8e133a05ac43f046a133c3be40af91ea08e2041c7f90e2101ae4de806b0ff2271a035c0af00d62704374859b010625944e340af80d6166c4a380af0f7e214a057c93d128a251c057806b016a17ec29985251382166c09e89bb112e0f84269844108a504f64e086e910a6241439c40af80d62704374859b100a271c4b2898501072564480885280d72704041806b1302229458889c681330ba456c406b804e020c43c84ef07c621f44dd805b14ba061c05a85fb0a4a14d452389c900d62724013808310f20f8c43e89bb00b602640c380b513821ba42fd89c309960b3c260890305e6097c3a5895317d2155a035c06b156a155a035c9bb00b613bc4e086e9015e01ac4c289d3027a10ac1398b09015a1c6c380873e8107270c1f18187016a17ec2998525148e11fc1678083138e1fe45bd447f937600d44e384d30ff22dec229cb0506d502d601389b901330a54045c9c70ff211fa013c027138a022c4e3886713722bc45c7408b81161fe44e3408b811626ec4e0876313821ba42cd8855120a1eaa045c59b10b221544e086e9013226e40458661120a1eaa045c027138a1a94045858f0b2a291c4e2889712c627044de8c27193902664e086e9120a0aea045c59b10aa27043748653148e166c01389c510aa1a9404c89b90a2e114c263844b016a09bc42c89c10dd217ec29985250a6a022c2fd8027138a225c269408b912e155c11982450e82022c4e380930cc2259410284730f55022e04583e313821ba43a089c7012625943ae890112b2208c30084a08ca726ec48287388133270437489050575022e04c808a89432b7425044d38142029c55e44a1936226ea222c9bb020e318a114c0a70e81009e2cd89c70ff21c444dc8027171e0d0a013c59b138e1fe43df899713761c444dc85fb0a66149411480270aae280c0bf831b0062270c1f1807b0e65009e2cd89c70ff227043df89971376128438889b90a66145c29a8a47004e2fec2258149138610b40478586804f166c4e387bf004e0f8c0bf40278b36271c3fc87bf132e26ec25384a10e2226e44de81870bf614cc2928a470f5e00c418d89c9137226f44e086e9088a2b3c0ae8027007e194c13987510e7d11164e481d703b625cc2f842298b36271c3fc88910685009e567816b137a08e430080ad014e08a41198027088a09cc26989c912e70a844b94abd806208ca325c9c10dd21d3455e44438eca110a2fdc9c70c960a444e140479372096c059821b0e66011c2fd464b8a66166c00b8015138610b43fc864b138a1c444dc8b8f068530264e284fb057e0c84518ca3106452f3e5418908973712cc09a464b8832192a371c7f90dc501ee03d806d06e12e0603f806f06e11ff63f689bd17ba2f943fe469d983e30ec34e4b1b9372185c43384349597271443c87b30f361dba563c25f0dee1cea55ac163183929662f78c9e945b0f4c511c2a9173d254e4dc89c3008a2ac44a94973856617124aac2a70cdd1f6e23989248e33272c3fc87188d930a3c36447af9376041c65146939376029451641b5836a325232cc08f0321078e4dd8b591426197a044c9c701121d044dc809310ce177a0f0cbef17e226f40f181e08c2b02b432c80f88c0f097c58d40b193961bd455a4095812a02c4567460584be) (ReplayFast.packedGroup 6 0x2dd44e04387896a272a1bbc54d13950d662e889ba85770aec4e04357882a287a19cc2cf15710c7650c89c485df14f44e542e78ec62e62170c55d13950b663f988a0850312a44e0423792ae272a104c7bf07890646406819083e709cc30a41d9924a27020d0c2e7133905863fa8c7081832cac4e540a98046007c0f0407d876201f41ab8bd080fb270c16689c500fa02a45a989c6815308244e182cd138a1efc4de80a909822ea426b82d305b20e4c4dc8045137213e446c8232815327244e182cd138a26f41ab807d01520b6453d88b702c102a605489c716a626e203ec9c107660e744de89bb04da07644e182cd138a0b4c16c835704120ec41d387bf05020ddc11b80c107660e744de8339074e0ec4104835713860b344e287bf050207644dd826d06ee08dc03e80ab01f2017418e8b77114a13045658907087613541b8860117aa213453582390be2053c0d080b105de22d2060c0c111560b842eb40c1937a26ec05589c9046e07640b384d506b226f44dd826d0156059c19c823700fa076436286c7099e2f543d68233048a11cc060893503e60214539855b07f631820f9c9bb06d6180435781f308c6172a1acc4f706b2175a1bbc5790ae215dc4e4831d114a22a448386c7099e16c2140c9bd137609b44e2889b06ee15e42b8857713920c745d488a917f21b1c2678281149a22fc3be4377913626f44dd826d015603e402e833903b20ddc4de89bb04da02ac27d831d1392059c03583590bad0dde1bb89bd137602ac0ec806b0dea175c3008b17138d0dde4e48acb17021804023823886b32724150847101ea0dda11bc9bb04da02ac11b806b02d6272418e8b77114a290c3ba435786ae0b644e1435783ce0b4c4e14339968a26ea0ecc9bb04da0762170c9c90aee171a140c4cf0671082616b89c281830abc3c987910cde2722043c4510b7a068a014c0c10052021a0ecc9bb01560b0208dc9c70236272c42887bd0f760764465850d138107663d989c513861eec3de89c713720eb4428828113861ecc4e289b9075a08243dd87bd0236272c4dc81d90a1a2702104c2e104110a063068235048e0b8437789c11376282a104c7bd0f7608d412389c710a21bbc4e089bb141507661cc87b3138a054c4e184d5138e272c1d6884b10a20e8c5b180ad0412156c5518451052a1db40ec8b78841302b44e184d5139617643ae849b0e3a0a544e488270502113c58787a483b3272c1d68851074607641c387a506e227242bc860283b31efc1cc87b3138a06ac2f389c9027506ae4e180430d95046e4e3811b1372270442883a30f661ef43dd8a0b138627144dd89bd01a611fc15286ef0f2a24ca08dc9c1137219844258851076a0e8c3df86e30f661ef43dd89c3138a26f45058ae71376034c377805b048e060c59686530cd62de4056811f02361eec3de89c115ce270c3d989b90e9a10f415d81e5102a01241ab88f911fe1c2c38785e30eea08241f6835882370ef43ca81471852055c08d825f145e06bc0ec85f103560c941ef88651281046e4dc843515ca046c57782388dc7270c3d983ad138a005c00a8291173516c62d889ca8cc31ef43dd89c10d821982170c29105c11b2e19a892a8d53271455082a906551a964b4896d13ad19c620f86308cc327044928ae70ea613844dc44bb83a212ec40346538c1a2cb2318c9c5065227d4195462f8c5e1efc55c89c28c5f1ecc4e245fb9bda388c62d45ed804e17862018990847708ec0eb87368bab08ec0c045ab8c6216aa057c753189202ba2dec03713c9161e02483008aab295c19245178c5e2702280c9bb07b6016c55d44e5938a24a45f54073810201cc11b44d39252224c53044c1914a0c3a25dc1d1005e0b0a258c88102fd12a62458a63090d129e5e7890a894b26f4139816b040e1b2c250ca17039510fe21f89ca854f01144e1428b854e0a2a23fc9c509ea016c5188b8488a7226c601443f8ce22a0453943c5855e1f0c190431f91562294155431d937602ac18e430f92521ecc53042dd87c60f5c42b42b184e6270437a848685572e2c237428193860cd451e421b8aaa0a045e641918df6289a099c9c9026608e20aac28d16d104fe11c8293096104a64dc8041021203aa031c9c90472179c155404d9ad62bd2023c23b15bd00c64488342804f271c0948027008e2f1452384c71832038428b85350b361fe40aa8129004e011c5e28a47098e306407082950bf6145c29a859b012600c43fc88670dae17644a189050e7500c64dc8a77012208e4047818d148e011c2638c190126166c3fc8129052a17ec00c803100c600645238047098e3064049859b0ff204a414a804d05ba270a026c04d02a6131c12d88e9137901364dc808310ce21644e285d907c601344a1813e80c708cc04789b910ce17644a1806282ab086c0c880bb1372020c4338859138a0f8c0aa82b1030e26f2158c9c113721b5c43387f900c61bfc4e080630dfa2cb20aac9c1047201f403886f515b5018e39f827300c504a60138047178a291c2638c1901c2054c28b85351382097c4a086c3047204a40c389bc825300dc3a989b911d226f2023c59b0252011c3df86d7138d011e2cd8129008e270c01385170a6a163c2ca81550436271c3fc808310ce21644e283e3145615944de415582aa12ec4e0859b0252270c26580270a66145c29285350b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b424b82a292872b8c56389f3131226ec24b83db0f2a0a944a189c68cc327044e187bb0f7a1bdc36085b50cc226e41df8a1513e626ea501c9cb0aa629d24ffc7bb0f7a270457189bd13e61f144dd4871802a21c24fac1ef0f2a21c614889ce8f4f270436089e88df71bec3d3485790e2215a4f9c9c115ce1ce210ec2d70b3612fa009c015002608724f4caf3138112164e58899150a2f6a087cb6d16d6269c087848493cb357c4208d6093af13ec273882893a7272c3f985148943125c11942c389420b0a4d8ccfd138a0ee44158c8f0ed126b61498238933b1ecc5d345d9938e176462e430b938a0f4c18545d9852a17624ccc187098e30524c9c9c70c821d7414a8aa292e725dc63b4969820e2e32486c69d024521ae43589c88feb05a40ac87f4906f26ec240848308560f5c0818ab3181d07f60fe8910904b1b1c2ee41d183a226f2410c7490eae275a3cec2b308f118e63cb879c8aa3105441b424f83ae053412743b9904220945ec8d08856b0ad45ab827b16b615441dc42b5856a2d6413d8b5b0aa20ee215ac2b516860f045ad855107710ad615a83b90aa20f045a089bd121a25cc4e282b5077215441e08b4112d21bdc0f7863914f6270a486c6490f2a270437b80010e7211cc362890d138d25ce15a83b90aa20f045a089c10dee1ce44b986c5132600043ca80351385264e239890d138d0a8e11984270545193e1e0864e92e71bdc5ea8739056a2d6463583b88c7324f431c8bfe88031d3430b8971080125b637b873e92d3003c00b879488d3016c1ed8c86821710ac08582a10b89080e13f8468833b07fc101819c92c70abc2ac495d8fde2a324abcbe51085254e4dd8c4704690ee60f48c570771252e4dc886714a5130e44a84c292872fec4e448f99212129c20b457b938a008401188f8878731b44dc43bb87860eea075c0eb156215ea3bdc9c90ef62a0c3cc493d93821d8c39f4933939213d44ff49259872313a281ca870a051cde04187370dad247e038808106e124360ac827f0f4d24060c889ba91f30f4c33848f182ae074a3e2c7bf0f660fc2305c05d0f7e0aa41e984f50f8a0c820c8c74d096a182c0c8471598062bec38a48bf938e22443fc885891431fec36d41d597ba26f45e481d4879f0f3c4ea4897883e0cb2447c7f9160122160bf88670f7a09fc42c48639296218a435c91f0ab1219649487b3121d218e59889c68a0f2464283485790c621622b0c4fb09de1582425c0f505f5209e0a38a2e83a3056c0eb81d0818303044e542a5938a0a945c247438ea61b043a1482390ce058459687f0825704ac07347218ec61c8224fc9c5110a2662193c8ab093e2fd216fc9c5083e13d431182de853f107c14f8326900f135c48c85f28feb11cc3d54735922e1d5c435895d0e691fc642b8a7910a9136636284d88fc3264c4dd47db89f62d2a0eac1df03a91ed63dd87bd15cd1eae4948bf88ce3271416686708e2b1b0438a479b8ab62ada230c15308c11e465db83b28f0f256c5c8477f898a27ea3bac4c509de12fa3b7c5b316fd162e262858b097d1db65a389c2813b027423c44b19282021a246c11b10bd12262a98ad4880b1ecc2584287867226f2128c7bd050d042e0858489091a2ab2125c2510496094412484048497101412582388eb313ec49488128b6b270436085b48ea309cc0e54741935a272239bc7bf07e11c6e26581d70a891c5e06588528e03052c00b87950aa6250237ec9bb110a0d62371cb0d0466109c09ac291026910de2b684368d971e5420c85808cff1d644e241d1937a07444fa81d28cdf270436e86148cb71b042534655914e1eec48746539376189c43e87630ccd18564e086c10e71181e04988f10cd5161e37a8ae88ab315644e4449189222ab2031c9c907f2139c14289bb0b8e018c21584dd809e040a202c4df09da27520d3c233080a30720a7c1d7029e069a233c3491691027e5b6809f16d50fc64e283e105522e12180c9c907f2137216fca4f0471066640288790f6a066442f4215819627da0ccc199042908b6452822b9252241a0ccc15f02b219544e1879b10f20664113819913861ed411588fd0ede1f8419b888f138d08ae44889c3175224a426b876f0fc20cdc18080450cb5089e1668a7c842b270c3da89c10c0e0b7c0af81590caa22443cd8879114a24a448884d70b0e01744de8929114a244411684d713860b7c43c8805030e085416f89c10bda29ca10ac999042a089c4e0880514e61bd422184410b36121c139875f08ce275c11583f08b0f270c3b787e1050e0cdc2c3460782d20564302c8a5125228d2233c9bd09ce27ec23382c2818326040608a650e510a0e0568282850309cc14046038f621fc22f1c9291389174606f80f50891116e4e5840d0b36116a2dec0491385157e2af8716861b15c4186456b829e075c4f4455d93962a44590454d830e27ea29ec9b90aae2e0a223cb951452111a282c77f139513de2a9867f139502565d0809508910ade15b8bef055a2a7c5e48a1b17e102be3a680ae89cb282c4e041fd94fe1412045c1fd0115027e33b809e89831fbc3c344b58dea2d42254c47314b1126e3a68c4888c71f6c4e0436386c6272a227cbf7139510060be840088771fe45e5443582b213921f6c56b13910f7e3a68606878b1d4c30243b3925230221d8c90d13890e8e53389c08733) (q (ReplayFast.packedGroup 6 0xb6e07a80e101ca1ecc011801d073a0acc41f82da873b0dd431e839d0f63017c4dd477f8f7e0f8c1ce88528eeb13d44de43938f7e22441c988548e9f33bc3bf453584b6054c2638437830e23a21f6c4030ee90db61b68a3906e50cfe11a847316fd042e08589c8816b154c05a416993760f5c5a740b5816a27240138437129e27244de80271555043e327852d179a33ec4e28c8d021e0d6a05ac9c50f2626f405a816910221ec4494874f0f26270c20182d7098a271c3fc8935115a24a401381870b1627ec4dc83ed0d220cfc5c38535138120464e189bb016a009c16b8811016a26f420189c50f26009c405893505ae061c2c589c6902331444dc416f99e219ea0b4c9c5080e271a05ac9c502d205bc0b880b5099e270462f83431022271a371c42d0dc511d62638c1888e327242388a4508e91cae493872a94a713d402d83db15f100de263803691eb061c26588f4948716f42a2421d89960872212cd4b0849288e2b68a228fc71f8c4e186bd138925ae5d889c290a3321431d882c8ec31d243b047c1877e290a3b7c8b1141618ee5ec8d048bbf344c35e87c11389158e3de8b3889bb270c197885088af271c4008b1e8607270c197829306050eee1d88238874b1ef43b78b2c86c326ec08484dc84e3271c13f85de839f097c12d863a81df27041a480ef1392271c28940ef938203bc529805b09ea0b0a077ca530692272c27a82a9138e0d3402d83e104e609ac13886f501622d7c2bc856306c225ac4e685151156156c1428475090203bc15886c70e7e097c46b83bb08ae054c0e783a50be22a9458443bb80b60cb44e1827104d60cc459488ab0dea09cc15886c10e7e097c55182f511a903be4dc80cb077603bc4dc4a5382c60c4424b89c2931f1bdc139848687830f044c78bdd0c9d293e2e4813e85870b0c4de4a4d937603a407986770695291e3608a8b1379290e020892a947b2f340f0852c94532f7c5d78305144f090450a4a1f93762d5c538865e943b077c421444183be14b21bfc9610ff211021bcc5f106f20dfc5b34033959e00cc1c185f086a315b415483509437017455f4a1984fe0d0a50bc27f0e210dee2138a02806726f4567803306f20dec2f84a15985614b2164c293059111362288a290899277e4e086f5090d232646489c8902f1e5435c427b84f6263c5ee89de887710ec2c242c5902e0b121b4c82706d1282e6908bbe93ff34845f1482d9a4220b23f6cd1f17c50ee654d83b88f432a6c68547698ed20ee23bfc7691a150d7e626835e860b313418242b7856e308a156c2ad18451a7e1568c2480170ab4005441d883a1a7a3bbc41d0f4119e620e8c2087830f0433c460787821fb213dc27b0cf10a8e37782a2832f05dc0cb877682b30564303475b8ea61d6a3bac2cf0ee91b8e1fc877e8d9712cc37143918d96272a0c7c3e50721050e0c7814292e725cc4e5446988d226ea261c4c3139513fe27f89c8826b0b2c09a48bf877e22fa431c34910c526ce45284408d732eec4e540b18162272a349c1830d7116b634989c0869716b44dd40138696004a37dc8010df521c600888708e03003c380498990fa1ad442f490d8b36319a185c9c5059a0c2a162c819121a0b124a1c8ab11361a0a413c27b0fd91ff644d868e8cdf315c29089430016209c40c8c23182e1ff44e08763172e2d0c1e0866f16b51ff65ac827b0ff9250e5ee82b69193059c5af485185261a42413c00b184a2062058c8a501611f6e4e087b98ec62e5a21ac9c5086a17bc49485b3120d1eb64648dc48f5326ec1eb81fb0142034442d475b84be060c4134745937602845c080fa8db3097c39d46b982c61eb22bec57d0d711a4e3a58c808cc326ec1ed85a48cb30afc27d89bd0396285c3ed449d83d21272320c1ed1599182e25989c28b4b26ec02d8692801b005400687950cb1150e48a86d8872309c42b48597072114d6452855b08821ffc4e3451d959218a4584450989ca021a0d3c18d034d0d064dd805b06810ebe1a483ae89d723544de44e581c2112a251c1e91365001e3ad8006837306e44dd441b894626f20a1c14302ae106c3a24437869210da10ac215137110ee0ef89bc876f14242a1861a857b272c1a4859b0a8d0a8e18885a483f726ec0508b81161100ce4de8b67030e2b3a015c033005507d63f78c928237186c5e38bd90f71031606289bd138614ec29c87bf026a270c4dc8a8b0dee18544dd86490f2903164de80c50dee16d454589c2818b1bdc4de85b5057a046c37b853903da07bc4de85b5138614ec295851d02da0edc06289c105462724452843b138d03164fa89890aea054c26a89c7007a097c0fd81f5052a0a4c4688545110a13ac43386430c1a205432085f107c602b40cb8b8101890af628e81ef03da14e44e187bb08c6097c4c487bd057a27044ff89c90876271a151c9bd0f8a0a8a1dbc9bd1382270c151818513ea0edc3e289c8876f226c21d89c6854726ec1db89c115c60a8a1dbc9bb0c421bdc3d489c6871f13d418542a393821bdc24387628237270c3dd87bd0f66214429a853b0a7214743df89c10cc207b40f7811b137a07bc0f6853b0a6a19844e089c30f761ef442785390a3a1bdc3df83bf04b62c2c4c489bb138e1d8c39c8bfb0d8a27243058952823726e408d89bd1286270429a853b0a561bdc1db838f138e05842728b631376) (ReplayFast.packedGroup 6 0x262a025c1450f7201544e5811d069227244dd83fb0ada038c1eb86dd073a0794139858114060ed40fc81fb00961c0a0c8c9cb06920d1c3ca8a0282d3271c4b886170e9a0aec4338b1b0d8a1b1c40a827103d6064c63941458fbe270a08ec11d0dba0aec4e18a8b1371047636386c5138a271c13f871113722a2c4e14105808a13541488c8a82070a742bd40eb8ec6254a02ac5ad00a9035e33b810480ab01542d189c680ab03ac081811d1392271c06b88b3032201544dd40d793921ba44e389650ff2273430b88670eba0e741e982a904ce1c645cf8a09070217c449989c90dd2271c4b287f9139a0aa427a8b1d033e0a1406b864a823b03ac4e489c712ca185c43387f90e6e081448040eb81d6168c4e340eb938e0514075811d028a26e408189bb00b60f4c065844507e205a20cfc9c907f61a520a2c9b90dd205144e4811d0586270a0a2c9bb0e7216dc12f8103138e1b1436384cf0312272415484f50dd225943e08b1d139a270c14484d5008a06b40cf411d93721ba44e381ff063e26e40ff8103138e05141b0811d062a0aca1b0c1031372032c02d83d3088a05a218fc9bb023a0c5459087ff08e6289218ac8b314010ace07781a112ca272415484f50dd22e745908b5f070a28b43ff815d02c626ac18a88b708e604cc60284390db20dfa0b4c96513920aa427a86e90ff2117458e89cd02d20c7c1b0813283ff040c4e3814507a6272415484f506920fec2b687230d2a186c159414592ca272427a86e9080a1ecc3fc89bb163a273402d83e10512171c142816308561c9c4e1803509aa01142598233052205120dfc0350d95040e0df85a3138d012e4dd804f0096040a0dfc1ff0f4e06fa0ffc1bf0e9a07fc4598393096a1bec4e34393938a06fc0ff89bb116627244e3808300ab0e4c4b2874d0dd22e5c23182450c862004056870f139a14542a88a9701a601520ffc9c7037e27145a989c5037e07fc4e1434d92f6314a0ffc083137627240ff84d502a626ec24b86e90e9a066c021873b12ca099c37489c9173a1b14363834d0aba15443d441ff841607fc009869309410d3636286c70312157446f80e30471099e1a4834d0e3d0476400811c81d71ba40758738837f099c4e141699376032c1eb87af12ca272437489cd163a05a42e3804f037d0d864dd80cb0dd232241b0825f04e61cfa1dbccf11a0a0eda0dfc1bf106d20f62a98446906f0a1411c460f8aa62e52133c5ad151626e2075c18913921ba44b287f9139a2c742e389b90ec6183c13384730002270c4dc83bf008a13545f4898701d512861a384a0902f135422688d10bcd20460c484868e5f310c3978c408e83008c010896a82e705cc0ba87e282f705ec0be87e289fb006400d896a836f09cc27e4169939226ec06586e912ca2c744e685c702d213a44d18837037a06dc3a0416993760f5c06580a709b605a40de82848fbf2a2c4dc47c180be047457189c30ede214a3d8cce708fd10962128af48b4f09cc2d343f1938a27241a883f0806b061401a46a38c1e1a8a3b7c9c507c628c451940bf95c602fa359c4e7081a08760c3821c8cc32abc209438f871e271232cc11b1a7d18f65f28a1c8c37270c16683350f8117860c383ec85cb0b942cd85e08c2326ec37786610465178e30d89fe8acf07cc5c240df85ae037a214c6c108510f762b383dd164917163bd816b0cb111fe677847e8a0b27d428245858b0a2f7a08cc9c90aee232208bc9bb0bce046408b43f1938a0fc44e4422d8312061c11645a38ff22dea27cc56d07f6151a1f8c3f1126626aa25bc9bb01422bbc07d447f8f421dba0ebc1d711e111de4918915121511b649488a8878726ec13980a1190e1acc5778b1a8093011402483c2873b062415d42c3938a0aa41f0847e83e711ac23682c280ab07cc02a89bc81bf1efc16685e3120d030e06180df06d90e4e1f183d7111d0dfe4de803f003a006c00c89d90336061c0c484d70c8d0dd626a89c2867b205c4e5433b912a0dfa180c7f912b10bf64588a4b14150b6e1208bae854f305c5144265876e270a12cccf119fa028c6828d3f13fe356441e83cb1ada35bc101c6b71a96354a09bc9c909ce0c0207ac3e3110221e425b860081c727241fd85c681ab271c3ef899f137a1b1436386c10f6604dc4db89b901ea243c15384d7138e1b044de86c70f660d241a789b700be26ec101840708e605143bf839305fa038c06a836d015a2b9c27c825b0c22155c0744203869226f451c89c90542080c44883428407272415384d705fa03941fd85c4826f271c3ef89bd0406271c3ef899f0d8a1b1c3d98893133a101c4e184d708e60964448883f07260d0c42f83bf10e621fc4dc860d04e20e04573866b015a18041b987a50af20abc06a878b0d1204da12cc99f138e101c23986c51126267426b89c30fbe26f436081890d8e1ecc12c82af0542035417e8045009226e4433885f0b7e21cc43f86890ab109664e38407112626743d982db09ae270c3d982a7028a096417e877f06760cf4071837306ea02b42af8ae704ca18445b183bd09e21ec216dc9b910ce183442f827107c60e041b985a2840727242b682a107f60b6c2e240f58f6622ac44e88930bfa27242b682a10b8a038407a820308ee058c57382db06920d3c4db842700be05fc1a189c3007626ec1f188910aae0db4056861114b5))) (q (ReplayFast.packedGroup 6 0x85a09dc13b0dad12de25b89ac83972d3404d81ca8d8713ec04b44b782a21b0c2264097938a025c20f83248933339c6e281e5160e352c67e8ce71782375c4e48dc519de2eb425b81eb1a7e37a46f58b191aa623bc24c86c904e91ac6548879a80170ab400541a384be1d4c0d1437b86f6272a304cd41022b2d6408a89ba8b3b16743f48ddd084a372a07fc0ff117608e2258c6f703d21822163c153096105ee18987e8822b086c0bd40ff9376045407f417b982e2d044dc8c8d0d6205ec1348b3b058d1b963e487c310bd1ac660b8c8d0e8213f44b582530d611b6645882fd0e8213f41298bae8d63269c1ad45d19682287c4dc42c9853a1744164464b982e276c62a864b14791a8e64288510d7a290233cc6fb1905086e60b8b410c9e14b410d89b88c971cbc59d828e8c27184c11f463b8b36285a31cc7b7144e0d7a2bdc57b1a7d18be4ed83e88c1f073402a8b590c1e26ea281c0550a05030e5ac89bb168226e44d083f11aa634fc1db80c30af9183e1f481cd150e149a21ccc3d087116b65a0864f1856305c2968cfb1372043c39787310fc6323410dc21b02ee16b22cecdf10b3911766e6845c8bf7339c1ad41c983921dda2eec5291605125657b804d13b612543e645d9950e094a2d6cc17179a140c2be45a3927637c46e58ddd0b3b11142fd44f989f227022c4c9bb07ae1eba2bdc3b7138503064e58805114a030221cc3cb087115ae1ee82b889070574241847a8abf21f43f7878e8abb1dac441872a8a9f27dc57e8ac28a2b37e4336422b8f6608aa282cdf10cf912de673847f096d0e6e6e2839a84eb371413a44f9938613e4545450189aa293a27cc74b0d82076225bcbad096d121645583fb14e510e6443848484eb10e44f1866d070a09d415c44db83be255a267c385057112de69f81958802354c583841d03290be60ef82f8832b221c58c81948737372c6e2843913c619b41c2839b04eb09d425ac88b088a14a46eb44939b9610e2246cce70ed112161f2893b057237c433683dc839b0fcc6b581cc87d335a41f444718fae37ba234cb351111117659a8de2888b162444444398b12378a20ecd591add10066ab883a87e3355c6b7400b801620621f2ce2311190f767118b228787389444643939c4a1faa1c2ce2516450846429821110a90e061f182730d610dfe049866a84df09bc4e4437d8c7208d219fc505139505b62d9833e82b305b40ac4145802205121b7c8810edd0da62cb83dc86c30b3452941038206271218fc7611381050e0f68142862b10741e0867885f30da442142d39126244c490890e8577163441942b38ec62542140c9c309aa0c0c1404289937622044a94281978608e2137c23905421e72133c1931799082e67389dc8327078c220404b80961b743a5898a823b0f8c4aa40e386fa0fba06ac3e51649012e4e18a8b1372038c06a89c3023a1ba43a6804b120622644e3411d80962724273840d004e087431786d7138d038e36e89cb137203544e1804b13921034273821d01c6082c08e89c681ab03544e586e9090a271a06ac9b901aa1b742da40d59372271c30b88671386099c4e2804b080603544b287f90106176410e40d58096100c13389c5137226dc3a689c303b21a844dd86dd1372271c433874d0c2e01240c380e301aa064c2cd82d7174608742ec89710a09099e13389cb0dd212144e342679372038c3a681d91372012c48286c705ca17744e3420b8f761ef44828205977a0aea025c04b0dba1d2c4c541eb9a9607aa0ffc3e307a605fa0fdc9c902ba2f8423841f985a227aa025c04b03f21a844dc41f99516270a0f5c80903ae355a0f2cd4b1076355c69b847e83af1fb431d89fe82d3375c27a82a90ada0fec2f38bf28293157c1b7405596da1a2c5b5404b938e05a40f5804b00aa272c4e180e30dba0aec363827f03ca09cc433839d0e9a26ec1f0805b09aa07e424b84db02062c34365814903ae234411c80a107861404234848c83f3185c3a6804901c61b7408e88850f7e0f0c08f85f10a8907ae4e18a8b137105a64e38169138506fe4e585910a9e13e20b4c6dd03d603540258055139606fc0fc80551396012c0f586dd01aa06fc20086dd02d107e626a89bb092e1b743a683e100b60e740f28b1b04e6154c25b84db161a1b2c0a4826f03ae23444d641bf8dba06fa0f5c1eb137106fe4dd805b07c2032c22282cd008a13540df81890ad6107c24989ad061106fe26a804513760f8402d859d0502066c26d8149037d07ae54589c281ab1ecc06a419d869210144e34145937602ac1eb86ea81c71b9436282ba81ab0aec362811c8097012c3a586dd1315012e02589c281872db45b58a870d16149a025c9c50096135406a87b901c626ec24b89c70c2e1d3402a89cb06921b741ce8049018605141da80d10ef214120a2c0d50e9a271c30b805513961b7407187b9138a012c26a839d00922a5413980c31376125c1eb887111aa06742a2820b0026273c3bc8233052630a42f881ad1575030e4e386dd0802030c0b440d581aa270a082c2d30209035654589b88187271c49486dd00aa272c449899f080e1fd40c486a30ee226ec17c83d70196151405687af0be2030c06a40e38dba038c3a5898a827f154c307813e81c7012c4e389c30dba27143d9846d01c6047615d8c2d0d8e09fa071ca8b1371012e02586dd0e96) (q (ReplayFast.packedGroup 6 0x352c4dc89bd00ca270c2a98153138a135406880950206038c1a483d30d7a33f45a08607182e0ab406d8bc90782315c162882b0d3a048c6738bc1190a010c1668c1f138e077c6eb8dc510ce2f743278a29175a33bc0f281eb079603e461580a30bae23145c48a370b7a062414040f9982e0f0460f81df0c9e28a45d6810304a627141728df91b8a14b45e687e91a8230f46a9893b04ea222c6e583c305720e143368df11a6e19a43e6862e81df26e403289c71382058443385490f7a1eec57189e681c727043b185b70dea234c4088941015d03464e0876309aa1bdc4fa893d11ae00f41e24095938a270c35e8cfd1682181c60b82ad01b62f241e08c57058a20ac34e812319ce2f046428c1f138e26f40ef8065137202546fc80e317ba193c5148d3701a1038e4e087630dae277c37d8ae2812b27144e186bd19fa2d043038c17055a036c5e483c118ae0b14415869d0246339c5e08c85138e26e40328b731a9635d44e08c1f09aa26f40ef815314e2375c6e28101012a17842c78595030e34dc5ab83d914a222c45148401175a33bc5ee8b0703d615f458c87e9127610943e6888b1b9637744f1839305720e1433e8ded08e2123c07140db9372270405e40d19aea2dcc24c40a383d2006400f80978c3e0c32045c6f50e71019e6a984fd01ed019667e89c5137a019404583411856019c4e589bb012e315c4dc89c105ca154c1f081531386125c4fa851d017a2f24002808d138e34dc3d88b410c0e305c1568b5904f60b144d88c1b0d46040c35e8df903be352c6eb8dc5008619a411c825304d22f7410d80c30146096469f88871aa60f0c15c83850cda37c449d8c3d07ea03445e940d38c0e305c156869d124a176417c40d180aa173a04fcd370399025e0458067139626f44e289bb00b6270c04b89f5030a07e204bc9c51682181c60b82ad137a26ec03283e11382019c4e589c318ae2d644dc808b06821e9c5e4827b058a02344d88cfd1856001460d86a3008602546fc8d7503be054c6a585531bae371428e866919ce2eb467781d717ba18240ca408b9382054c4dd89c507c2019c4e58553137a016c4dc809f01de03440698b0d13860ef426a8871059a27d4365844d067e13a405e83771852165c4688a5102ae025c52b808a817b1d4c36081d8813f271462b89b91382054c4dd806507c2019c4e58553137a016c5ac8cfd1682181c60b82ad1aea270c35e84d5012a37e405e824104da07a42b880ab008e027c4dc87a6813f2f2413d869d058a048c4158ce7178232144e380db175e0c5404f8c2f0591036e69b8498817b26f44dd8067139601944e089b9138602546fc89c51aea315c0ef8b5919fa37145a08607182e0ab461587a7179209ec0468005058a26c460d86a319ce2eb467781e503d62c1c58c82751b9610945ee8114808713540a9804311a223540c48a36812b13540a989c507c20b3c2778403030e11d42ff8565063a271c2c7859506660cc417a80610e360a045288a8f00ee02840a4408d982e2d6413d8c1f185630d45a08607055a1a744dd89b90f6e0d7c2818776800b305c5ac827b183e30d44dd8b4101b62ebc182800504a62a1c3bb406d939603440698795089d019603289c300ce03e44e089c9137227144dd83db13960b344de8173092e271c43389f509aa054c2cb85910aa6016c03689b9137a272c4e289bb14760b3424b8173138e05844fa84d50aa6062436086c70d8a16cc1cb8ae306fa0a5410389cf060e0254046841e80db076451b875300da26d446288d5012628ac2de80430bee0c9405e84e30936093408881bd05ed05ce4e589bb092e27d443884d502a6271416685970b220f6c2a9805b01a20e5437789cf161a13a461482930a82055c09681ab0472085c13581c30aa903e64e289bb00ca019c4e589c30366271c35b89bd01f2125c0e48d3718ae0b946fc81df1792339c0e989c500ca019c4e581b31376270c4e386b71a6e26f407c84970392135462b82e51bf2077c0a98bc9031223445ee817283a728dc46a804317ba05ca0e4c9bb07b6169443741739682181c60b82ad16b209ec162869d024626c42c689c519fa2f0460f8c2b186a1b6441980671376375c4e48dc50c9e045410d8a29014635043e78c1307ea0f2c49d839b11160fa41e182b9070a19b46f886690b3e269c544817307e506ce0328067139626ec06880d3138627d425740f993721e9a045c3250386085a032c9bb138a0f844de80671382270c4dc806513721e9a032c9cb138a26ec02d89c9138e1fbc61687bd10ce1a34438855302c2208c57381b108e60e94123825f090e2354139803d13ea08cc032808a81b709ec60f8b41137230d45d783050e5e072205ec239154e025e4e2841f0472036c3184067939226e44de89c11386019c28989c680cf27140a989bb00b6154c43883e100ce06140c484e913ea0ac451b80650431019e2a984d5138a1bd40a989bb00b6019c139873f1292068c1e281b3007a27d44a08b4d015e0c8c14980db1169019e0a984d50dea27144e489bb0b6a23440808553114a260c02d89c70ff2019c0a984d511a2154c4e289bb00b60b3424b89f5012d019e61687bf018a025a032c06500ce03e204bc217138a1b0c1408097017a0a4c17a85f106521f9c0e94101859e17b2036caa500da040210bc629159203ea036c07100da) (ReplayFast.packedGroup 6 0x154c2a0844d014615e451b89490d8e2b9c45387930c8a13fc5aa85590bf205ac38487e5125e0d2c24b82a2808f26e44de80651386001400380131396270409d89c91252154c35c8773138e00ce3d983c717ad00ae20289c6802700144e589c310e2135403289bd137226ec00981ef13ea011c4e084e9048600f41e28c910d0e271c3628a18802726ec00380051396270c43889bd00ca26e44e08087016a0ef424b834907ae271c0c889c90056166c2cb806d1156102c28f8b0d0546004c053809306e218041bc8033031208aa036c9c3000a272c00385750526154c0a9844d005626f405a89bb138e0f5c26a89b9076a219c28e80430be2028c11c8a37017606245218b88806713542a98545015e0122015c005139626f44e180b500ca26ec0038497032227244948349138e0f5c4e0887109aa054c2a989b9011a19340368b15095e00ac3fa82450026029c362818910ce09fc2398093161200cc3c9876d0d0a1a2c6198b54816b26f44e180051396001c03289b9027627043d989c91252010c4e38711103a1fdc2398a370146100c2bf40a382a6154c4a084b70ae9021e0328087137102364dd849713960ef443884d502a6154c47a840306ce061c10e85410a7e0a4c52884df09da04b41aa835313aa069c0a183cd0386071410b8238810f29244e34047892e27d2019c2350bde2782015c9c91252272c2a9853f162a100c5fc4007937202f44e0400580ca26e40028b53138d0016019802b137a270c4dd89b900ca27044e38083092e22dc1fe83ff0dde0fe46fc8d37147e0fec29488ab03be2d646738dc51682181c60b800b0dea1c343158dd90af226144bb897f014e352c1eb8311010e0dac0238465055230ac67d80a3103e00144dd89b9138e020c1eb83110f4a2c240908601010e1d4c36081b70c8e0b04357891b122a1b340c0824f0b820924126812f02620e341c4884113361d7c00340059792023462b8769000a2f742c68cef08fe079410d85ad1a0a030c1328438806726f44e189bb006600ac4e080651372271c24b89c911561bd44c1870d0602100c3fc8b0d12be256c4948ac1048a219c3d98bf9133a2df46298793044a1562019c0651372020c4e3402b938613544de8153138226ec03289b9138e020c24b817307ae02d4341834701a200ac4e189c7138226f44dc8065010602d44dd817301aa144c6ec815309aa1a0c0688c5703be305c5a08bc90782307c5ee864f1452181c156869d0246339c67787a11a6e002c40f87690b1a07942948d4b16b237140b1818302ca23445288c2b043619ec13281eb1a7e0f2c6a9888701c626ec1eb84d509ce0b5c2a680d3026e24742c9847d0142044c01989bc8227044c0a287a481c737e41f282b910ce1fe41ee80e30cda276c34d402b86221284377808710ce1fe4021802b0472156c0c085cb053207dc11440d5868e26ec1eb849702a6154c1de85510f2a035422684a10dde0a8c0538117161103463d389b8816b27240328929114a26ec4dc89c11386271c041817307ae26f424b84d502a61bd44c1851308ce154c43885750ff21e5414a8293017a02d443387b30efa1814116860d01a20b1c3b681bb039d02d64e488a5130601944948153138626f44e089c70a26154c226864509fe26e404189bb017a15d41498871092e1e543fc86f509aa061c01383ed016a0b1c09e825f08e6183417f88670e0d05ce4dc80651492271a0a4c75f18a5038e4e484d501c614020a2c3a9161104f64e384d502a61bd4386855306ce27d41498b2f058d021e4dd80a111d62c22015c15308a212045ca89bb0dea179c0438189056228dc015819a81c7156c37a8153137230dc4e688b30b8e17c42a281a30b7a16fc231408782a617c411c8087009e169c4a440d589e6063a023c9bb0dde15dc0f3804681a7139c2cc857301a9011e4dd826d0156051402386ae81a3054c2a9845113920c5c3fc86f51306183417f864301a6264c22b8845127e0342069c0ad02a6154c22580e113921bd44c1837306e20abc2958c99058e08fc4a488ed0e161e62068c4ff047d028e5ac89bb1682181c60b82ad13721a7449280d305f21cbc2084065937a26e403289c30146038c4e580d1138202f2068c0d10277272c2a8815307f6154c53a877306f601dc0c2881681c701944de89c3058626ea051c9c3138e26f44e2806509ea26e40a989c1027604f40a4830b0206038c37b81010146144c36381ad02e62d7a071c9c109aa054c08080e30d8e1b1435841738af219e20a4c4d502a60fec341855309aa054c06880e2827b0b0c4dd413b937a271462b8065138634dc0ef86bd138e13d42948cfd1b8a2d043038c1700160ab44dc8d75027a1fe44338bc919ce216436b83c10a420f8c3df8c1f0d3a20ac0b981230b1a2f04458819514e22dcc6a58bdd05860ec4200864f16ae094c5838a290afa2eb467787e903d630f409d89c509ea0aa419080590aa2052209dc13b0232229404a4195858626ea0b9c01900360b7a09dcd75137230ac09d84411bb22f3449d859c8293154c1fd856d084e111c354413d93821d4c4c585bb0dfe31ea088c55106a208ca080c7630a2d03e64e2829f047103be154856d08f501964e48065139622944e089c70e19036e4af82788147270452f88d30dea1d8c46b8a2e812b27044e589830b6204f4045406581de)))) (q (q (ReplayFast.packedGroup 6 0x27f426c803300ca2cb410386c708e61ad41be8797118e22f40468655133a0afc4e281f307660f8c1ed8852840f26e44e0874d03b103fe4e184d513721d3430b8867163601241f5830301fd07e64dc89c51492271a032c273152900ce4dc89fd0056136459689bb0ca6019401985f910061e020f8c9c309aa00ac4c686dd1372271c30b874d0dda10f440a81f90b7a0c0c2a285f104ae2bbc11f828315b5035e43889c2814b016c13683db138626e40f884970dde08cc3088867014a035c37641f9938e20e42dc41f79386125c43741eb9382012c4de41e787ee03620b8ccfb02e6339c4ee416b8416178a0b3c887163224ec09ac1ab037a0e1415c40d982e2036207ac16f0cb103666e2816a80e710241a7813480d726f42b880ab01b203d41b582af0ab2059c035846b00e612ea0e9c16d137e06520d3c93b088a069a0e2c9b910ce0bcc4a5417983a605e40e2416b892612d40d5816b0571079667d857a834f069c0de856a83a734dc4e38af718ca071667d8495138905f620982ee82d70e140de81c50a52375c4e84165938626e43df82cd0dad04f60b786591aa504be0018c588203339c08d40d599ce0592042c36f10a501ee37d8c7a805700ac03d89bb13721f6c002402b81aa27244e1813d025e00ac20682868057271c097802b13821bd403d89bb13721d8c4b086fb01aa1fe44e489c3090e226c042893d0d8a26f44ac88d718f613d42bc816b06920f4c16685190a72040424d86a8827b00ac4e086f500f626ec4dc8763138e1bec06a89c30a4a14bc0138487027a1b1463d8085138a26f40b5c34903a500ae4de817d139200ac06a856d02d60fec2c041d78fde26ec43e88670ca605845b086970bf107063b18714835b26f45ee81ac82e31b7c44581ab05720e142ee81bc82bf27040b084c102be05c436289f2835b077c189416b81aa24cc4e484f5055201ec4dd89c31372218c213805906dd00ae4de80d513920fec4dc80d500f626ec4e080bd02fa272427a86a103ae271c34a81e5139205f415480d50ada13d4237816b0e4601ec4dd89b90ec6270c16683d3071e28ec2c8859706561aa402e81c1035a28ac28887e1105e19dc25882e10056295a0f2cb7300f626ec4dc8763139205f415480d50ada270c2a980430bce01dc53a873d0f460f7c4b641d7937201ec09689c683a7272427a83d3055215b434a872309ea0b345048a2d1095073e1a7828a82fb271c4e289b900f604b20bbc17702fa157a045c08b1381073630384db137907264de88270c7907166f98514838737c41c941bd9be214520ddcdcb0fb106de67887a0836737e420741ab9bf20f0a0d3cdf907c9066e6fc8364832b20b4200418f8b1a10020c0cc85106105ce416883082db20b4419411b823627fa0b2c11b1a81058e10d823c8277105433040ff81fe26ea057c13b015d056e573816c80cb263403240bd817a27020a2c2b31381041608289c2828713cc1b4413b81c610ea080c9c712c2226c37a830112ee25fc4dd86fb020216dc18f86c508e61d5c2f78a0d0f0625ec15785a90276142a09ec9bb0ec61bd4299889b138e1fe44b086fb0602121c4bf89770b6e1b1423987570bde28343c1897b055e16a4410813b8ce621dc4208a2115a504c60718bdd0cbe10ec09889bc826f048c162848c8263077c5ef412f938a01ec4dc89c7025b26ec4e0876311022f5c3fd87f708e627bc0ec815f0bd616ac2544117938e1fbc44d8961166e29b203dc07b1392270c16189bc81871ef44e38867165a1834138407b80f62702049c613138d01ee03d89b9017901ee4e0812d022e00144e480d50ada271c4e189b9026226dc4de81370e22219c3d987f70ff60b7423989d7146e024c2ca88f50996061c2c785f500f610341374093826e26e406a89c70e221fdc3fd847303b21d2408b800510ce2ff43ab887f080a2d646ba89bd03be26dc5a0860717920f0434f8c170d3a315c09182c5025e04b46a58c1f1a6e37644e489c31bf21dc45ee89230faa193c2468699054e163441887b101862c641fb809315ee280c6a981e91a7e30ac10d83b680f7272406a856d1386028403d891f06e231e41c18b6702a628ba09bc9bd139204bc4e18497032104c609789c901aa15b44dc87b311e60fec2c0412f938e045c00289610dea226c18089771372020c06a87f91392270c56089bd0d66219c3d98735069904b64e38a491371045e08b89c7149226e2090c04b137902163fc889b12c2021208bc9c1009626f2089c7dd0c3103ae149893081ab2704075800501aa272c4e387f3087d03ae06a89c1139626e43a686e9138e1fcc4e98b2111661cec23988351329038e17c89bc81ab271c4de89c10096001459f40d387c2016c167889681a31aac4c688e51252224c46e40bb8e4609ba023c0471381024e36f888b01260f0c33684ce816b297c5ac40af83be0a9a049c5dd1be1023604689c880db272c0368728811b17142ac401382b6004a043c9cb130222544b087f3046d01b6540871c80cb1b7439286ab0e41011e02589bc806711cc173402b84aa09f2009c14d0475001e07589ba800b26e44de89c3000a272c26a88710026270400386f703de27d4274803d078a24f2003c007137226f403289c3000a272c009802b008e270409d804300da2724494859b0066271a036c9c912521d8c4e5887102a6) (q (ReplayFast.packedGroup 6 0x10ba04fc02b0aba26e401980050e7207643f487b50e921d5c3e682d30d320fa2024c02b0066001444989c3137224a420387ab09aa1dc45ea860d034601242a240979372271c433802b0066001444989190d821d4c2d0865b0a0e150c436827f165a030c3dd8927129618340e28aeb044608343af86a4802734dc4e3803300862cec054801f003600ac00288931682181c60b82ad138626e44dd8b5714e2038c34e811f0d7a26f44e08bfb0382035c5e4858518ae057c0968639175e0b146a58cfd13622f743d88103031e03dc6a9841d024e34dc4e18043138e047c35e89b9006600140158893137627040e089bd18ae04b467e810301ee2cec5a08b5714e2038c60b80a901ae16145d78607055a1a7431c87b102be352c6a9841d058a26c40c78bc9035a05a41fb8bdd17f60d2404b8dd701b2154c04f8c2b0026108c1c3409f937200cc002802b112607045e48a71167602a460b8b4119ce027a093cd7502f6049a0b4cd3718221fa43e64097937226ec01989c300860014015889302be0d2408f83d3025a1d8c00d8269055215b41c780970c6228241b5805d0bf20cdc05688e3032e198c3c488cd109a213c36d8a34824f05a407f411f937204b44e240ab8046006c0f4826d0ae202ac634409786920f4c154856d071e0dac02e8126808726e43d3804280f7161404b40439372271c4338033000a01ec0158893138606544e089bd008626340b087ef14920fac05f8179138600cc03d8005138e2cfc4de89c11372010c524819510ce0fac0158161017e125c51b805b023e07320bcc82310ae108435686f110f605e40ec86890f2212b20bcc07b00b600ac24382730acd010e4de81df1382271c0158033000a2fec4e1807b032a1af45a08607182e0ab45e483c10d3a34dc0058d4b02f2375c0218d7519ce207c0ba8cfd1056315c0918bdd1782193c4588585012e063c353813c82eb00ac0198005112626e43d987f508da285a021c9c700f606544e089bd02f2375c1f0805b005600cc0028bfb16822f244e18bdd0c9e06c467e811f02ea339c6a58b410c0e00cc60b82ad17920f0434e8005138e2cfc62b812303be161404b8d370f62268416283b9192e270c24b81950d7a277407b8d5307ea0fdc06c83e90aa6010c03981530f9a08e412987950c3e32345e68c3f142907362a9804300e6054c11c8795128106c64dc89c710ce00ac0198005112624a43d98407133a1dc43fa846d122e18343fd86f304e21b9442f80950426156443f858282f300cc0028b3f00f600ac4e189b905861f140bc8929080e20743b841959372271c4338033000a2cfc0158893138a24a43d98407138221944db8a490ee21fd4169846d122e18343fd86f3103a0f5c138866b10be02b443f8873012a314c2c188470f4a258c1b9409785b6025a09ecd4b1aa604f420e83e682f30d241eb8361055213d451182fa827b352c6a9841d1632073406c4097942a0c1204ac9c10ebe1d2439f407b938e01ec4dd89b9006600ac002817703ae270203dc07b0f4e26e203dc07b006600140158893012a26ea03dcb41137226ec5388b570066305c5e4831507b2352c04b8dd70c0e0ab4071869d0016270c09e8d7500f605e435e89bd03be13d431c83d1036233f418e89b118b2315c0ea810317ba06b460d85e3032a268458c83f7026b35d46a589b9137629c45ab802b006600142e98b411a6e03dc3f48d530f9a05ec1f7846908ba04d20d8c9b9025a271a0bdcd4b15ee01344ed8c550f9a07840bd41799372271409689c680f726e44dd813d006600140158983138e01ec4b087f90df2281209ec0971bae15b44dd89c3069204f415483d3145a107c1b580ad137a270427a86710ec6286c196413d9372271409689c6812f025c4e389b91376057a04bc9bb0066025c015800511260252081c9b916822f240198b57137629c40ea81d0812f26e43d389b9137605e469b89c7138604f435e8d4b1682181c0198c17055a2d5c53880e30d3a002c5e4831503ce33f40d8813d138e34dc0bc81e719fa2d044dc89bb14e22d5c0198c1717920c544e186bd1a96181c15680e30d3a002c1e98349137a2f740ea865d020605d40ef835f07a226c43d88c971342025c5ab89b9137629c45a0803303aa2f2412e8c570359025e07b8d5307ea0fdc06c83e90aa6054c02187cd04a608e462b85fb185607a404b41b19aea339c40f882b137a075432e89dd06be03dc3d88d53031e107458c83f701b206c457b41e7937204b20e8c1ad04b905d61e9802b0066001444989c31abe35844ed828f18b2212420f82df0ce205d402982af0eb221aa0e6caf70363010c62c4179938e00ac01980050ff225844d989c0827b27144dc812d138d03fe58c81e681af2f742e840a59a6e05e2046cb4117ba0732032cb1913420fc4325813c806726e43d380a51372270436e89bd073a07ac019808d13fa270c4e388670fde25743f883e3059a035c239806503e1035e4e089b90e9a0762052c1eb1372271452489c6811b26e44fe874d036101964de81f90d8e1b1401580c11372271c03286e7177a130400080a5137501964dc89c710ce26f40fc802b018201945ea89bd03f226e43a688f703a200ac4e382d913860b3436286c70f762b8c1318245137607dc1da80fe80cb15244dd80d7014900ce4e081eb0056270c4dc8893131a) (ReplayFast.packedGroup 6 0x260c4e489850552251c0158579013e096c06983490a76146c03a8aed15fe03441b640d385522e7c516879f01a30f8c04f825b0122216442988911386031439980d1173e2ccc4e340d18a36271c5768aff16660db2002c0a9000903065e280e108e902fe4de80bf001627144e18403067102fe4dc80131492271a054c0a9138a004c4e38a49137102a64e080bf1372271c43380a90026002c2cd87f1007a1a343de8204817f270c00580a908060ce44de40ab801601844e040a98026030401540a784b601144a640a590d20efc1a1409f89f226f2033ccfb178234dc6a589dd0f62074c5838093163226840978066813b272414982a10139025e1a7829113d9025615483e10225024e4e48dd90a52069a046c7ef118102262f3819e80f7135408480eb08550146084805080d737142948d4b1a6e35d43d889dd031e019c583816680cf352c69b89c713420fc4033852680a3010419a805080970b540e74049898e054c28489ae808f304c101841c8027270400989cb008e0014015833b138d010e67d8c1b02e100de43387f9068500ce69b81e51aa60292009c9c70016004c4e089bd0096001401589b9006601844f485a1138a1afc31d4033937a002c00989c10b36270c0c38037138a0b3c01e8033131e1bdc29885230e7226ec02d83e10e8a19fa019c00b002627042cd89bd138600dc4e2803d146e13bc16781870996012c2c785950aa6054c5288033118a28bc14983b1065e0a7409c81dd079d00f600589b90d8a24144124037806e30ac005801318ae2d0430389c1137a012c60b82ad17920f04162869d0246077c0c3802b000a101c5ee864f00f60ee42cd89b90e221fec4db89c310ce174c6ba80271a9612e4255812d1126010c2028bfd0f6624a42398b5910e6244451b81d919ce058c3448913122e201c3a4874f02de1a642e1810d020205b44d0897916320fdc01e81df1792002c4e18b4106b6043c4d380d3055e1f44154878a807b03546a98af708d2012437b848700d61eb446a815b007a158c3ca805d0f8e0a2c14884a50ef501264dc800b002627042398a37005626f40258005112624a43d98911136e174c2cd8d75004e0124239802b1252270c3d68a0311aa056c2ac87c70ac501ae6a5849303860ae41c285051bda06ec63783ee8093352c24981c305720e142828ded037631bc1f74037801626f40c381e9002626f4015800b1382012c00284070b3626e438887fb136e219c096889300862ff4494847304da0f8c43981d90d1201aa019c153138228dc0ec89410016270c4dc825f093600dc11c40138016270c2018013138a0b3c4c889bc8027271c04481ef138626f40f689b9138204840028553136e002c0c386e3080600ac494889300261bdc04a842d0066162c024829106c5022600586b9138e00ce00589bd030e270c201802b13721fe4019858b176a00144e0833a8067002c4e189b905ae020a009c9b91376004c44085470af200ca02ac9c1114211cc39c40499386090c24b802b12521ecc44989b9080e219c5fe8043103a285c43984730d5a07f2021c7b310fe05fa019c9bb038e1d8c4e040138016270c19c89c5137626e45a989c6801700cc00589cb000a004c3df802b11262704058872d101a202c23988c31211002e00580130f7e00ac01980051126270c4dc89c70fde270402180df1859002e6a5800b002600ac01980051682181c60b82ad138626e44e38d371382315c3d38bfb179202344de8bdd0d3a0b140ef864f024601ec1dc81950d7a0b3416882cb1aea05d40888ce719fa375c5e089dd08fe03dc0e9813d013e02ac6158102801726ec005887d002600cc002802b138626e44e3886716e605dc3f782cd044e27142f480d10125002e0248d4b1682181c0198c17055a26e44dd8a7116ae038c34e802b0aba004c3df80051126002c4e189c71a6e01544e28cfd0d7a0b346ba89c103820b4c61680d7103a26f45ee81d502622f2467387f708e6077c40f89dd121218e441580f7122e1ec46a9818f083a2c641fb8c5703b206b43a48699026901564dc89c70259012600989bb009227140b289c6809326e45a989c6802700cc0098005167e271a021c033000a00ac4dc8161017d004e0218023003e09a40158033000a270c4dc89c7002627045fd89bd012e2f240a685f118ae2f74024811f02be058405f81d9146e339c3ad8a2f030a00cc60b808d01522d04327807b1a6e181c156869d024633f43d889c70d6e270c4e286bd13ba03dc6098b59058a0ee415d87ef167609a400289b901560b0c2138c2b1bae04543e783f507ee036403986cb07d22bdc3ca80a707e635d402a86ef0862022208fc0130086271c4e089bd04d2025c019814d003e008c2f88049005600144e18bdd18ae2f245fd8d371a9602ac61582c31bae027c081cb591386271435e80331676305c5a0864f015214b45e6808d00f633f412e80f70c0e0ab434e8123036e0bf46a9841d058a0ee40c789b919ce1fa43e68c1107ee183c06c409f9a6e270c4e38269012e00cc0a6801f004626e443389bd0be201244e286bd1676315c60b8bc9168200ac0028bdd0c9e02a40558c2b0a5a2f34046807b19fa097407b8607055a1a7409181b705fa352c6a9841d058a0ee40c782c31bae2fec0b483f701b2135404f8bd50d8a1b1c0d1854504fe16f436d8b610ca2))) (q (q (ReplayFast.packedGroup 6 0x10430d8109066a014401789bd158a022c4e289c31376009c00587bf018a24ac45f83e3064a0bdc0d481af14de03240638691161a0a4463e855681170844530892713821b044d9878703b1020e4e1802700162a2c4de40499382009c4e1800b137a2a2c360808a804f26f401389bb0092270c52f8a8a8093271c4e0802b17f60012013c9bd0106009c4e08061138d009e06a89bd00ca27040138083153a096c04c804912662fec4e340d59372004c00280bf022d009e04189bd004e106417189908107020c4e340d1809e03ea041c9c501a226e405f808281a3270c4e289bd00da1fe43d9885d153a22e401c8a8b1392270422186f5114a26cc494898b08521e1a024c55308061c040c5800504b60122060c09f0151021e0848ad680db27044de806d010e272c2cd82ed05d60cf2043c065010e0304036800d1395030603689cb0b3603040078017067903060608087077e270a060c08700da272c2cd80d5127226ec3b1806d1396166c35c806d1396166c04380d5127203044e3845b1392061c0688243034223844e2805d080e0a242d0835c81af03cc33b80e881a301b44e586f71376271c060845b1392166c06a8391046617942bc80010e7223f406b888108e61fec17f86210372034206bc06d1396166c4e2833913850346449878c818301b44e5859b01aa021c032825b030e2f140a984c70aa6100c006854b086e0af45dc88db0182228c2b484bf01a2185457089c281a3137c13089bb01960f5c24883c914aa2dbc0da824b13e209f2036c9c70dea01b44dd8145010e096c0c38461138501b637a80250ff2035c03689f9011501b604380cb0ff2035c04988ab0dea009438e855b00da061c06885890be2281c4e140d7810e035c37a8087028a270c12d818708c1035e4dd890d1385035632b83a707560d244e589990125034e04389cb098620140cc850d0f0a0e2a043c02b0026001405f8087138d02fe2cd80be81a3131c0a984e5135d02d64e5889b012502064b08025016901c600980910442020403887a4817722944a189c88173135c5d989c2816f20144e540b58dea2812031cc1700c501f603e8874816717ac5734093939600942d840898d3a04da042c9cb0dea00943fc806c80cf2294005806504b602cc0628907121e298426b81890be5019604f80a880c7077c31c40259386260c0158a69137a00944e482c3151605144dd404d80e22a62023c10b005500a6015809f1a96272469b8029185604642ea806680531ec40c78b0700ca024a012c983137a00940158a8b1385009669b80b5130600ac4de809f182e315c5ee82b71382018c04282c50d3a048c53481451376284c3d38b4316b2078c05783b9130a27243e286c11aea00946a58dd912fe25dc0c789c718021fe442e8dc5005214a45838231045e11dc63a806119f6339c4a889dd011203dc6468d53008e1f3458c804d0b4502d64e38983005629a44e08063028a26ec50987a7168626f404f8c5716b22f740f180af13921f143608c17056e021434e812312fe25dc3fc885d005208c4117847718ea018467d8c1b02d500a64e086c112fe25dc534802880c71e9c3d989c100c61b0423b80b9130600ac4de809f182e315c5ee82b7010a0b1434e8123016e26ec5098b4316b2078c05783b9130a352c69b818f138e339c3fe8dc5004a25fc4bb8a69016a03d46a980470796024c1fa89e500532e44014850b0daa10cc06d40b998ae260c01589bd013e305c5ee82b7010a1a7409180b71376284c5a18b5903c602bc69b87b0816f29a40a240b593821b045348399168605144c1802b137a2f7462b89510113027c60b87130e0a30ac6218266810b02d40e4406380c629a40a289ba80c7270453486c10e72260c01589bd0af2032c2c48ac500c501a65c881d88097032c4b4403f807e04aa016c091020e03b2012c02d004a1ecc4e2402d930626f44e4802d137a29a40a2898300562a2c4e1402d937615444c189c3005a00ac54e84a1139100b601289c5128e265c4de8983139200b401589bb153a270c45c803986ae012c119402d804a27144a2894712fe25dc534802d14c2248c4e086c10c8e271c42e80290da900b64de898300562a2c4e140298d762702003c001000d00362a9800c804b260c4e4802509ea26f2012c94700721dfc2bc898313922614154802b013e022401c802504b6251c016803f010a023c54e80691376270c3df82cd005102164e184b3126626f2016c98301a215e405d81328053215444880f3005a0212012c02b04b62724155814d0172146429c85cd082600a405b8025034902ee4c183fb139100e64c189c9011200ac12d80d10552251c4e0803907c60f841e989bb13861d8c04582e9115e011442989bd17aa1b140fd87bb063a034c07c4039930627241548039003a006c06889bd05f6270a01cc9bd1382260c015809f04b600e404781ef136902e60f7802b011e0aac28c80b2807329a4044857913062614068802b017626ec3b188d704b6272415480b9055607ec01c8412817315e44c1898501a202ec4dd89c9055208e406a8537082619d402c80b881ab08e423c826f01ca067419540bb926600ac4e48a9d0c92104c21380ba8113260c01580d113920aa4534814513762a741f080d5137a24cc02d860b065a270c19a808881ab260c4e484f51379034e02e895281a3) (ReplayFast.packedGroup 6 0x35d462c8253179a1da43a789dd023605cc0124043938e0c644e2804300b626f2021c25b0122041c4e380430f761ef457387ef008a012442c80a10702291c24340499122219c27840438fde30b43f888910e65010627a842705520b442ed403f9516270a01bc535000900be36086d3192100965838024805b271419a86228053315c37b80c100160ad40a286c1073226ec5ac8b431426078c057402596ba02a200cc4070ee1005e360847700d100264e184bd003226f400b8009016227245458145058626ea00cc02b0992004a00bc037138d00264e3802d002e004c4e189c7006e291c3d98019004a26ec44085af10c212f44b98763013a00240138b9100da11da012c0190052005c00989c3138e219c01b8a47004a12f44b9871d0092009c03687b308ee05243a140298032005c00980cb1392270c4e38037148e1ecc0418087004a12f40428a3701261c745c188ab0ab61402013c9c3151626f200cc4bd01be305c00b80131386271c01b805f16b2209c15689bb14261ecc6168b4301c61a746ba8ce70cde020c465825b1b8a26f45ee81310126078c031802511561da438e804509aa054c04b84f10176315c1488091011e17c4057802f0051005e25e80410d82027c01f84c913921ecc027801904b601b40a980b9138e29244e18017008a135401380410f66013c03689c710f202dc42f88610d8211dc27b806700862e444c54027955208e4270802680831ecc027801913862a2c4de403f8992272405b80b5004a121427b83750b91005e30d8016803300ac00580d30009005e4de89c7002e03c44e287b3009e020c52480188067269431a80e68033010446c81db020a13a4503401781e603c44e280f5077e005c07689c6802f005c07880f5077e03cc020801d003600644e288790f6626ec4de83590ca6076c02e85eb134a01e431f849f1392154404c86c517aa2624070863511b200fc4b380db0402083c1da83ad006502660ec89f30c6600044c38966802f03c407a83bf01e6007400d89c510f21b0405e834513760d643298739074601b42f589a50de227cc00b843500020ed41d680cf13920fec04c40f5938a0c644e340f384b603c64e2802b001600144de893711e903b65248345063102fe05f8012811b21a41df808c81d72b9c0a240a7814e11d205fc0bf1372219c0fa40e184b6076c22c40298052271a03dc10700f5025604a89c4802f005c4dc40db81b604ea013c0271371021e04389b8807f00fc4dc40af815e26f2032c61d162500561a48015037d018e032806281b725bc05fc0bf001503263688250812f135404b40a9910e03240de80db0571027e04f80a881bf027c05440db87ba00541c2402d805a272a05dc0bb1395009601289ca80d7005403540d9802a05f206ac01501fd032600a81aa818f00541bd40c5802a064205cc7fd1395029600a8a02813b161c4e54099802a0d8a04bcaa31395022e00a8c0681072e4c4e54081802a206a004c009139501f600a854080cf25d44e5404f8636272a024c95f1395010e4be89ca806f1fe44e54033802a14fa017c18d140d00b600a8512804f2a940784015802a271a00bc3bf0a9d005601789c907f6270402489bb0ff2154c013800b00ce27143d980810dea096c4de89c30106029454586c113d211dc4a8875f0eca005418c88790196050c1a2885f005a2a4c09f84330472052c26684d104ee2ab410a868100760bc4047823306a6055200acc570182305c0248b59104e0ab4013801513821bd45ee81c90d3a048c0338cfb137a002c4e18a8b0d8227a45a189bb1426078c0578c1b1856064c4c5875512a21d943af89c50f6611dc3fc80a5010604dc12d80811b8a00bc4e4852907f637646a5856d0b8e1a64021842b0a9e032c6ba821119ce2c1c08689dd110e2f3408d89a1163224ec0de819b057206cc6f6803313a1005603389c5005e272402480c10aa6009c005849d0ade0054013800b1492013c01b40159386005404587f900ce27143d980491376005c00a808b0ff2009c0058067138a02940608553093a00bc4e483fb009226ec18c80cb010e08e42f382930dc1005e00b83d71755005e01789c90ade03042a98027001612743d983fb138201243fc80170472179c150809d08361b0422980b91215013e1d789bc802f26ec00589bd009e050200ac02f139215bc06081e9004e019c4e287b307f601244dd87f90aa6002c1a784a31386029414880150f66219c5248096802b026400b8011002a0a6c0aa807d0efe0c644aa409984b60f5409483450e2e0c6408e409787422552033c9c3005e272402489bb00ce0b3416889bd012e0c641a889330d95025e16189ba80cf00bc4e48775010600bc4e480970116107c0338049137626f402d82a90659022e02489bb0182009c005825b00a226f405e8a8a810700bc4e483fb13821fe441e808080cf01241f089ba80a31c0429e402f8106270401380510f761ef4286895104e6262c3a380c10016096c452830f138a03143df802f0d82150c4e1804913761fe42a989b30eca26f44ad805b08660264643808b015a2bfc27d856114de1b3c26e83a504720564033409987c60f6c42c408b937627144de805b190e0c9457f841f02a2072c2e64051804e020c4e086c10cb61b4c0ec402f9386009c4528083061e27144e086c10a86002c02489bb0ff2)) (q (ReplayFast.packedGroup 6 0x40078021000e17c400889c5002a0074379800b0ec6235c503401d937600d436540198012000400780170042001c00d85f10aa2060c0ab89c9159e00541d189ba800f005c00789c500120004011832f0032009402d89bb0ec62e9400389330c420052003c023001e27141978001002e006401280590d820044004801d003e001c2d087cb1391009600b800f10250086545800a803f12cc4e3800b04861ef4119817f052e0c241a983270ecd001e02e805900b6001c119401d938a0a3464d80dc80370c7411c401987c600b41dd4017937a13ec00789c509ea272444985071516002a00ac9190b422cb432d401180120304005808f03de096c4da400f801e002c54589bc801f1ecc00484d300062722000c00b001e000439c8a47138500064dd80c10012002c000825b137a270c5458871017a0142007c00900161bdc06080911351000600489c301be002c0488011008a096c1df804b13760d2400789c500361bdc00e8019073e007c00e801100320e7c4e180df0016011412d83bf009626ec00d86f7001e27141a487630de61bc400b8015130e000423984a90c6e122a00fc01701ce2e0428780748033002c008801d019e0d244e1804504b60efc02589bb00361bdc066800f138a271c06c89c912521bcc00c401d801600444e18091008a096c1df804b1376006c00789c5138e189406b888117ae1fdc05986648037002c4e1804504b600441df804b1376003c4e280910036002c4e18011148e138200dc625138e1ecc43385af0fee015200bc00b1386011412d8011077e012c00d89ba802b096c04881470c820884287891e801f00543de87bb001e03aa00ac00b1386004412d804507a60d2400589c3077e012c00b8a231392224c60180268023002c4e18011003e005400e87bb0f7a27ca00fcc03151626f200ec00b148e270a00ac0111386002c06f825b0012024402289c7137602840838a9d002a012400f86570fee1fec2398025003a09fc5738247004227145fe848707c626f41c08a0f10b500964dd80090016096c4e487ab137a271402d83e101f6263c4da402187c2288a00fc00b04b602444e18045138e26ec02488550f761ef457388590686271408380a1137a016c1c08951001d00464e1800b04b6024402289c71156224c44f89c9005209fc01288ab1126272401485fd048a271c44f827f1386002c12d80090ada02440228021003e10144e28011001215444de4011896600bc0508015009202541f0885b10aa030c008853c805f002c4e18893139222ac01485fd04b602440228763005e271c450402f912627244e38405138a0aa444f827f0bfa00242b6889d005d00964dd804906860092017c00b15ce1884017806f024a01fc5f68666805f271c073848710d223fc42a40298016037c12d80090ada02444e382430f7a05fc1f1801d1376101443e89c50552288c0268077084e022c407401d938e270c00580df04b61ef40bf83e304860024048804501422a7400a804910b621540f681470cae01c200dc9c70c06270c00a800b04b6024404680450042007c3b18627149a1bf463f85eb134a2b9c39988cf0c4e002c319887d15a5005e0058091138e0234010801f0ca600cc2a440158016011412d8043077e012a007c9bd00162a2c4e14003937a002c01f80030aa6270400583fb0d821e9c4e183bf001e27143d989bd002e26ec0658087028615b400a80c50b1201f401d85e7042a006c3608a36803703a4100844d126e275c1428046802f27043b180fd0ada01f2007c0031382154c1fd800f0ec603f42b6807c801f270c00187a71382002c1fd89bb001e26f41b08017107a057449b84170d1d005e1df89bb0196021c2c48238801f00944e14003938615b400182a90182002c1fd8073002e00a400786f703de07b43ca89c10966291c39c89bb07c2014402b89bd09ea120c44b400f8016003c01f89bc801f003c36089c0801f000c0188335003a006c06080a50cae00a415489c70016003c0638247091226f427a80531266270401787b3061e101425388a7137607fc0bf842b0fa6076406489f3046a2b9c243837f137a09cc05680d0805f0c743bf8322801f26f400182d1001e00c419a801d00360fec04080a5005e0aa44e384f500820bec3d981fe806303042a9802907f60204052802f0006179c0188151043e026c07784f5137900c61fd8081014a00bc11c85e705261b82017c0c100ed00a612d800a802f002c12d800300e6002c4e08a47002e02944db88f30f761ef44f9802593760b0c4de40178016270452386f70f2a0e6401d84ea8007270400589c319ce19bc4e287b319f6030460b8d75138e101452389bb16b2284c41382ad000620a44de8bdd125224b44918a8b0392376434e83191a9605fc3d388730bbe315c0ec8b43002e20ac0918755026218b45e0810d175e06044ee85e31342035457b8d531a6e03da001c0251386002c00189c50632271a001c031137a2f7462b80c1182e27144e3840516b2209c156800b1376284c36086f707322d0c071869d024602240f48c2b0f6633ec0148193000600bc32d4031951626f2012c9bd138a0fec4e1883d138e10144dd800b0d2601ec05289b7069e195c4e384051376002c0638557007600c44fb40039a96270c1fd883d1b8a315c2b68ce70a5237642e38025000601aa012cce70cde) (ReplayFast.packedGroup 4 0x138200244e389bd000e00044e180bf138a02ac4e0803d000a000405f89c51386001c0058403137a0b3c00984ef0fde26e4433885915a223044dd805b07c60c84616820911f600ac0018893098a0bd422a88e708be1562002c8d5146d00064de80011516270a000c9c31382000400289bb137a01844e28003001a24dc4e4400d937a22e454e8038800b001400089c0800b001c0028405138900164e089bd00c22a2c4e14003801e03040028003001a100c05389c2801f00044e04003800600044e04003937a270c00780c1000a00444dd88b9000500464e389c100c227140038404801f096c0024007938201b40004003880600dc4fa80a280030024003800100160304001800d1392096c0a98553137a270c545804510e21354274814f11d208e41498be700ca112418780e514222712003c9c3137a008448c8011001e271400480070f7e12cc32d85511391001e00789c50022005c0108001000e17c4005801b0032005400f89c902ba271c00e8009001e271400b80210002001c2f8801b002a007c4e4815d12321b0401186f1165a23e2011c6c10e7100764dd8035003a08cc37882a5165a2c9a00fc9c902ba1bcc00e83a31375007602d875112a1005600c80090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008001000008040000400000000000020009000000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008001000008040000400000000000020009000000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008001000008040000400000000000020009000000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 84, 87, 101, 154, 174, 183, 204, 219, 235, 250] 0x400080008001000008040000400000000000020009000000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
