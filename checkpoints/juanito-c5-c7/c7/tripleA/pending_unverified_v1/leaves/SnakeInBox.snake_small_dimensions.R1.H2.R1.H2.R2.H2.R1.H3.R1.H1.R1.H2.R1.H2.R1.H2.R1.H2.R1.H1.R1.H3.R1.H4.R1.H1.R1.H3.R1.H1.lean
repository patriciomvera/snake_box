import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f636c6989b)) (.fork (leaf 0xf61bc35863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d662ca)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1021f438841) (leaf 0x142854))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe1dbc24e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fa3c47686d)) (.fork (leaf 0xfe1e43b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x122814)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0d416825)) (.fork (leaf 0x1622444788d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf75e73cc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1c43782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11e88c)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1922a444885) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xee5d5254)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd95ab248)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1722a44c889)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfa1c43682d) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x10b133) (leaf 0xbbd702de)) (leaf 0x1c230450821))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x5a034)) (.fork (leaf 0x3105209411822042804) (leaf 0x1458da))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23bc768b1)) (.fork (leaf 0xf21dc3a859) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd4da2246)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x19a32c2684b)) (.fork (leaf 0x13a2644a885) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfc5f125c)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2394648a9)) (.fork (leaf 0x1e220438831) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x120810)) (leaf 0x1622a453829))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2744688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12c8a8)) (leaf 0x1aa31442845)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xdd5b3364)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb0559232)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c237c6b85f)) (.fork (leaf 0xe21b43582d) (leaf 0x10f617268))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb956b2d4)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc708c1)) (.fork (leaf 0x14624c42883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212423845) (leaf 0xe55c3250)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1131ed)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xd259d338)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a625c49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12e8ac)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1de39c718a7)) (.fork (leaf 0xe21bc34851) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc4581300)) (leaf 0x1ce2a453887))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a0940a805)) (.fork (leaf 0x110189) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf0dda256)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xdb5af35c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e23a4588a9)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x105603404)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe57523a)) (leaf 0x2c8550a614828c41022))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x70060)) (.fork (leaf 0x12e23c43883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xeb5cf252)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x124898)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d638c35863)) (.fork (leaf 0x16e2644b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xfedf625e)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63ac718ab)) (.fork (leaf 0xfa1e43a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x13225c0c817)) (.fork (leaf 0x19a2b446885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1021fc3e879) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11a884)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xd219424829) (leaf 0x10ae0e264)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c237c6d85f)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb7d68236)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x14621c42883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3b46686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd159b244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1a626c4a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf85e93d0)) (leaf 0x10d1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ea394718c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc357f2fc)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x5209404805)) (.fork (leaf 0x1922a448889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12b8a6)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x12581a)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c236450899)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 20 5 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1c2364688a1)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0xbd5732e4)) (leaf 0x1c62ac538a3))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x43)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe95cb252)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23b468871)) (.fork (leaf 0xf21d434859) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd5da4246)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1b634c2d853)) (.fork (leaf 0x13a25442815) (leaf 0x158900))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f82e)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x139842))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xca58d240)) (leaf 0x1d22c454829))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1a624c29813)) (.fork (leaf 0x19a2744888d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf45e1258)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023f47a87d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb255d2b8)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x109e0c264)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 5 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1c436865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x11c888)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4708c1)) (.fork (leaf 0x12a22442883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xe6dc6250)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x10a177) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x123896)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xa213424845)) (.fork (leaf 0x1a62cc49883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e21c437831) (leaf 0x11d633270))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc6d8630a)) (leaf 0x16e29c43827))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd212414809)) (.fork (leaf 0x15623c4688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf1ddc256)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1141fb)) (.fork (leaf 0xfe1dc3785f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xdc5b1360)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c2364688c9)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x107607262)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ca38c51863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11662526c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc057923a)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x7f07e)) (.fork (leaf 0x15226444887) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xecdd2254)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd85a9248)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x15229444885)) (.fork (leaf 0x16e2644b817) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x130830)) (leaf 0x1c234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fa3b47586d)) (.fork (leaf 0xfa1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcdd94242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x13a26c0e81b)) (.fork (leaf 0x11318d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1021fc38841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe0dba24c)) (leaf 0x1141b9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb4d622c2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x10be10266)) (leaf 0x3b03e06c8d61a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 26 2 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3846f8db)) (.fork (leaf 0xde1ac3182b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x11b886)) (leaf 0x1be27c4d88f))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe2dbe24e)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd0599244)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xe21a418829)) (.fork (leaf 0x1a22c44888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf7de83ce)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1da394718c5)) (.fork (leaf 0x1de1fc3786b) (leaf 0x13783e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xc257d23c)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x19222442809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xeedd63aa)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3f47d87b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10613f) (leaf 0xd9dac248)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1422744c895)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1035ff260)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1c237c688a1)) (.fork (leaf 0x1da1c43684d) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xbc5712e0)) (leaf 0x1c62ac528a3))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x5d03a)) (.fork (leaf 0x3105209411021441004) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1298a2)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e23b474871)) (.fork (leaf 0x1021e43a869) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd55a3246)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1aa2644a885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfcdf225c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a454869)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc958b240)) (leaf 0x1622a452829))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a24446885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12689c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb155b2b4)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1c237c6785f)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba56d2d8)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023f4788c1)) (.fork (leaf 0x14621441803) (leaf 0x144858))) (.fork (.fork (leaf 0xb214424845) (leaf 0xe5dc4386)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd2d9e33a)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x820fc1e83b)) (.fork (leaf 0x1a626c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1e21c437869) (leaf 0x138840))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc5d84306)) (leaf 0x16e29c51827))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xb21240c809)) (.fork (leaf 0x11e23445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf15db256)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10f1fb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xdbdb035e)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1822fc5c8b7)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x106605262)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ce39471863)) (.fork (leaf 0x1de1c43786b) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x15229451885))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf3)) (.fork (leaf 0x14e25c47887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a8a4)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1181f5)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd7da8248)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1021fc3886f)) (.fork (leaf 0x16e2644b887) (leaf 0x2bb))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xffdf825e)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xccd92242)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14226410819)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf5de4258)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1021fc3c871) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe05b924c)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb4561234)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x133836)) (leaf 0x1c236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1c43686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb85692d0)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x14622c42883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd1d9c336)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1021c420831)) (.fork (leaf 0x1a62cc4a893) (leaf 0x153876))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf8dea3d2)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x108a0f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc3d802fe)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5a09406805)) (.fork (leaf 0x1922a444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf05d9256)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1fe3ec758db)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdadae24a)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1722dc548a7)) (leaf 0x1b22e44c895)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x104e02262)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 76 [74, 92, 108] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1da1f43682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11d80a)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x64048)) (.fork (leaf 0x12e23c44887) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea5cd252)) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e234458871)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd65a5246)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca38c32863)) (.fork (leaf 0x114195) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xfddf425e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xcb58f240)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1322540c815)) (.fork (leaf 0x19a27446885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf4de2258)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x140850))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xdf5b724c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb355f2bc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10a60d264)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 10 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x116a2b)) (.fork (leaf 0xe21b43282d) (leaf 0x13583a))) (.fork (.fork (leaf 0x105133) (leaf 0xbb56f238)) (leaf 0x1c230450899))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x4e01c)) (.fork (leaf 0x18a2944a885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c738c)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x114a27)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe21a428849)) (.fork (leaf 0x13225449885) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c648a9)) (.fork (leaf 0xe21a428831) (leaf 0x11de34466))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x1d22a4538a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xba1340e80d)) (.fork (leaf 0x13a23445885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf25dd3b8)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023f47d8ed)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xdcdb2362)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x119802)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1328b4)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(inc h 3 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce38c51863)) (.fork (leaf 0x1de1c437867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc157b2f4)) (leaf 0x1ca2a452885))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15226444885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xed5d3254)) (leaf 0x2023045c841)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd8daa248)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13a25446885)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1015fb260)) (leaf 0x1e238468891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xfe1e43b867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xced96242)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf6de625a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1021f43c871) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12781e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10c611420)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xde1ac3184b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe210418829) (leaf 0x11b806)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1021e438841) (leaf 0x1428d4))) (.fork (.fork (leaf 0x107145) (leaf 0xe25bd24e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122894)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x15229c14827)) (.fork (leaf 0x1a22444788d) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf7de825a)) (leaf 0x1b63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1de1fc3886f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc1d7c23c)) (leaf 0x15229c51887))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15222442809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xee5d53a8)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd95ab354)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d232454889)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xd219431825) (leaf 0x102dfe260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023846f8d1)) (.fork (leaf 0xe21b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xbc571238)) (leaf 0x1c629c528a3))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x5b036)) (.fork (leaf 0x3105209411821441004) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x129822)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4748d1)) (.fork (leaf 0xf21dc34859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2342)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xe21b42884d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfc5f13e0)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x120890)) (leaf 0x1d22c4548a5))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf35df258)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12681c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb0d5a2b2)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a412)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfa1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb9d6c2d6)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023f4788e1)) (.fork (leaf 0x12621441803) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe5dc4250)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x105177) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e244)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfa5ed25c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0xe21bc34831) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xc4d82302)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11e21c07807)) (.fork (leaf 0x113189) (leaf 0x14b866))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf0dda3b2)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x10ea1b)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdbdb024a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17e2ec5b8b3)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x105e04262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 21 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x400708de1b836068060)) (.fork (leaf 0xe21bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbed7623a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x73)) (.fork (leaf 0x18e23c43883) (leaf 0x1478de))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x12a824)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd75a7248)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1021e438869)) (.fork (leaf 0x16e27c4c897) (leaf 0x2b9))) (.fork (.fork (leaf 0x10aa13) (leaf 0xff5f725e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3c4768eb)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x16e25c1b817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf55e33c4)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1021fc3e841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdfdb836e)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb3d60234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x10ae0e41a)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x12622c42883) (leaf 0x143856))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd1d9c244)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe21b41882d)) (.fork (leaf 0x1a625449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf8dea25a)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10716f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc3d8023c)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x11221404805)) (.fork (leaf 0x1922a44c889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xefdd8256)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x12589a)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1622b4548a5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1318b2)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 9 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1b42682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xbdd742e6)) (leaf 0x1c62cc538a3))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xc3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe9dcc252)) (leaf 0x1822fc5c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b458871)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12f8ae)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x420740c815)) (.fork (leaf 0x15a27446885) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf45e13c0)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x2023f47687d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdedb636a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb2d5e2ba)) (leaf 0x11519b)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x109e0c416)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c237c4f85f)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xbad6e238)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x42004)) (.fork (leaf 0x18a25442883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xe75c7250)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1131ef)) (.fork (leaf 0x10c177) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd3da0246)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x19231c24847)) (.fork (leaf 0x13a2644a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef3dc)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e22043886d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc758730c)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15626c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf1ddc3b6)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1161fb)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xdcdb224a)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023fc708df)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10760740c)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 3 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 2 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1d639c71863)) (.fork (leaf 0xe21bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xc0d7a2f2)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1922a444887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xecdd23a2)) (leaf 0x1822e450841)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9350)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19231444885)) (.fork (leaf 0x1ae2644b817) (leaf 0x63e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1308b0)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x124641274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x820f41081d)) (.fork (leaf 0x11e22c4380f) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x2022043f871) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe0dba372)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb55632c4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10c611266)) (leaf 0x1151d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 11 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1621c420831) (leaf 0xb7567236)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x12621c42883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae12423807) (leaf 0xe35bf24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ee1e43b867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd0d9a244)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a625c4a893) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf85e925a)) (leaf 0x3943a86d0ce19832c6108a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1da394718a5)) (.fork (leaf 0x1de1fc37867) (leaf 0x1378be))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc2d7e23c)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10a20c02803)) (.fork (leaf 0x15226448889) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12b826)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac356)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1722dc4c897)) (leaf 0x13225c4a819)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x103e00260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 2 1 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 20 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 76 [75, 74, 12] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023846c8d1)) (.fork (leaf 0x1da1c43682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xbcd722e2)) (leaf 0x1c62cc528a3))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x60040)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe8dca252)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1021e43a859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd55a3344)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1aa2744a885) (leaf 0x158880))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfcdf23e2)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc9d8c240)) (leaf 0x1622a444829))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2744888d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf3de03be)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xde5b524c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb1d5c2b6)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10960b414)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3846f89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11c808)) (leaf 0x1c23045089d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f4708c1)) (.fork (leaf 0x11a22442883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe65c5250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x108177) (leaf 0x12964b494))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x123816)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1021fc2083f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15587a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xfadee3da)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc6585308)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x13623c4688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf15db3b4)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3783f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdc5b124a)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3dc5f8b7)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1d639471863)) (.fork (leaf 0xfe1c437867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbfd7823a)) (leaf 0x15a2a452885))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7c078)) (.fork (leaf 0x15222443885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xec5d1254)) (leaf 0x1822e4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da834e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1021f43c875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1005f925e)) (leaf 0x1c234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ea1e43a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x10f18d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf5de43c6)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1021fc3c841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe05b9370)) (leaf 0x3703e05c8b61682a04c038))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x1338b6)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 13 6 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb8d6a2d2)) (leaf 0x1c23045089f))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023fc788e1)) (.fork (leaf 0x11621441803) (leaf 0x145683286))) (.fork (.fork (leaf 0x18e19c23807) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649490))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xd259d244)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a626c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf95eb3d4)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xe21bc36869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc458123c)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x9a11406805)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf05d93b0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1822e4588a9)) (leaf 0x1722644a819)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x105603262)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [51, 3, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 20 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 76 [74, 92, 12] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x400708de1b836050060)) (.fork (leaf 0xfe1c43786b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11d88a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x6604c)) (.fork (leaf 0x18e23c44887) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd65a5348)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c33863)) (.fork (leaf 0x117195) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcbd90240)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x13a2540e815)) (.fork (leaf 0x13a2344280d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf4de23c2)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b736c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x11a804)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d418)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1c43684d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10a133) (leaf 0xbbd70238)) (leaf 0x1c230450891))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x54028)) (.fork (leaf 0x18a25442805) (leaf 0x14585a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e23bc768d1)) (.fork (leaf 0xf21dc3a869) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd45a1340)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xf21a42c849)) (.fork (leaf 0x13a25449885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e21c434831) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc8589310)) (leaf 0x1d22c4548a7))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xda1341680d)) (.fork (leaf 0x19a23445885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12c828)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023f47d87d)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18210418821) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x119882)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x108609264)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 10 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1c43784f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11e80c)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19226444885) (leaf 0x148860))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xeddd4254)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd8daa352)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19a31446885)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x101dfc260)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xfe1e43b857) (leaf 0x124e42482))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c628c31823)) (.fork (leaf 0x12223c46889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf75e725a)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1021f43c841) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12789e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb65652c8)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10ce12266)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c540896f15053dae7b38f6b15213d9e7b38f5d14f53d9e7b38dcb14d53d9e7b18f6714b53db67af8f6c9ec73d7c7b18a489ebf3d7c7b08a349ebf3d7c7b48f5b143e288450b8a19141227d44f7894b13e13db67b68f631ece3dac7ae8dcb15c2371c5608adf15962b245248a5b14d629ec5488aab15162a345408a8314f229a452c8a47147e290408685f31239371e7b58f5f1ec23d8c7b38dcb1eba39dc6e38f65151e287c5548a35158629245528a5b151629ac53d4f6b9ed63d7453e4f6b9ed6372c5364f6b9ece3dac52e4f679ec63d9c5264f639ec63d8451b4f639ebe3d8c5124f5f9ed23d7c5054f6994063cc45024f659eca2ac27b6cf6d1eba372c7b58f671ec23d8c5628ac7156239dc5548dc7151e29f45368a5d149a28dc5118f65942e255c50c4dc795622a044b68a829cef2ac454b897115313db67b68f671ed63d746e58f611ebe2ab45578a97153239dc51b8a4d14ba29b453e8a8f15222a0453d8a6b14b6292451a8dc71416287c0628a169b8f280c6e38a049cef3d8c7af8a23144a28645058e7714093db67b68f5d1b963dac7b38f611ec63d7c7ad8a93152a2a0453e8a6d14ba292c5268a3f146e288c5128a17141a00644f789f49ecf3d847b38a389ec328b47998a2e9edb3d747b68a7e9ebb29c479e8a729edb372c7b68a6e9b97298479a8a629edb3dac7b68a5e9ed73dac7b38a4f14a228fc51c8a2d1b9628ba7b6cf6d1ed6294a7b6cf6d1eba28f27b6cf6d1ec228aa7b6cf6d1eca28527b6cf6d1ed228027b6cdb91b6e27b27b5cf5d1ece28ea7aecf611eba28a27b0cf651ec2284a7b2cf691eca27fa7b4cdb71b6a27aa7b3cf5d1ec6289a7aecf611eba28427b0cf651ec227f27b2cdb51b6627a27b1cf5d1ebe283a7aecf611eba27ea7b0cdb31b62279a7afcf5d1eb627e27aecdb11b5e27927adcdaf1b5a278a7accd851266360a7a6cf4d18e93d5e7a68c729eab3d346384f539e9a31ba7a8cf4d18d93d3e6358f4d925231a27a5c0091362002a7a4c009135e002a7a3c009135a002a7a2c0051352001a7a1c005134e001a7a0c005134a001a79fc00912fe002a79ec00512d2001a79dc00112ce000a79cc00112ca000a79bc00112c6000a79ac00112c2000a799c00112b6000a798c00112a6000a797c93512562512796c9331252250a795c92b126a2502794c929126624fa793c87100153c96437800a9e4721b40054f2190d6002a78fc86900153c76433800a9e37215c0054f1990aa002a78bc85300153c56428800a9e27213c0054f11909a002a787c84b00153c36424800a9e17211c0054f09908a002a783c84300153c16420800a9e0720fc0054f01801620f40044eff801620ec0044efd801620e40044efb801620dc0044ef9801620d40044ef79002001a77ac7ff000d3bce3fe80069de31f8c0034eef8fc2001a776c7df000d3bae3ee80069dd31f6c0034ee78fb2001a772c7d5000d3b8e3e980069dc31f440034edf8f9e001a76ec7cd000d3b6e00387cb00093b6600387c900093b5e00387c700093b5600387c500093b4e00387c300093b4600387c100093b3e3d380029d9b1e940014ecb8f46000a764c7a100053b1e3cf80029d8b1e740014ec38f36000a760c6af00053afe35680029d7b18bc0054ebb8c5a002a75cc62b00153ade314800a9d6b189c0054eb38c4a002a758c62300153abe30480029d5b181c0014eab8c0a000a754c60300053a9e2cc80069d4b165c0034ea38b2a001a750c593000d3a7e2c880069d3b163c0034e9b8b1a001a74cc58b000d3a5e2c480069d2b161c0034e938b0a000a748c58300053a3e2c080029d1b15fc0014e8b800615f40004e89800615ec0004e878ab6000a742c55900053a0e2ab80029d0315540014e7f8a6a000a73ec533000539ee29880029cf314bc0014e778a5a000a73ac409001139ce20380089ce310140044e6f88060022736c401001139ae1ff80089cd30ff40044e6787b60022732c3d90011398e1eb80089cc30f540044e5f87a6002272ec3d10011396e1e780089cb30f340044e578796002272ac3c70011394e1e280089ca30f0c0044e4f87820022726c3bf0011392e00483bd0015392600483bb0015391e00483b90015391600483b70015390e00483b5001539061cc80049c7f0e5c0024e3d872a001271dc393000938e61c880049c6f0e3c0024e35871a0012719c38b000938c61c480049c5f0dcc0024e2d86e20012715c36f000938a61b680049c4f0dac0024e2586d20012711c367000938861b180049c3f0d840024e1d800a0d7c0034e1b800a0d740034e19800a0d6c0034e178692000270ac3470001384e1a280009c230d0c0004e0f86820002706c33f0001382e0f880009c1307bc0004e0783da0002702c1eb0001380e0a680089c03052c0044dff829200226fec147001137ee0a280089bf3050c0044df7828200226fac13f001137ce09e80089be304ac0004def825200026f6c127000137ae09280009bd3048c0004de7824200026f2c08b0009378e04480049bc3021c0024ddf810a00126eec0830009376e04080049bb301fc0024dd780fa00126eac0790001374e03b80009ba3000403a80029b9f01540004dcd80a600026e5c0510001372601880009b8f00bc0004dc5805a00026e1c02b0001370601480009b7f009c0004dbd804a) (ReplayFast.packedGroup 6 0x24da88bc11d12394456497911512621ed449682f3066e38cc19d51158f760d4449651138c2e2472888c2591245443e432910d895a24da885c9231bb6375c12c510984ee24927c6c15f1f19441e1d4893110561ec44975105923e05a40b6891b220714f433551018d861d3287fc939054e12047fe50fd8fda1f9c79550fb923a17f44de85faa1f307740f38df91cd63cb287bc113123943d621181dca1e7026c0478f289e033c0477c844321be24e2878cf7f0b96413407350ef854e0a6c1548939124a230c48450ed9272230c389890d121143ae18b892ca1d317f448e50e789fe0a4417150e5905624c2871c2571245438620f84251f25437e44a88971e5d43762ea85dd1279436e13f90d9853e0ba2818c6412061435e755880b127943562b085671279434e3da87b908c54346498882b13b620c2867c6bb0d8a433648f83f50345432e35a86c11279432648d856d0ea21482863c34f08c543160fe84210a02118a861c1a3123d4306847846aa17f05540b3908ea17b0a440fe842103b942ee1c2892ca0fb119c83e82070cd542e612a8922a16f246c4a7801f123542ae8558d0ea15342a46ab50b5a1563442859d0ab1a2542c68548d58a15f2474856c5e10bf542ae6858f431a1942a66a98f491aa9429e49182a704a9415633f9054a13f248c153909ea0db41b469150a5a0da3492851d06d1a4d42866b984431ae9427e2408254a13b41643648fa49c9f118c2338e4f211d426e1168920a13324742fb85fb1dca3a5c7955097924e14140fe82e8a12b07f4174509392420a5484350919e8e0f22847c437085e3cb2846c7130e95422e3858924a11309744915087924211c411650619272139483084371e59421624a821ca107178c0828924a103247430985faa0ff249c3088742a0fb11b44c28466a0f71eb44155079863624b283bc71b0e953ec649289230da63ec283ac64f0316248a799cf330022015a839cf4708520f22838c1e704d23eba837c92104123eba836cd1f1e8a3482835c6350ce941a630e86f50e85419e23b8920a0031a1c8005065854e0bb2831ce691ce20792830c4e51cda13a282fc91b013e05a400d505d910e23b282dc8111e5541660fd86cb123d415e4838938a0ab19ec7975053923e06840d18df320a33984796504f8ada1e4a826c0410a86246a825c91f20930fec823c04b034141164448425125d410e1ac8462a08339ac738846aa07f04dc30a891ca07b224c44b83f5207711ac4d18464a0733bbc81bce951e5540d67778f2aa067201479550318c9a3cba817c5bf0dd140b64608906a0570a6c15b8faca05307e4231502785ca265417150258a52246a811c931100a20ba810c7b91261407e1d4882b0f5a24ba80ec0990459406e1fa83f7123e152c3355019807a405e04f80e6a02b11c423b88f4a02718e43198f2ea02305c40ee500f8c2e247403580970225403625e88cf1271402e0f290098366401e0dd8f2ca00b01c4497500389d624e2800c689036e3cbc7a48f2c9fff08c44904ffd89d224e27fdc927026a1d0a7fcc743124d3fde18e892c9feb249c10182e89fe736ac6dd4f3b9e7633aa7f8cf3b19d13fbe79d8ce69fdb3cec6724f839f062eda7f5cf8317693fa67c18bb29fcf3e0c5d84fe59f062eba7f1cf8317593db67b68b449ee73dcc5974fe19ee62cb27efcf7316553f767b98b289fb73dcc5934f6f9ede2c227eccf6f160d3f5e7b78b049fab3dbc5814fd39ede2c027b5cf6b15ed3f467b58af49ecf3d9c56c4fcf9ece2b5a7b1cf6315453f367b18aa09f033e045434fcb9f022a127aecf5d14ed3f267ae8a749b97372c5334fc79b9629927afcf5f14ad3dee7bd8a449f8b3dec5214f619ec228ca7e1cf6114613da67b48a089f833da45034f5b9eb627da7dfcf5b13e93ef66d689e09f7724d44684fb9926a22ca7dbc92b0f0d3ed649984909f6724a41804fb19266086a7d7c23512413eb63a589269f57008c48d4fa984b6248a7d3c7b512613e960d3891e9f4718fc3248f2e9f43249c14682e69f3f02e404c837901d93e763388f9b8c8a194c7974f9990221f927cbc92d0f621efc4978f9585e60c5a7c9c8c311e13e4643f88811f1f05747c6c1f703b93e2e05a803901e13e266de893a9f0f10d421e8f2c9f0b248404c82309e77338479d8ce29f072ea479c8baa9b8f2f2410a8bca9ed73d9c56e8f6b1b8d3df605d80bd12463ca42e28f411e553d9e7b18f671ef93dae7b38f6b15553d8e7c08f6315113d9e7b18f6715193e065408a831eff027448e85a90142246a7becaa7157a2afc73b8aa09ec73d8c7ae8a789ec73d8c6e58a689ec73d7c7b18a589ebf3dec7af8a469ef728fc5208f7580e624742b7806f12353db67b98f6d16613dce5918f3f16493db67b68f6b1ece2c7c5868f791ee62b045548aab152e2a2c0618a809ee73dbc7b68f5f1ec6372c7b38f5d163e3de45908b091eee2bd456d8f73148e29647ba8a6914f22a327bccb0f161a25d45584f77961e2c34571897d15c93dd67af8f631b963d745878b0d15b62b745648acb157a2a9c7b98a4714b229a453c8a8915022a0c08385ed12393dce5658ac9161e2c3451f8a41021217bc48e4f6d9ede3db45854f6f95fa3cdc57f4f6d9eda3d9c7b58af915f62b8c5728f6f15162aac6e38adb1ee32b244bc8aca9b8f371c5604f6f95ca)) (q (ReplayFast.packedGroup 6 0x247295bc339125d4ad67a08364a5670cf449752b1822a2472957c82b12614ab600d891aa5571de449652a98ee624b2953c77712594a963b8892ca547247430b85fca003070c80052a183fa10740ee529f841e1b4c4914eb9924a3adc75c870ca53b24c47bc882aa5370a2c0b481dca53307840ee81bb03664a5e7288f2ca52b185c3a452938f2624ba948c7b5115d403688e900d12494a3e430885d1e5d4a3605580b91e514a2e7a087d69f2b24b41c0834f007e3e52944c29b054e4a1e49288c312714a167188e3922b14a0e49b89390902400c22984b2a5030a6c15389251f2624e293fc93709ee44662409218a46748cc88c527d923e0fd40d0527b9e920f727b4cf69143947768ee8bbca4f347745df5277a3ba2f0293acc0f182549ce6078c14a4e3303c608526f986e30ea936cc37187949ae61b8c38a3b7476c6255269a3b63132933d1db189147668ec8d04a4cb34a469551d7a3ae353a8ead1d51abd474e8e98d66a4c747745e15261a3ba2f1292fcc0f182d49766078c18a4b7303c60d5259986e30fa92bcc371881495661b8c42a4a7476c6275251a3b63142927d1d91a0d49368ec8d08a49734a469652499a5234ba923d1d71aa149168ea8d60a487474c6b45241a3ba2f1a91fd1db18a5473e8e78d9a9ee73dcc5a051cda39a362a8d7d1af1b2148f67b98b429edb3db45ae523b8d861b1423152399106401291bc15302ca3cb291ace2f1c4a03b2919c483126d48c60dc805d22d948be01f804f20d6246a916c445088e3cb2915cf7500e201a4497891b0ea21e4a914c88110fa40140ef5227910221f480281dca44b1434284893ca44701c421581dca443249405c8249243f452413b521da42e4634909521b827624c44ec90fd23f724c448591faa43312c449b52178fea24c290ac9211f0a026411c80ec9d63247c3368eb10cd5484e2558936a4231b24335520f82c6246a906c9211efe16848f5822ca4173dd403885f69e2b3c54797520981463ca2903cea51e55414e48f81a102ca414a902c29b05d1480e7a48f2ea403055c6ff82369bdf04bc0768def05d947fe8188674a3fb178484551fb900a20b2792cf251e5d47e649c84bb124947de74d908aa3eb248c36885b10de61ba28f9c13323e3026407351efa10e37dc7ff5103923e1bcc88151ed8bb2178479551e78422479a8f5c169123547a60b48920a3cf055c8a851e58a4a246a8f1c2a90e46248a8f0c93707f612aa8efc63b21353f4648588f09ed70c7c192893a9f7f38c471e811a9eb704dc30d891c9ef3185c30d82e29edf168c8b74f618f661ec48624f7b82023ca27bbd0310dd53d967b28ab89edb3db47b9cf731eee3d8c7c08f5d1b963d7c7bd8f611ed2287450b8f6f16362c347e680cb152d3dde7bb8f671ede2c6c7bc8ab89eef3dbc58e8fd916363ddc5784f659eca39dc7e68aba9ecb3d947b48a1d1ec23dec7af8dcb1eba3e0473b8a9c9ed33da47ad8fbd13be27747df89ef128e27c27b7cf6f1ed63f3c5658ac91fa22b8c4bc8ae4a3bb2ee482c8bbaa3b7476c49291dd124e311c1508c44a3b7476c49c8c470e4231128eecc47228231128edcc47227e31128eccd011e82340a8ebcd4b1e8e35328eacd5d231a356a8e9cd631e9635928e7cd971b32473c8e8c8cb1249473e6cc911d1b2d47366c3893720ce36228d7cd8d1b1e46bc88cd119127146be8d78936a397082411851c98b3a3caa8e3d08f2005458623181e508ce39440ab9160a38b196449e51c3830a05f449d51c198ee1d4c63c51bf9912322c3b68763127946f601e81a0a37702bc05a893aa373455488851b782d2077a8dac6e9124546ce7a28f2aa36312cc2409188a35f36342418d8ea35b368c6d251ab890212ca8d4c15d1241468623e91a0a34f09e449251a59bc63ca28d1c17902ea24ea8d0c4872309467e8a381a4a33b05ec0c38f2ca33707e40ae81e4a33305a403481e6a32f2ccc0b68b349cff39fc49e519588ce395c231519383ce257c0f25191968e193c5a4518f8c9624f28abd15703c946361fb8936a317148448d5189927244648c251879ec23dea8c2c9091271460e29e8520a30324841049130a2ff24840ae9150a2fb31dc3af8c78a2f732246458305061624ea8b3c2091f5d45a68b49166a2f3389c8885177924a084c07b827aa2eb24948a48f29042609ca8b9c1d7039e119a8b8c91d21ee045c0539148a2df16c42db8f2aa2db077c4c581e6a2d73dd40389166a0b307fc82c8926a2d324bc4df8798a2cf1e544975165920a24e289ec0a5123545068a0913ca2c7119c2318e6d22c3395c796515f88ee11c4479515d926224648adc7b5105545664978339129e0cf28abc94d03c14556389871b124a0824491515392461bac4e386e2a2a308cc490514f92621ea48a6c8131059452e49080911ffd406e1f9901b1259452607b80fd1e51451e0c081771e59451624084aca28724841048232a2830adc38a8924a27f0abc15f8927227b1c74491513b80e2044a89cc7eb0fe23caa89bc91510fe23b289ac10321063ca2899c931105a3b9c4155131850605747d7512f8e261d22896c925050e09da895c91d022a25ac08b5129923614ac4dd8522a233446445d8922a24f065c0cd83c8a24b0cdc497512383223cb2890c37f1e51447e02c893aa23b23142658938a237120449b51198916) (ReplayFast.packedGroup 6 0x494c85ad0b5216641b4925d24b2493492485490b1a1623f748ea8f6523a5481690289269ed33da47af4fcd9ed23f327b1cf691ec5372e7b48dcaa4c33da49304fc79ed23f1a920cf692481494e7b49252a16b3da485a50b39ed242ca836cf6920d9492e7b4924aa4933da492450a99ed242a2858cf6921613f767b48fdca3ab3da48ea51d39ed2474a8c3cf69230d490e7b492429ecb3da47b253738e5222d29b8c81d0ff54dbe40e85eaa6db227444d536b913a1a329b4c89d0aa54d9e44e8578a6cb2274448536391ae23529b0c8d70aed4d7e163849aa6bb0ecc060535b889a06529acc44d08954d5e2268302a6ab12542494f6791a61e227b1cf631ecd372e7b18ad29f9b3f346e55187a30e2b3a921d243159d3d7e7af8ace9b973d7c56a4f659ebe3d928e7d1cf1b3d46be6bd91ae9f9735e47e55247a48e35c2926d24d1b953e067c08dcaa6a7493469d4f3b99963cea7f1cccb1fc54d466648fe2a69f327c659534d993a32ca92acc9f19693d367a68c86a4b7496c92a5251a4a24952935d25b24d54d2e928926aa6932f645f84fbd97b62fca922cbd917e53e0e5c78f82a14b2e3c8524f6d9eda2dda7eccf6d16e93f3e7e78fd89ecf3d9c9225187a30e2ad27afcf5f1569490e7af92429f8736846d24fc193de3f027e2c9f11f813d664f78f589ebb27c47ac51d7a3ae35ba927d24f1eb9372e9278d3c9f93493c69b51d9a3b234d27aed1d91a713d7e7af8a9c9ec73d7c7b151879ebe461a8e7cd95239d46be6c091ae9f9735fc8d752479a8a491a926ccf924993e0667b924c9e77337c79d4fe399ba3cea7f8ccdb1fe149e666c8ff09fdf335c7f7527799aa3fba7f6ccd31fd9498e6688feca4c349846474fc79f8e31fa930cfc718f53d366338f4c9eaf31947ab4f5198c63d5a7aacc611ea93d4e62f8f52a48349047a84f4f98b63d427e3cfc71e9d49067e38c5ca4ab30d492a526b9866495292bcc3124ad476e6179256a4b330b492c526998564962936cc2924d949be613926ca4a7494c9375267984649ba7e3cfc724cd494e7e38c24a4b7303492d52519816496a92ecc0924b948fe603925ca4bf301492f50ab9806497a939cc0124e549d65ff9272a16b42d493a527197f649d27e3cfc724e142d65fe8fc79f8e2f7a859cbe31f8f3f1c5e6506d9f8e2f427c1cba51f0542965d38f829fd72e8c7f550a397423faa7f4cb9f1fd149965ce8fe89fcf2e6c7f34fe597323f9a925d24b1fc947765ca8fe49f8f3f1c8ee524b972e3f1e7e38b7ca4932e047e3cfc716c542a65b38fc79f8e2d2a858cb4f1f8f3f1c59b4fdd9f8e2cea7f0cb191fc13f7e58b8fdea3ab47547ee4fdb96263f727e3cfc71fb547567e38b149fb32bcc7ec524595e23f627ebcaef1fad3f565768fd6a3a7474c7ea4fd395d23f527e3cfc71fa5474e5758fc79f8e2b327b2cfc715a13d8e7b18f649f9b3f347b24fc79f8e2aca921cab71f8f3f1c54d51879f8e2a7a7b4cf69230d3fce6d38ff2a39b36a47f94fc193ba3f027acc9df1f8146be8d78f592399491e9239242a3af475c8e95247a48e49128ebd1d723a9491e92390b0a3af475c85452479a92491a8ebcd4723ad49369269248a49f493c92551d9a3b24992926d24d2145493e92790a4a3b34764836524da49a3472927d24f1a3547668ec8d18a49b4934859524fa49e42d28ecd1d92155493667f924ca49f33f492751d999f647627a7cc591e9d495692a923ea4af495c9285259a4b2494a936d26d24d149be93791daa4cf499c610926aa4e32fe49384f839f0649027f5cfeb24c13fa67f492629fcf3f9c93b4fe59fca49e28eed1dd17263f8a7edcb111fb53f4e5738fd29ebf3d7c7c04fc79f8e3f2a7afcf5f1eb93f1e7e38fc89ebf3d7c6e54fc79f8e29547e28a1b1f853f067e08fbd13e5474688e91d0a68f485c496534586fe248c94683791e5208342519110a687152c2a68f7f01cd46c68d88936a44308fc910522f809648ba84bc917212d481613e9204a44f21fc91351279e8e449a882c15d220944c68988920a1cf439c49350dba1b6249a834d069124d4d067ba85749f2f1ed47cb533f9efe16aa7cccf431f31403e310900ea67b12ac49b4fbf9f7e247299dc74b124d42de85b8faaa6733d141cd53379e7a023299acf3100654cce7a5840aa66309ec492532f84ea2492996cf3f029d4cae1388924a653139449c53278e1e2492992c749124d3ce679c86b0a6471d1c49353218e8a249a79bcf370c154c7e3838924a63b1c24492531b863224b298cc4ab126d4c5e4818938a62b17f448e53138042246a988c01d12354c3e0d2891ea61b068448f530b8dca248a984c70d12494c1e3718922a60b1bb449153038dd6248a980c6e712454bfe2fc891ca5fb20c449852fb905a24c297cc83312614bde41789309f6b48cc7da52f58f2e24ba979cf3f0c613df60568f7ca5e33d2442c52ef8eea24b2976cf4306e94bae2738938a5d309cc49252e789da24e2972c77b12594b8e11789209e6b3cd403d52e185ca249a96fc2eb124d4b761748926a5b719cc48f52d9895e24da96bc4b3126d4b561718926a5a70b9c49352d18cda247a967c675123d4b36335891ea59719bc48f52c98bf62472963c5f712394b162ff891ca58714ac48d52c18a4e246a95fc11712394af6338891ea577046448e52b98236))) (q (q (ReplayFast.packedGroup 6 0x24c2a65cc770eb231e2a24d44929921d54a6554cda636266483c535b9f6a064c9ad8496a99724c487e928b29913ece497891b0ebe3ecaa64c931206643f497c54c7997232dc1958321127553161f38f2ca98724840ae909aa927012ca494f13a2ca3c4c82b50f3820243caa60c489222152fe42d885f1e5d52f65a48f9b168d52ee493850303fa4b52a5cd031124552de4e192cea96b4634a5554b38b7e3df2a58cf590a2a3f02a57d149294152b604c8fff0266520ca469491294d485648f909b27e604cc0739213242a41348c689232957247c95e89cd2599527e49381fd293d395e72b94a99ce23cb2a53d0f712f2047aa52c97921ee378ca4854a3a922047aa50d11712ba4aeaa4fc927026624dc28192d4a93b247c96792cd10be40c2a4dd2cf13a24b2aa4cc05d01f6445aa4bc381125950ce49c88a10d9a1ae48b291851026205c36d88b728663cbaa4ac541209a24b4a49c38101cd52461cf83a51e51523e46388bf285d523694482a9286d3c5675c8f149cab249c0fe850325a9508e02494229c2b24b41a684692856385472a8ff6a9173dd496352f399720ca465b50d7a51a03b2a05ceeb1dda24742ee85d5123e4bc4797863528164af429b90d71e721bec97985170a324b1aa44ca970b7e2a62a3ecbe528f9521e491928d2222123c794547b8bca51eaa42cbd517d1510649787ad2881520e106914aa05f40bc491548180d24a6aa3fcf9b1e96448aa3ed27524de3d4aa1ed43d142d500e4938203280551ee89a85db1e863caaa3cc3f9218d51de0b191bca8eb1d5494554739d4640caa38c06100ce24ea79ac353008e3cd2a37c05f00ca24eaa36c8c311e951ae69888191a65512636a9448a8d318dc9ff91dea8cf02f47945465881e3cb2a31c91d1efe027c963856b1235518682a86cf2611517e8199056a8bb44d4997545ba26a4422a2cc92725be26349695457924e04cc7d0898d25bd515643b88851e5d514e8f18938a36717148d98f28a887196ca2154459b963f547ef8b3d2889514601b80e91b8a3e92a27ccb9064e32daa26c7592549512e2a0892ca893144497954478b3e169c795540b923e18d475b86850d06502c95e5017923e5084968891b209a405a9a9cc971956331c93c8cf526a6491c6a18fc919e649dc6608cc3197232dc653832719223ca4645830d191140d677a9034a743012c9d0930ca88b2d447ed8b491fa61b7454c8f68a887195479754418ea24a4a842d085058950fe87d92c912363dd47c6543da09a2862a1dcf29251a08348885439918623caa1bc20f0412422a7b5c0b5015e3dac946522d9aea48b46b95435882e3cb2a19d22525e540be36b902ea8634a24479542f92720a7c492542d9eea15b487a892ea85710e42188f2ca85303b44aa80eea84f027c0b48faea84b47b44928f2b0412176c8845423807224eaa10c91f25b626e4968541f923600fc179806d20bd50764928211283706cc8d3541990e621ec8185417884624baa0ac91b123a4b142ae856512794b1648d891d0b3e4b1475192c29d434c2c7509302a82724742cf855d2589504696f899725a9503e0e291a6a80b5014493540d924a24848a891a702ae05ac803540b8a6e24f2a04cc7705ea31e2a03cb7b037a2de2a02c1fd280713e496e540185e601b495653fd9d364ff29ffc09f1235463e323918ea7fb3a548da53fb923a452495d53f98e26455449282b71f514fde1789090a7eb1a243438f2ea7e705b449053f186aa43929f7c2ef25694fb61f0834f08d14fae498903325ed4fa648e856b27cf168496353e592621eac95753e3926240cc97b53e1927244fc99453df85be3fe29eec0d921354f6e50b804d14314f666ba8f871ae54f1e65c8cb7278e1dfc49e53d79692060c5a353d592363dd4038918b0ebe24ba819c80d2065448e83a9122a7a73cfc86f53d181b23eba9e6c157279a4f3e72e8f2ca79b055c8288fa8a797033c88853c9959603fc56453c799721e1465b53c599160c2464453c3a22239948444eb39e3a40c275aceb51d664c2281ace9d20694f0648d91e5137e4b0a9dfd03125a14ef6492929f26114eee7d7930f277337ec828538b9eea4e2a9dbc3df1e594ed6496853f0ea24a929d9c20b1f5d4ec61059150a39316948e453af87be0fac79653ad890a44329d5cd7521be35ca9d2cf7500e201a49d253a9a28e248a9d3c15d03b94e968c58751125d4e8e7179088a7430fc41f48f2ca73f247c0fc81e527124c3a8e1c4d509ae44428d1d1a323863cb29cece6d08d54e6e0fb82eca73324948009308a72b32e43c18cb6a6a3326c64b935127294e5e8a49330a72b32bc6558cc5198249e493b8cf519e64d4c7e48d43248d47e6388871b23f14e1e9c3891ea727157c49e539183563cb29c7c939271b1c4c492538b8d4a07729c4cdf91e5a0f8c730846aa70f451c987509da0b2247c84e8959261d4e162449218a707247c025938187f24c329bfc937246a4df61bc92d8a6f7249c28092d4a6f30e0c49b5377a1a64dd61ac892c9ebf24bc3d99292a3a7410420881e4a3ab15a449e4fdd994a32fa854cca5197541b663e8c8c9e9f31f46495253a4a63d3a933d2671e9d49ce5f09272a4e32f84938524ba4962f3a8eed1dd179d42ce5b28b7ea4832d945c24fc796722d327edcb3916a53f4e7e98fdaa4c349847e3924124a7) (ReplayFast.packedGroup 6 0xb5c6e394dd0f6a1eb43dc940b125d5376957838726320f7c1f5929908223cb26e3c1b302ae079aa8fc93125f6276497b540b8846434c8ca9298a5e324e4239908f25e1380e108815b1f5d52de48f94b725b54bc6801849f08d9478e49c84810416471a7d1c88510ee3e8c86a86430ca25152a91c9372a46527ca80951923c6425290dd00308a644328f1c921124e0b4443f888b123e221443b8887125e140c498813b23c6276481087a90f6e434c97b8467231a0fac1f9921b12720a7c153908f088624944918f3f206251549788e0321f6502ca194e03a31a518c48f891b02b63ebc70190b7209a1a9c95e52f1923a1acc34e92c7259248f485790dd0a761da497792f11dc622f4795521b901a50cc48d9463243605a484d521b910e24bc4459067287224940b4806d284e09840f451e3923a24c409d92af25f644cc3f691e312720a7c89f892523da4b2498a8695263a4c9c7798e9b21f9478e09d891d255e0e1c97d9463110a21dc281914f23c6537c90d923d0d2a1a8c34e951f243248cc48f8fff0476248c81894b50dae413498385bf01d5547e8f1891f20ce457ca1888fb11fa248c8188f3921aa14ec2de92bd260e1b54947523da58e3a5c9645433923a15ac87d92c71dea511aa91d519293e540449b9095124e0b4409d8b5f123e548c4409433123648f44905433926224743da92af0fda21f4497913325f6220487d8ef523da511c492920b053e0a6c15081e103ba50cc4915523924e0b4409d90452a46246c490923d92624a6ca898f75125e1eb495792fb20474b1c9648e971dea43f2a91d523124148068ca846707d652a2a91d1571942411449382d705a22474498813b2a460e1c06b92af25ee4084869846709520fac87d943d127210bc847920122c150f677a902108ce465449887ad125e2034a23920b213607840ab94a8aa47411448e8931124e43eca91892f287a24e414f89250bc2176487e92af2042434c23383eb085e423c8b081571bfe07749058f7f1f5d50f64939045123a548c497951321f634542a0943d2046249491e84df2431408e48e9523125e408c8fd94db2a3e4b1c9f9942ca04724c44ec902121a64bdc8119195101a4a648cbd447241548f68f190451262230ca1c8f072a1a4084869921908ce0fac9e99188a87b249c822891d2a4624bca898ccf17222b8ca1e8f63161e3f8491e8fd9232e2cfc5ad8b711f061504a6591cd18ae419c23a847322be50e4a188f1f124a307c4918bf5053e371ca03919129ba3f0c5c58b551faa428c5b68fdf17ae2e1c59e8fbd24ca2d449a58bd516d23d345f78b83247e3f948ed8bd31ea22fac64290ab269e49a47aa8c83193632bc7f18bdd17ca49d49378f5319024d4c9f98f0b0c6a480c8055523a1f624c43d692fb22663bd4a81551f92624abc8fd90fd24264b141ef8f7525314d4e6be891d12624d4c4ec902121a64bdc8119195101a4a64a238f75258a462c3aa8f2aa6a724c4a359505123a34fc6ce92af23f643f46c98f3d258a4d4c8e7551380da4a6a9a9cd6b1eea50b40f0815703764f6479693531f9554664939501126e5464a899095125a0b5ca8f5521a36a2734983551f91da419c1c083f32631547673493ceaa2724b4443887f0a06222c49783f3069e07f42315519924e546449b892d0702140c1f99512aa37118c232841d08224f3aa8cc9372a324252803c9231cde3dac796820b222150ee49183af075a50eaa8cc92d126e527ca80915710fa24bc4939519127213dc440838105a20fcc1a7910d09b611baa8cc937293e5404a8c9094a75b0f949d653b182ae4ec2a8cc92d22ae249c09d82d105ae2484496887d125e22041c0891d124e507c87d9519124a22a48fd93f707e622a41a7910d226611bca238e5d2416402c0f08157200d54668f188c3287254348af889f2432137c8c4551787ca542623e910ca12b249c2819094a2af249c28181fd25ba455ca848938a2af24840fe9045027624741f9850308c60d648fd91332a2224bca81891b22ae4abc94d94271eea0984964950f1249506e4928219283554561f283ed286a4a62a86d2af22665432a89c8ed20ce484aa88c34f0846118aa87d4392a1b3b748f6550b90e621d443c892f218f0fcc8635509870241141f9846b09b64432a81c91d0ada540a78ad28905363c52a83d18d24255416677902119d9540ea2392c69f2b24b41f98f94a7a74f4c7c35501a97624daa7fcca719794fde21493f6a9bf537c49854fd9916266c64454fb98ee0bfc63c54f9813e53de0b4909aa7ff41342a093ff01cd53d614d92d2a9e72f2494f8bcaa9bb372c5658ac90bca5372a78cacb0bc62b22a77cb4928fe2d1aa76cb7b20022de2a75d18d242543be6988d331d730ebc1d68f28a96b426c98c93f329693c5678a8eb921de3c6479754e9a51208e48af8ffea7ef0fb4239816b27ed539e54b80bb153150ce0de81b3037650caa72c5bd260d538e94c84171e5a06cc0ac81e6a9bb2ac47e694dd152d538665c89a1196d537e40b860d25f5512681992faa867247c9f9941912621ed4431887310f624e42a094ab259650cc49088e1118205ac7968f4928923cbaa6ecab11f9a372c54c8ac9210652caa6dc59f0b4e5322a6cc1b900c20782a6bcf590a263f02a6ac92703ee140c96a54d39242058c84d54d1925e15c4a2054cfa882)) (q (ReplayFast.packedGroup 6 0xde47d780ef1262377ca48900eaa5f221443b952f297152b648f8099051a1bbc4918f9f2512457c84d81d9295953a649b891f2a42026414694e909fe11c421682ed2902246ca4a92152a4e1b24a9992cd29d7218ca4b94eaaa674fcc84d552d90e6489c9f9952caa4f5484a74842d051a24dc27f82ed242a026448f948112365254a9395331e064b3439f8f47085a24dc23884ff051a48e444190bd03c224bc0ab83a9291a134c9098e75276d54cea9094e9085a0a3449b84ff05da4854a40891b28a611c404c88e52a664634231846b24264b5ca9195190702136c8c4873f124624b486f8938aa670a3404c891f126e53a4a939521085a13fc17692152902246ca4a84712a664b34759873f070e0e04911892caa4f4fcc8435223926211c49579021203e1eb486984d3125e0fac8b1815724453ace4729453126e13fc07692191d66092c14f89232a4e40c2a46c38707024abc49689312042407ca464eb381da486412591891d66248a90ac93708e213fc04c828d0e761ce4843921502ae05ac1c38381255e24b4498915d203e1ee4a46d16309a553a649b891f2a42026414694e9291a0bb4a9a86c9110221ec439922729024fcc48d94952a5b5274967952d124554d6146952129d252341768937123e0264213948112365254a9a8f471e063c1c7858f092472220c47992cd03ba078449791d10e7e055c70391a1118624e4156908f08ce11ac1a5834f06a60d541ef92a51e5a0e1c0df80ed1f12039a8d0c2ed124a098413291a1074a047a8d0c2ed1c0e24dc492829d03763cb48ca83df0696548c8d05535884e520448d828d2a4253a4a4682ed28a624dc48f80992a6a4634231846b1c163844a8c89231ba6484c96b937f0702548c91984db1cba3ed4496873f1272125c9ac90df230a112478f91d320624fcca5b50df923e3c7486f90311bdd374e14680992a4253a4a46918d2a32248c2139481123624dc48f915f1e3e40c46e983812a4624b439f928f1bdf18d4a5b4dd3a3a224dc23a8e11051a0bb4705809901da039c8868dbd1ba637bc26d893b1272017446181dd044a468649280ed01ce44346de8dd3246a24ec8a481b925d154661769453126e4194944893922be4b5c11d9189046e05ac9e95535884e520448d828d29d252341769453126e247c04c953512465464a9990311e963c7443a8f1f125e01c40ee815702d63cb41ef91a125ad54ce48f94952a6554664918099123e5254213915f08e63c7c81892cb27e618d40ee81e52a323ebc79780711bfe249494f8f49125e230c4649001264e4c0c9828f2d12723c5c45e8e9d2082393c79583f30eb624b481092a6aa6b247ca4a945305364a248af943d26123c8c78a9533a59654c69f9909aa87b083c7ff548d8a0624daa74c937123e548404c828d0e761bbc4918f9f0a060bb483294e9251224e4a1480ed22be24b41c3837f1ffe426ca41951f255e45744988f29291a05a40b587ad0202246c213892f287a5282a97d45310ee3c52a96d45310e63c52a95c1571f5d549e4728f2310ea4c7449783a92a4d514e89f9452aa5340c43679302aa430a34a5d8936aa1b50a4077892d209a1ed4952540b8a824a92a93c071294d537680f892ca2770ea489d5523870e51e2a8ccfaf04c20792a3cc93126ee4abaa1fc15b293f082c9715501924e54040fb8921126e527ca80943f28f2249ca8c88ed20ce04eca3194c2aa3324dc493850325a951e6a3c8920a98b0fbca62535b882e3ef60dd81e0a8f35404a1f949f126e52eca3c9094a99f10a487c5479924e24c44769067027607dc16b9479125a533c49c829f124a3ef43d6892f07ea108c86954cf923a3e4ca678924a8f3419c1fd8381242550d61f783e7286a455aa67c15d124e07dca619151013e098448d81e503ce257c497856d299d50fea80949f124e24dc0fb943f29aa221c43f8503111604ec49792dd126251e41fa892d08d6547c8698e0b255e44cc1c3902328664c64886906709b63974a188939229e205c490891b007a221c497891d28c651dc0b180eb216e3e8c0d48dc51c5e37f49ad543f9242249ca1f9519293e540449b909502ba04ec16b891d1262547c0fb83f5208a434c0ee929d1eea408aa1fd4bb126d455e1f783e720155466a80949f126e24b4a8c909512422474493812f02760e0402583fb03ee05740d4915710fa22047c8892f287e0794905941f1bf23dfc07594c31f5e377c1248dc522be09844918ef71f62511c10f8f430b8a4d7405f5519a97624daa80c937293e247ca8095192a46537484a892702762474498951f11e23bcc476906705a20b5c940892128c63ffc84d8df72a4e24e414f913f124a502c94f856b0ae6246c49781732a1a1ed43dc908f28cb119423383df28c954364918931123a4abca86838721fa4c5490c8e9524665482a93c927027624c4a8f88ed20ce2484a31909b101a50cc0b4891aa9bb5374490552589ee24e2a6ec9270276247ca6e893909ee23b48339095126223c447682d125020a7c89f892528163dd47de87b50f5a1ee4497842321ea119c901c16b26a7055c8474fbd923a543487d931529ef246c7bf94f6a817248ca8f8ef31262247496392c921323b94755950d206a17743808eed10161edc8c79306a9bb249c09d89312a3e3e4c4928805101a23b483390991eea4254498813b05a2) (ReplayFast.packedGroup 6 0x491ea9b9246a3af54dc8eb4fc9aa723f228ecd53923b1494ea6593db24a5492ea6593db249555e69ed8b3caaef4f6c59f4f739ee62d6aabacf7316b14dde9bb89209cd739acab9cdff1e5944f689e89209e2b514c8188f15124555c6497956f884601c40f090f502ae4802ab6c5e10bb224b487e882325524a94775875523d948069008462aad715042a2927caad30e0c9a3507ba0f624c2ab3c87f11020772ab2c477126d558e48f803d24f955867bf909aaabf247c3f39049125955760999462a09b4134026891ea05744fc49c871b0e26248c8158924a79f39b49e7555b93824ffaaacc00f1275555e1f99212aaab1bd43779219124602647c2824501d9554e49184851cc23ea2a05c92d0ea2502aaa8c91d23da4c52879c28d01324aea95fc91d257e43cca53554f92621eb497e5381923e010c9c04f8d80da3e32aa6c67d0cf224f274fc7810efa24f2961c91b100a20348e492c32316174c3ad8e9f206551364968541289941467389050aa97423c911531f924a4c744e9931eaa933dd42b981dcaa8f511c48d5545a9a2246aaa1c43707c611aa756c2f70ea624b29c8c1af27213bbe7778ead1e56200c49e53bd924e4b747d79453277938467088920aa8305440b08f2caa7f1d3c94550a9a9c242a2a9ecdf51e5954ee1fa8462a3bf24dc8f0837b23bd3f3e14789209ee323244784f6d9efe530a94fc215253e24927eccf731fb22d845af8f6d168e260c5a44f63a9963d8c5728ae31ee23f3aa70cccd29c2333aa9ccd152a7224b49bc8d16aa73345490b8d16aa6f35b48228d6a9ee73dcc9edcb3327e62cd2a65ca19299624b49ed891f0a9a285aa65ca19009e285a7b6cb591ed93f3e6e58fcea8135024a65892c9e3b3c748b24f17870244326f7c37f08ea49faa76d40729da24929acc5412315374e389874c9ed7267c96b548d841a5232803d0071ed6398485c4f899ffe529ca1b54e983fa53a28efc3771e5144f631b913d23bd468663b82f718f13c2e0b99090aa6b39bc7965189a062462290fd21f12493ace8478938a1bf394c7965189a8fe3ea29dbc227276d3aee75d92c0aa330e0498c53b788e608948e8906f1f5e249446191e2a91b02ac8885527a8a63e8290ac7110e993c0e49b918d10ba4cb6a4b9318a7a7377c79451c7a38e24e28fdcee120654dde052909aa5db0c4c976546f9bba4442a56c91b255b0bcc95653b382ae4eca7ced3f31f3952063c6878b2581548e9608e99231553a6a749523290252b2a96c9310c3a4abaa40c881051a4b54176828d10fe21eca5c9481123e246c37a853d0d9254b2a56d4ad2a4653a4146888b110e24bca37893725aa0bb49bb83f51d0324c430e8dcea6ef514c48f86f50d761d3430e8930a8df24dc49887f3218e24b2a56d523051a52b4176550b82ae52a68ca94a908cd4586233842f22c152b621394811236548ca74828d126252b449c893729761874a8592af1b9e46341f983eb125a4ed4810892f08ce01c4847815703b9542e3fb87f3125a0fcc911929d89b64432911c467133a11aa75ecebd278152b649884272a4653a4146893729761874a56847126aa488c86854ad884e52b4498861d28a6520448d828d253a248ca8592f721a2203440b880510264724a37891b0a7a02642e985b522de4ddc94590670e9a54cc74986b723164794740893ca6ef1d6c3aa892f125a0fcca88550b884e5204a56929d124624c430e94530fee1fbc3f99355125a11cc1f9950b08c611ac886951126ee138c919892f25f647ec441903322de4f4c75091b521da40c436b8099124a44c448f529d92621874a29891b051a0a6c944874d11e6457c9aa92f7101a205c402881323924a74a37c91f07ea373ea3c8462a53b246c29e86c70d6e0264a1e95332612422c2e98e87206a24f47708e7b23c94d563fb87f32632410e1f9892ca95b0a3437a86f1123e248c0ae83f505460a940ee930f08c611ac031805d02fe52b2911d223125a0fcc82155238a0624da8d8d31d1d4a4c22753cea31d4e422a9dac92d0f5a4ed27b3cf67111d382e79f8f2e9c234a7c7d75055a0aa2492a74d4e901320a3449b850305da384443f888b110a221c49783f508c611ac1aa834b06a6382c8d8952322be11d4239903d26aa0ab4217843709b6423c91b910d070e4a74a508dcf28de43dca48821701ea37848d1932ca8df017ca3791a31e05373e6e7938912763c0e01b81a8a6ab40f449882ed1272230c4608925053a45249aa929d294140f649b923506f244329aac923126e524c496838721fa03b4073910d1e7a16fc01b92351cba3ed405f935d0931548e49b83f512620bb42358e0b28a6548c96b921326fe3de472e84db1f6a0dfca509355229237b416282c0a3630bb4a29893720ca0a6c9448939124a457c8d8943d207a415682a93089c230a34a7489370a060bb404c815d244e109c8cd83f503ba381c820846308d6018c02e8e111e06249490a88c312720ab426d893b2a4e4b5a781ce07053a098449d82372a4f00dc23991a30351485649b915f213552e60ae9226a02f510c98154ad9c2224eaa91c93707ea484ca918462aa4339747d454e9851a24dca74850305da514c48f95210d7621fc43b888b110e24bca56874d2a5e405c8c68463201f0d3c49694b710ba404a80bc91f0d76026496d942125a2405c31d891b209a)))) (q (q (q (ReplayFast.packedGroup 6 0x55dc5aa8b73124a57745c590a526924d2c7a68b5f16da2e1c7f58bd717da48fc8ed8f51190a4d3c57186f315622474a7893db16d22e0c7f48bd517d242ac9348f551906326c6578fe32a0a34fc662927919ea1a6498486d90d9e2a64a2a8f692b923f4c64a8fc7195642cc6608fe724ee2f4c6798be5249a49d4923926f1a863d4c9278c8119e23244a7f9262a9ab0a9c49186f3053e2494a2982d105925354aad854d0a8212a41bf83791236027c7ff909b01de4a7c6ef815b26123ca47968681064613149994e1f926e576c39e95e112720a7c49083eb0a062374229908f05164b5409d955d02ae1a649de54d5a8a6081c164959729554a7694e846cab2f24949f986372b2e246c04f8e10abc3242c498500fa51a444284fce351c6243faaedc9212bb624e44858930abb724dcaed887f110e21dc442888b2b7a140c497909f1f36403caf08473211e3cfc94794d4abc324dcaed918d10fe140c4438877110a222cade92d7125e427c7cd900f09b65784498509f926e576c8c6887f110e21dc442888b2b7a140c497909f2062403c70f90bf211e11cc96b931909b64244785891b1e06080c0b281a91262245c06f92e09e07140c781828d28ae566e48b89309e07463498c956925ae48cc818891d0ad63c0c1c08f2f125a24c44e194b7122e566c10392e125ba04ec13e90fb258e4bf449285a7206a1b3c9805127840e4b82785c2fb1e1542469f9863721220bec48d50bf90fe21dc44588872b7a24dcaed8f3f251e53564978503125a07f48634e1f90fe21dc4458887125e56f449b85032bb6221484f9031201e4634240910d25ae11cc8478f3f251e0e04496500fa31a11ac23682070406403a84fd18d0a06248c84f8481054e443496b8fa91c3e389c239820d1e5257644858930abb721dc44295bd126e140c498890b1272576c8188f9b1246427c24082a71f5224846f7928d2bb23fd61f5847325ad576610589390902478c71d9060abb756f4498887f121624e449b8503122e221c44588dd125e576cae5820307ea54ecaa190c708d60d542178921246e57648478f3f28aa3fd414594d49feb24b41fa82031eb604cc7fa92a925fa42fc3b29433224e246c01e81a89feb24741fa85030fda56dc3f3848109b6248c7fa827d124a47b49648695263d42fe952944d05fe246aaecc3f50a0611ccad390912ad20bf495255db9262242c49c887f110e222cade89370a0624bc82695db04060fd4aa190c708d624b421785411236576485f90b7035237f479682fb224e2482aedc921126224dc48589392bb609f414f9096abb7576c43f888b110e24bcade89372bca150448d95df11ba579ca2982cb26124a7ca1355e79262578449b55e58a0624b47ca90c71236081ca1055e38f524bf2af0c28b212d3c5e1f98f16abbf1a4c34792daabbb2dec3408b78abb724c449b8503122e24840fe95daa90b476c92b8c1f215653cca4255c399ea49347e495c2ab93572464555db85164b52aecc09f1241575e48e861327d1449e48d90bf007a027c85b8dfd211e11cc89355d59c2e24eaae9c4751e515746794928521fe38fc71a9158ab9f168c79555cda1a224e2ae5d2d113964b2aa30d4611e5d56f643f888b123e56f4a9d8936ab931dac64455c7924610bcae3559984fa5662829d4331235571e84791472b63082c7d455bdab7a140c49b5409826653a2aded5bd124153eea7d9409123556f643f89312b7a242c49c888b2b62245c48f820308d6571c49b84db221a10bc82980df05165352ae3c91f05163fd2ae2c0951e51570e6a19246ab8309f449255b9ab7224c2adfc61725c156f6ade8920a8bf24e4461945ea37b42fc8de55bd923e080c49895bd1eb653a448e828b1ef156f6443892f069e24b41aa91332a3e56c448f82032b7a04cca748920ab7b247ca19891b28ee2482addc4d120ce23caadcd2af2b6a3d6c97055b7a42e4432907c91f009a14fc907927ca8070a9ca0155b59262185c95755b3961e3d6c58655b1923e0fd449b553b8406140ca9d55af92464c144eb9300a567456495b92b31eea462c3ac891aab5b0f7c24292d69e4b3c4c7929164ab231eb4ac855ab854e56a64858938ab4f0fd498c55a5910640c2ad1cd7d21423f2aad0cc8b0ece3222acfd123168d567696e897b25c1566e96792cb040e4634869559985360bb2acbc8ef0d264c22acad0312595564eab2847111d9564620f892eab1f3dfc9f9909aab171c44389958aab1b534c48d558b927249fc49150759246392c1058fa920ea451c96855898e221c4c49184811271561e843909b2aca23b2ac2c923126e1204abd92d708e6423aac1c41b07d6118aac0cf7f27e63ebaabfc5a1123955f67f083df07d63cb4847840f08cd55ee491820b1f5e37cc7d44fe188ca118c20d908e9f0743d40f08df52401542e0f0816b2a1551168228462a0a337e482854cba15e2474a2392c6a6a344fc1539324aa731aec1fa891ea0af230c82b4e6b83ce39ac0ee5377924205a49bb5537aa6e54e49a853dba7b6532ca22524faa72493a930d3db2996498285ad3db299642d2924d4cb27b64922858d3db299642c27eccfd91f0542967ec90a49ed3532c7b44fcda9963f328c3d4cb230d490ea6592429ecb532c7b24fdba7b63f6a7b1cf631fc1372ea658dca9f0354e47c0524daa7249327e3d3db1f8d) (ReplayFast.packedGroup 6 0x249a710c91d0c264b1a86fd565124140fe493861d20cf249c38893249f3347444794f1984fa50e44924eb1927244fc7fe559d924e1bc438d9324a0eb090497155b980da078aa3bd477123d401e5e4929f179552be48e8285295d389e0738e2701dd403e4918209201d4c469888462a06f3bc481b9304a62326d4234507d8902400aae5d5cb123d4ae695c891ca24f54e449b4f33994253f4836550599863fc49709504a7f70a149fd546f9bc651ba907c54b241d5416ad1950521e733ccae15339910e23c28fbce9723ed39be7368e6f2671427e7f895c319e64b8693b8fef29c232f295cd2b912ee43daa2bc9890d55432e2858507219545c648e828522e146c649288c3261155a649b9569263140a62119028a77b247430893e8a09f24bc3a8904eab4f569c49b4f6daaca3db26eecddd1e515146a28891e9e2f3c5c49b5557926e0e04aab555faabe24da778d3031de24c12824c91f0fda24b449b91a9209139e69528e7925c9470e0fb92d4a9e7399473090029c47247430b92c69c7741340744e25a632389496b4def9bde2482830d0611c76471aaecc9390902083410595d91e52388c8304def924624e46f794f3124624e424082a710fe140cade8887125e222c442887723864a3485c91111f36083410582091e5224947a18379277a248c24082a70a0646c48479461125a1504a2b918d2219515e31b92cb257a1ce4103869d28ae4b8409d94caa387248c49c8481054e21fc43b8885111656f4aed94f3238650ec31b8503213e38ec71e900321e63ccc8d8908f2bb2462479f91271e2e24b2893c9310a82547c94792bd0276185c8934f338a063fd28e1c92312720a9c28191c3124624e4240928d222208341058f2920c20de49dec3eb08e612d28e1c503124643fc8e8893909020a9c7fa90612bb23ea48888df3238543ce48e813321e5470e8af927f018e4b8aa79c923127212041538503110e24bc445891b1e16027ca79932920c243fc220843f0416056c8e18def1f5202bc05a928d1bfa37e49de8e41216e00ec49d805b1e6553ce48d94f3013e222c443892f1e16248c49c8481054e140c83e91e32006471c7d49111088210fc0ad81891bfa37e405790b7007624ec02d931105f24a348038e3d1e6541f604f8887125e3e544918481054e576c71d8def251a50ec888820d1e520de4076813b2a3d53ce43f888b124624e41538887125e246c78584810a06576cade888510ee53cc83e95b908da118c84782071f2a3cfc2a5928f20e956e64918939054e3c2c8d88481069e24b42a595b91e7e082c94791892b9556e62818923127212041538f0b238e47448af92d6a0fb21fc445892312720a9c443892f1e1646c424085032bb656f44428877231a0fcc1ef892d0a96572c7cd9189214e083410595d90412478c830908f1e5a24947158e731e523d0449887f320fa0d5422e92a92b723c6c48e8f2f2b3a1aec758507d9c5656f4443892f111621dc43f907d22b21a8c809949121023c6478d891d23da16ec7cc54f39236248c49c8481054e576c28195bd110e24bc44586f529e6419c93f92d72ad240fc86f820b287e444471080951c4e574286fc9231272120428192d724fe0a9c497891b1e16471c8308e3b268940fe1aa845d255e40fc97054f39116221c497891b1e16248c49c8481054e140caed94f308e2437c8e391d111e551861a783f308d9437e49c95bd123653cc49190df0dea222c15388870902140c1059461253a4432a30c92312720a9c48d8481041644442819461051655eaa30c4a9127208ac04a92dd08a61174a309329250a3ca2a79c92321be222c443892f1e1624e424082a70a06576c93f92d72ad20f7ca79820b287e444405280951c4e2474794909f277a45641aa845d2b7153ce4918939054e576c8e38f2d23a212dc47950df9116221c4978f0b1272120415385032bb611d405492d7287e0f7c8e38f2d23a212dc47951b192461204281820307ea571c23553bd9c7238fc87f555d95962b24a7891351249535679683df08fa4b5a841cacb21062b2294ec6f301a64442aedc9210516576aaf0d1d71aed576e49b95db0e7a578484a4e1f92363f1400a8f5caaf32a5c0568a989fbf3f7cabc546188fe38ac8868453265154261ef95089e170fac2398f0aa8af0a34a2b55e1926e21fc4438877110a222cade850311ba24bca2995e112720a9c14f892328c2387c42e918d2539387eaf08939126e21fc443888b0a0624bc70f94d5253b24b41a783812539535634c94d4ab6704cc09d92c8a9ab387ca6a8877110a2374a2995e112720a7c153892328c23d2449895bd2bb6248439e887f110e222c49b8503125e4c2494f95b302660b4409d955d123a431c23590d3277a3ffc21791b121bd56ce49b95db29aa1cf4a5d5461a8c22492a6ac28b1241387e490828b10fe221c497888b1c3e24dc28195bd11ce23ac46e95db1242578449c83f507d60f7c1f9892d29aa119c1a98355194224c4ad982a712460a7c49294f317ea36746c98ff3235a473c6be90a11f960ab415594530e7a315c96a9597026604ecaae891d297a32e497994c71e5a3cc48d886950d1e42bc964923d295643f42ea854925fa3b24aa651b1925a24c449291b1263a4ef42f0815b21fa246c97e85412ad952f64438ccf125e53ec60e8bdd10ee2214a5e95751ec6)) (q (ReplayFast.packedGroup 6 0x538465390f2a9f7401ca7d4f7b90fe244c4784f779eee248a6f0c9ab09dd55767b28f691f822b2c564955d1bc23dec48e534d9ec63dcc852966d2382401c9a48b8b21462f5c5f6926b1e9a4d345b08b5716da2e1c9328bd517d249748ed8f51190a32646578fe3123e3f6c5b48b831fca2f4c5f2925f24d23d546418c951956331c93c95c319e649dc6618ca7192232047a9926f29f749d49398bf523ba4f5c7e390b2a99b533449650a59ee64294a7d89251fb257745c854fb9ee6501c8524f739ec63dcc5aa94fb124655dc9eb8b5ea9f73d8c7b98b552aee46445b05007a00e24828e0d1c1125a53ec8be892ea14b2e2c852568fa42e4862897d12f124d5a360ee81e11bea52a2b45d3f32b7201b44c390109ec73d8c8d0cb0f287a2c328bed17d2342246aa00d40112355a2681092aead0f01b4b0b5505995632446638ca71e765412b42d5a3239d55d6492871f2ae95a0e7768f2aad03231c478567f923e191c35992ceacfb3f1400b8f5cacf734c482d8d32ab5356a44985595923e4a3caca54fd993632bc6588ca129fa3252b3ccbe9215544e689c953f1e5559de49887f320f550be46488c1285d59d60ab816b1e5a423c1ef846aace73dfc84d517f924208248bf50f3998232f47f88fef21e559c620684191e594dd69ba891cacdf22c4476566d99de4084676517f850645fab35d23322193e767ce9088acd31eb44965667a88a23b290ac6bb2429599637794ab28424fcc31e90312136421c86f9654acc7437c23888ecacc307f4832565fa04254eab2ed3f3213554ae108952aa0af24e438f9056acb71b24b2cc6ef0e99542e145902103fa108ca859616a35f15b48d75657a466463496b565591da3c7c4795653924e4c9483387151f51393672d81dd1c9a43e29f7c47b27dd594648f81f7208d593e490809f29a559366489277195a3302b25d18d263159260fc842f08d553d6a7a8926a177485c85d5647922e23b2b22c9370702587ab21d5bd11d959069ba891cac7f4144801563d8f624abab1dc92703fa4dea844c9232112264c871555992363eac6e09558ac730d3449d5637a34e44248288ddd09dd58d6a89892e9bbb38f47158ddcac67564486953dfa87a41649ef56318e9a4c9482c82ecac5f0adc89f89230e4624e2b16d41d238d58ae01e80e6ac5304cc7fd502b85aa41648158facac4f50f416c9324aa434144a90557f9eea01c4abf92c6ac4b245c4785287890208249435623931e4b8aaa2c03d009655129bac573258d5516aa2892ca04340849ba562180e243d2b0fc93707f64432b0ec04b01d538a684791c71c524baab0dc7f7126147562b191d4a387470c4934fe19fc2423c4d1846aac33387470c904d1c4d585e0fe90f4ac2b4aac4e192e4ac2704cc96a56119262244c8ad560f8b6a16cc86a515ba2b624c28a3d147233a4c0ab06d0592a724c32b03cf752c0d582e48b8ff8a02f405c4915609a0b207dc7fc560782224b1ab02d00903cd580e9988e752211580627a8938abff469c7209330abfb1c6c4918937090a4b6472d93f8abf7328ca7e8ca0abf3218c49655edabda2492af7c39f074a57baafbd47f293557d682c86c30d92247c03893a6a0ab555c4964eff924a3bfc4639054abe707e40ae90f49dc33b8479555f19cca43e28b8c91d22e252441d28093295d47f649288c923f957be8a48f29124a03e4af6c8c30e26422aaf5d0590d7654e4a3b55e9925a0e0496c4f25a0663c92af3d11704de07826ebd009234d57963af891a9c77413471d95e51bae039aae2c0a92b89577e82c86c925a957968268e3b01ce38bc904531f88fe4862781c9270276470a72ad23506f248627add0592a9215b40b4891aa71f12e4261938ea12348948f251f39c7e4ada9f7c37d01460e8c9f751af885624ba713c0ef1c4e3772ac2c9b52b09561eac38920a3af475c8d74f739ee62dcaabbcf7316e13d8e7b19576a6b32a5c54c94e72966248a8c1c80b101e24f2a1ec135123a186409d8926a9c701b4a7153cd9ca64f32aa5c4f32a953c661478f18aaf755ec4905465ab065192a97d52f2b794fe638d93f8a7434e8448f509d8d92427283ed07d1271407680e89209feb3fd449b550989ea5422ab2d56528794ece9d98920a87f50fc4904e039c06248279ac2051e694ffe2a593fea7634ec449054638132518a8f3d1e71241525629e9494a2770a6489d5517aa2e24da9eac06927a9509ea138920a85b15aca16522990fe48a2785c41b1e15500ea018926a943528448e538ba7e64e2aa58d4b1123549369268936aa9707f4210954aa49b24bc7698ed1124e49349f9892102ba05a448f891b0ada511c3ad918b23064d642a1892d070247cc49890911eb63952848ced31da2540a85fc4bf09a5556e2448f28a6b33b4c768891b0ada511c9ac5183923615b48c1549ba936247a7b0c7ad125a0fcc7b054ffa3a223da8c1c75b230549364c08920a7b721f447655759186422aab6c7ad29913cce6538ca91e66328aaa6c7131d613b2643e87af209d41f615a907ca15f4bac4c992e69e63131c79654c7992a32446558ca7198e541282dc80920b54bce2b692c6a97b057c48d51c1a9f647044975047923e057482353fba7f62472acbcf7f0132388aa38d47103c557467ba806d2996246a91dc4632476574294ed0df099e474447a55d1840e) (ReplayFast.packedGroup 6 0x3dfc48f89372e6a248cb9b892105263db4b93815d1f5e4a7ca618473094a24c4b9292290e363eb4b999059208a457ca5c930f2d4a2304730818708d24c0c81b902111f63b7c97c5229926e13d449c5727ae7213d449c5737ae6e5cd449189d51242247c49b8f7f05260574a618f6d1f5e12942538473253e13d449c946d042644dcb28c91f03f2430c93e930f20ba011c4978071084607a40d681b904d24144234834b127604b4076811f01625242a36c92528da1a648d85737ae6a248c4ea8921123e24dc7bf829329861294b9b94932ca25c9c8235737923e248449b82931efe530c7b6815d1f5e5cdc49c97392792372c10894071b3a364c8e68fc3239e11cc2528b9115622f744968ca1245235f428181f927b23f2c62a89311a7e49dcb55930f28d624bc48d88f32d9a591c3d688831e3e230460f904529b65a945728f491cce3f547978c8923425c6ea58971b29f548a6496891f124224dcb9a892313aa0a4c7bf94c31eda5cdc49c973912625c9491490592972564ab9cd6cd12495cde27a8936a45324841498f7f02ba3ebc991971d287a5cccb89826924515cd648f89372e6a5cbc49c573589ea24dab99c9210526564ca6157319f3e52bab97c90d12423dfc149918129862494461915eae5b3f548d05727a0b25c9a972d2e513764aa2b95d44f2b853f5e7e68fd6ae534a7c8aa91b0ae4f50f4991572585c253a4b23572390fa591ab90d071222d3a5e74b8e9b264d5346497888729a15c7e65b95c2a6e74dcc2d7571d8bea4c8ab67d6cf1f8d5c6e8c38fd2ae332e0cb698be4a3672a5c54c80bd2365393648f815f007a5aac7268fa4ad57247c01e96aaae2f50f40999324ae2b0a4ca5c560587ce0fbcaa09604a6c71c947dd93630e4d5c4e3da94a1222e24bc43e922aa2cb24e481991649f673ecc70c80beae2342e44c890e2ae1f24c4819951ea6fb12249be570d8a0624dab85c8872c49459649c9165262e230445c8f2aae1340cca8f50c3923e00dc0758dc521855c1e1bc837f22915c1623590452c8d5c0eb798f2aa3672a5c54c94892af246cab80d0ef1e7a59eab7dc669007a5beab7fd67121813f5e7ea8fd715ca5bf6a788f68adf7502c48d56f99fa63f1ab7bd43d0c3a4b52970d26725c15a0e479968325ed416e82d90feadeb230447b56f3918223ca6e9c61d0d76374aa37ce3d28de3ca2b78c9270c3a2444ace56ef8c3a374ab76d2592da9582eb058926a11b42344935387882e10a49c356eb96f606dc5bc508d921a42326e9c9111ba55ba66ee9110a8fb5b0ca3e96c0adcf12241bb910ca8bf24e4485945eadcb586c88653eba7d624c2b71d32f1bfe44229f5c91127d55b860ac81b322d93f167e28930adbf3d4cb608c9727293f163f9954e9ebb246c7ae8fc5001a004c49d53959e9e32b48e0909f998e427ab3ed67d1235428649694fd1afa42847e58c972b8654149ca509f9e76427ab6ed00903d14e569ca8f2aadb70fcc49b56d99e8e3cb2931d2632d7d4ce64609338ad0b5a148d656d7a4d25b567aa96b6a2fb2dec9fa8b78a37f24b465091bf22f9582e30e960aaa0b24b465095a12a0945f6655917cada73f94b6156d1a4d249bc7c0cf551ea65adc7c056cf9ed23f4ab66c90d118623ca720ce3d1c823ac2b65c48122195b268e3847d1e595b1e7a996c0ad8b247c987894921994d268048f2d082207827c0d6c12b85498607991169fbf49047f296c317ca49d492c8f552d6e570cb608f531e6749bc9368c1d24e2501c85991dca3af07f4a2251d980d207727e4c9370a06249a970cf4f195a470466092e1197a5acc9318fc92d7e350c8ec8d4123ad57868188676a3af475c85095e0a383470479951a1a3423f7a803d0072342470493050b5a00e468485a5249a3424922858d1a121613f4e8d08fd2a0db4704836566dacda3e027a7d1c11e9d494e80391a124a53d368e08f4ca4974684803924aa3bb401c8ee50a5a14a401c9a45245a00e429492256c3a00e2f4ab60d1c119015afeb368cf09ee73dcc5c54f639ec62d5ab5ecf7317195aee8038bd4ad73401c5eb56b7a382320ab5ad1c119095aceb368cf2ad6359b467a56af9ec62d52b56cc8b0ede3222986c47112413dae7b59218ad073bccb414deb9c2e37ac49d509da0b21b2484e8e4d26195aae0af930cad534bec8998ef31e555a9eac49009124947863f987f723c224b2b26d05b1ff95126a248930aa6f37d46fb91a6a893243ca24520981224822ae1d66d1936325c6588cc524f23cecae1953719e657ecb2656a582ba402ab51c3f50406140c23556a189023ea2713d43d0c3a389ca50569f84125a7649080991f5d4846908891ead374504990569984123e128dcc4891f3e02e4a1e9321228246e29d1d3a31f515a5e04c892504123ea4888900f244238d407e92b0ad2b24c469f946b213d5a4e54b89731531567eacf8b48ad2350f430e8f9f22e145f66488ca7213d55de27a8fe0a13f59b484f4fd980e2078293bc29302ba5882879c61712321d329a6c92703ee4b7a8fac9231272415c38f91f52065427e661909ea9f73d8c8528f73200e4704b368b8b21462f5c5f6924524d63d345b08b5716da2e1c9328bd517d249748ed8f51190a4d3c7ed8b6917063f945e98be524be49a47aa8c83193632bc48f94fb24de3d4c6408c971956331c79d934d1922))) (q (q (ReplayFast.packedGroup 6 0x5ae45f6923f12424644b5793c91b962b947ea91a116a22dbc5c39265290a3d44b5a96bb17d242ac852925b1e9a3dfc49b82852a565d046c991cd156241c47ba806900e20174031891b125e33347628d7d09ea26cc7e189311a7e473ca3591690d6e1b1cac7849d094e11cc07380ed27b238347e58b5f16d22e0c7f296c317ca49d492c8f552d6e326c92a96cd183e49bc7a996c1192e570c658939524ce49c48ee90b31f8e3f4c7b493c7953217042e193c6ab1f3dfc49b89211236525449789232b1e3ffcb97929f2b2a4b6491993030c9a190476588ecab2b24c4497891b070259a44968817102651043a8887511064b049129594a2d351b49148fc9124e44b4491871b0dde3eb2706cdbd125e2484a958923292607e48988199125a4a7ca20904510ea220c8cd96a5206206b4ad780b3127650ac2348e0d24f545ae7b990a32d722fb4852923f24b63d348c896af16de2e1c93296bb17d242ac9348f552d6e326c92a8b5f259e2da4325864717064f1c7f2947d2b853b167bf893728da525449792291f92249c89689230dde5d04364887d12621ec4a208ec5252624b428e9493293941c677c8d9d18aa44b45fa8bdd28da48a47e4892712461c6c377973f17225c74a038f7321465ae45f6923f12424644b5793c91b962b947ea91a116a22dbc5c39265290a3d44b5a96bb17d242ac852925b1e9a3dfc49b82852a565d046c991cd1562445c07e80f72e0e039c076904d20e22d7c5b484f513662e0c7e189311a7e3f948e7946b2d862f9493a92591eaa5adc64d925522d635f48b490592e4205a40b593d91f963a6423a8f29017a38b454c8c891ed232547e98cb11f8e42cc8ee927124da3d4cb60939524ce307c47690452bcd3a66a358bf517ba2e44a038f7321465ae45f6923f12425abc6e58fd523422d445b78b8724ca52147a896b51efe3ffc96c8e99253e09a491981e1236a4114b7a8f7ca2d3249c3778faca2d71bbc7e486c908c23b14b9093f3293941c6490815d033a41c2762c8bf10e623da77cc4fd126d44b649b892124523f24b8e82852e8251b47bf906f2d3226dc24e84a7225a3be2765c87511063cbaa7fc1e1234e4114a7f512da87a11d4104892726da042ca1c915f23a244b48a09717139e4c8a9b6c209050a249c9b686ef139e4c8cb1787132d2d4db61048285124e44bc992962f0e365a5e80795ff03925a5a77cc9212d3211d41048f7f050a41bc4938f9f21ae452495c85f52872457c8e8912d22824cfe99189cf26494ae67cf914904120a149fd91171c6a0724b6692e8aadb55b44985741924e48a47e4971d28da3dfc86f974112420a14b4c8fff124645543779716ae83437c49392291f925c74a368f7f2e8217d449082852d323ffc49191550dde4c92ba0cee521be31544938d93126e48a47e4971d2792372c8e68ab128da3dfc5728fd523423d8c4908bdd050a5a647ff909b12462fd4108915523221bbc5a88b6f2d7a5cfc5c894071eda4ddc0b590a3170e2d7c48d96b924ca2fb491f94851ea25ad4ba086c90d6e35f427e84f513664f646ce8fc326fe24c469f91cf28d63f2c95c8e991f724cfc8b28efb1df216b47c3936d11323b2c762916b22e245a274ccdcb1faa46847b18b5116de5af485196b917da42945fa923f24b63d345c392652d762fa48558b6917063f94b618be524ea49647aa96b71936495449189371d3252249fe8f5924a642d4919926d25b23d4c1c096c1125a325ca7e9394a57324847bf90df26fe5a6449186ef050a3ffc8aa929f1dca3c1c95c8fb900e23b6c497903710ea40c2ba0cf7f124251b486f92291f925c7414289271ffe4554b4c89230dde3eb2b9fc9270d763eb295cc9230e3624dc95c91172e0e57bc96c892f246621d47bb573da31a067c908573b850e03ec0dc9330a9f75a644904f1d919a3c72a14c6c9242252748c68863124624b41c09429048a4b629b9c92102d611e484d571d926e140c4929229118624dc493871309fa47dca3688f311e2437c783971d139e44bc2fa8fb8acd324c485d83812cd24be2b8ed0df2e3a3ee27e4c90d1f913ee67728fb926e64cfaa95d52b1241536e43185412955521e490892304120ad4b4c91111f52523423a92210992521aa56c873283252b491794beae632484b4c90df08ea5c8cb98892eae3f4024b8f8f2ca4c304b4930571f898e469a8ecc16923b14fb621182852c4201c49f6816b02ae4d22802d681208a21d480295e69c673334719971e9e3f01a488b826922d952b643e9419125e4b6ca1092d127e6246c826806b29595a661429698ad5741141438f47110648e449781e127da4022914c93909ea24da95dc29320b205a48ec4e3d869e108c23452ad807e4ab2718ce311c7a4aeaaf4d18d10c657a2a46d48d12455c9e490829321355cbe4908293298551b6a3689270a0624da8e4c9310b3a16948e497378fd24f8ab00c8fb236951b649b84fd28da24e44908293123e24dc7b696012e6e5cbc49189312e4a5bc2a36c4f5126d5cd63d8952cae6f24dc27e89372c025cdab8dcdcb1faa4684a038b91123e411444188752d4a3d247338f2f19125c6ab00c90d2c015cdeb9b973512420a1448f89371efe0574a618f6d226212942538473042644dcb285735ae6a248cb9b89250e22248448f89371efe0a4c0ae8f6d1c2213d4a368938ae6f) (ReplayFast.packedGroup 6 0x2e44490829308463ddc7ec4f139f92230c4784f7780e22f74b578b6d2d7a428cb5c8bed247e248404c8293124a307ca03826923b644ac7a883a52d6a4ac29bfc9231262246c49b90df1f9248a47839717264a4dfc30795ef125e4f0443a8f77246622dc96c8f2f2cd2204c91255ef80e25284af790f6a3f7248414990df260224dc7628fd709ea24e473184fd1262273c35d905901325c9c0b593f31ffe4a7c9bb8fc924525a6449297172e5257b44618ea711e2411478390011fb207844978f751fa2462c8fd8f129faf248486f893705264c047e48fd709ea140c49c8e631f593f5e4908e990132437c49b972702d64fcc149937712363ffc6fb929f2e3a2d7c558930115ca364c7628bdd214a3f248e692290dde248c5fb969929ce249460e8fd7269646847b18b6d2d7a4fb462a8f4d2bce35f427a84fd13664f6449c8fc3126234fc6ce937d1cc6230ca3591cf261250dc9918fcb287a23c4a4a8ea71e0e1a64a7694ef17222e1c5a890a324ca2da4b5c96bb17062fb45f48fe5247e42acb6191db24d22f947a88f5524ea5ad4b5b926f19363d4c92a96c1192e32c49ca926724e247748598fc71fa63d94aae94b11e823c92af3ce9921be24849808ec50dde248cb4c8925126e0a4c04c8fff1f92579ca1e872d1f3e529427a84fd1efb3e4c49c54a5852621f4470892f286e01c4a5294a0abcf4c0476286ef1246248486f8099126e5a6449293ed05263ffc7e4932322aa13d449c53ed9f920b8427b84ff1272230ca7488f09d3324dc74c84f5127138b68c683f524213a664988e991c5a4c029fbc29300e24fdc9f68e5d269138b67628fc90dea187486f89210526398c9924e998a0624da980c9370a06249a903d0351dea481c9805595a87a04cc9904e63924245547c25399924a231c9cc4ebd8e364c92b8ec92105265c727e8c925118646c47e88ebd1d953a9e4928ea70bce4f04731558fa7e60574965502d92420a4c0b480a5213545be49c85b122de40cc8165169a53e08f47bb4ec5a1be2484149891f02ba407293cd2792d614c6e7a896b49d7b3ad475e509f994e427aa6bd4d71235398ea50892e9ba71bd46e94e3392621fcc3099610a38b2d245a3865723895c3e6988d331036205449e5243a292580c7964e77adf242ca8c3d1871cee490a838d0712d69530605c94c09de333349e354e182a608447d754739262185ca8f94730c013cee3f694749fc73f8c79d94e119895cae4978ccf2e5544a62078468a1971a7434d891b219644a2a44d4891e562a5c2e28a989f9313ec7e48938a0ef41dc4934e9591fe4bea7e0cb832da551b638d946d124541de37790769e6b019479a546d890a06049fc548593aa4c8a914d2290a0624da7acc51b0a3e3d62914d229290a24c4a3696f1124551b6a428fc928da48a449386f512621874897892512420a4c7bf906f02d2246c2ce85a50ba24f8a838d1db1ea15cd6b9a89309df3248414992bb02d2411484d90df2c8d521649c84f5126d5d069f9949aae3b057480e5229926e140c914571387025c1cb89892ca25b22fc4785229a4523f24a368927225a248c38d86ef2e3a17d4992571da25a2fd45ee946d24523f2449389230e361bbcb9f8b912e3a501c7b990a32d722fb491f8f7f126e2484142952b23225abcba08c551b264f246e591cd15622b947ea91a116a22dbc5c39265290a3d44b5a8ef91b3a41c4a1e9321225e24c469f86c90d6e1b1c60f946b1afa13d44d98fc3239e3f047ba806900e224bc666972f094e11d423993d91f964f1c5af86650cce19848988213253e56bc74a8ef12c3a24b4b878edf20f53bc64919303116e56bc498891b0b8202f47948f45206e3b7c77192f72582204c47d92251d9623da9e3cf7321465ae45f690a5247e496c7a696af1b963f548d08b5116de2e1c93296bb17d242ac9348f552d6e326c92a8b69278d5cbe5ee8f7321465ae45f690a5247e496c7a689212d5e372c7ea91a116a22dbc5c39265290a3d44b5a96bb17d242ac9348f552d6e326c92a909b2e5e05ac5af93d916d23f2c9e3cb831fca5b0c5f2927524de3d4cb608c972b8632c49ca926724e247748598fc71fa63da49e38a969f8324c4a3590591a7e50f45fa8bdd1722501c7b990a32d722fb491f892112464644b5793c91b962b947ea91a116a22dbc5c39265290a3d44b5a8f7f126e0a14a958fc108ea11cc9ec8fcb25622d7c330913102ba4a7c0ee95af26063bc48228e952dea23dc79588fb1dbe4bda958cf7321465ae45f690a5247e496c7a696af2792372c5728fd523422d445b78b8724ca5aec5f490ab24d23d54b5b8c9b24aa2da45c18fe52d862f9493a926f1ea65b0464b8cb1272a499c93891dd21663f1c7e98f69152e2a64abc80bd22923ca4958839f1c653f065ee8b91280e3dcc85196b917da42945fa923f24b63d3449096af2792372c7ea91a116a22dbc5c39265290a3d44b5a96bb17d242ac9348f552d6e326c92a893128d634fca1e8f7f050a54ac491909b2e5e4ddc0b58b5f12364f649a48b691f962e0c7f296c317ca49d49378f532d82325c658939524ce49c48ee90b31f8e3f4c7b49187152e2a647ac8fc1019a032c2e085c30a1e4b6449e8e631026453c98d902125f541c677c8d9d18aa44b45fa8bdd28da48a47e4892712461c6c377973f17225c74a038f732146)) (q (ReplayFast.packedGroup 6 0x51cc812536dade236746be8921252a0264558972518aa3f5c7628bdd214a0a4c7e491cd26da248c5fa86ef232241dc38d93252e2e5cfcb5786b70d8e2e4449b84f5126234fc7e1946b0c2e2b9447988c31182249460f93c9280e54ac9a58dcb1ee63d347ea90a323425ae45a88bed16de48fc5c391db24ca3d44b5d96b517d242ac9348f552d6e326c92a8d93239e4aec0ae816b16be4f645b48fcb17063f94b618be524ea49bc7a996c1192e32c49ca926724e247748598fc71fa63da454b8a9929124d6405e8f412e5652bc77852bb9f924734b78936d126e13d47e18d9d12420a4c7eb92950132248c38d86ef2e2e24c476288f31b26473cb928c551186307c5fa8bdd2e7e2e4449294071ee6428cb5c8bed247e476c7a896b52a564f2483b9647208a4aec48d93250c2e2b94a358d3f13661b1c35b9059232235f4558923121365884b90849d094e11cc4978ccd1eea018c07680e727b238347e58b5f278d4db6b788ec51f9224dc498969f124a230c479569fae4a3f5c762892105263f241049699093a11d4b4f8617287223cc8e8933f0e3648868a093f924424442b4fc921252a5a6423a84a7093a0a4cb4f80992e4a3f5c7628fc926da50f495c90d6ade324e427a89369e271c447d6569fad3e24827e0cbe516d23f0294ad29512463c4cb9296f112615cbe3f487ef1e553c4e49c84f5126d4a564908099126e24847eb92951e261b244d989311f921bd4b92861d09ea24e4897972f08e611d4253892504121aec82c829324524ecc83793f302d2246c29e93cb27da4fecb9d82b305624dfc8048f2d2692104402e8063274a4f5470a893b125a508c7c590790212370c18392e9266e1334794537fae4a31547e48fd7252a1bd449b8f130d9213f4498861d09ea24e48978c1f17ba429435d8b91124a501c7b990a32d722fb49358f4d26fe2d7c9e48dcb27964fb45728fd523423d8c5b68b8724ca5aec5f4925d23b63d44b5a969723222d445b48b831fca5b0c5f2925f24d23d54b5b8c9b24aa2484149906f02d2246c29e8d9d239a3f0c4d9972f1b26473c6be847327664f647e593f3094e1b1c35b90591d8a48a47a497110fe61fa43f7892d19464f146578c951fc632ac6639695194e3244b608f5324de49cc8ee90b31f8e3f4c8c394d72962459479590331f0e5bd478e96ab1e5d5c4648d89311f92174cb8886e108ae397c8b78f3b25161d847fb573b92423f247eb92950dea24dc78986c909fa5c94498861d09ea24e489789b32e5e11d4149892520de4f2c9f6922902d2246c29e93fb27e64ecc253849d04124164762973b04be49847ba807100c607240eb93a5231624bc8bb95ff2662469c70a892d1e5203cc08491d11f1603c447b893b0f1e382497d846910324bb2930c9211f923f5c94a86f5126e3c4c36484fd2e4a24c430e84f5127244bc492820913665cbc24e8475052641bc9e593ed245205a448d853d2d2e4fec12f973b27e64ecc23984a70d8e1adc35d90591d8a4d24930818d1cc2063cb8887f3125a53fc0e58e1508d20d5c49d5711923624e449885d327821b84497916f1c7a3cec49656979f923f5c94a86f5126e3c4c36484fd2e4a24c430e84f5127244bc49293c91b964f2c9f68ae51faa4684490829320de05a448d853d1b3a47347e189b32e5e364c8e78d7d08e64ecc9ec8fcb27e611d4253849d280e307c35d8b9120b24dfc5af8c5517ba48a45fb969705660ac49fd971126fa24bcb3b892d1946391c79693490822017403193d51c2a24eca118dc920f1391e8528f7321465ae45f6926b1e9a3d8c5b68b8724ca5aec5f4925d23b63d44b5a90ab24d23d54b5b8c9b24aa32bc7f18e47278a567c64a8b5119562da466396951706329c7f2947d19214df615882b300e2108c7ec94d926920994828818f294211a409895e7869624ea9fdc92504120a4c94680cf017203f49fd91171c6a07249745697924a08241499696a7974a5449082931f923f5c37a89372e4a24c430e84f5127244bc492906f2e5e11d424e820922821c6c9fc9111251a4f2c91080fd2bfe38d40e4811eae5f24844928209052602647ff4f139e2624c27bbc85f0c7a4b32789d2952e4a3f2483455f7a7e605a4882891b10be14f4afb537f926e248427a89390132421a94ac93709ea248449b891f12720264843c92102ba3f5c76282932302421cb9c539388663cb273dc61126494f0648d85d327824bdc73d881710264e4c961572592623f5c76289211f921404b92540f924a503c490547f90be51fa7ebc9270a0624daa07c209281e41baa7eccaf29fa328a7f3cfe72d853b1649b8ec509ea24e2980c6171ff13b1676293011fae24dc86f892105263f247318503252a24c28fdc6c921e624c29f6cfc90c22140c9924ec5a6023f5c49b8ec521be24841498fc90dde273c49196991f0a249494f93ed1d3213d449c4e999cc657b42f893229faf24dc2818926a60324dc76290df12420a4c7e4930101324ddc48d8fd7139e13d449c8e631d325c5ca4a4e99a6023b147eb86c91afa248474c809921be24dcb93816b05263ffc6fb93d91b2613f46ce8fc9239a13d47e191cf1f9624c449c946b1cc6140c62a8d3f13661aec5c889cf0d8e1adc82c93f3253e4ddcb8e8b5f15622b948fd892317ea46449bf8f13124a307c9e494071eee24bc666972e9eef) (q (ReplayFast.packedGroup 6 0x4ecc99d861d1d8a2494104906f1ffe4fcc0b48475123614f4b748e6d27824e4c49751c987be4d22736c9250fe624b41f996e72dca4524242934920123cb40eb92e91cda488a9e0c91b27824bdc40291c8add311d44918925041224e4240908f056a4ca4b7495f4aa5b108cb108fd91cea59d29c9c92105263b14846542ba85624ec21d9392a11b4234810952ca11b01c4211968cacc3248404c96609f7f40248b6572b9e5243bcb95502d9242248c49c8481291a48647fa8fd72bb23ca49718fa91be641827ebc37f08ea4862956d2ad12355986491891f1d8a2484149893727664cecb3090df1ffe082449296ef1fae07f4a0482ed251223c27ebc9211d8a247c14990df21363ffc10489251fae3e7c816891b292a4fccab2933b27663efc389908d118657b474c93232aaa23c48fb95ef07023c1c7dc892f125a36fc42e8fd09f7f248486f8fff041a426c9f9891f1d8a24e4240908f1f7e185c71392cd2aaa4b5c1bf93af1e5238c426290ae9b7f42ecb3488252815389e86f918d25ad3efe76289211ff24cfcaaa914106fe57627ebc61d1fad5bbe86f89211d8a50f4099933f2b124504389921920c24d1496b4fd7a7e6437c37a901b0e9a562496b566192462484149893726764ecc48f8ec52cc201c47eb96ef27463e7c47688f329d2474446189390902423c8e390af057a0aec89f93230c2e528487b8fbf074a5244713969d21ae4a346f1914b01ea12a487195772de236fc10095e6a747248c490829326764ecc762943d02664cfcac491410e26471c8e888f2addf24dcb30807112462484149933b1d8a2494a43969129f624e423a96ef27463e6499156ef92420a4c49b9661290e24e4491892529f611d403896912676247c0998f99267d3f5e49189210526247c76286f51fae5bbc099960a9faf24844918ec5124a3f5c09993a2acc3248c4908293126e4cec9d9891f1d8a24bcb30972511da5b3447994e91272474483484811f3e423c8e390af057a0aec89f8fad2646185c71895d32aaa520c89055d3924624841498f9f1c625a749d9933b211e1204762822508ea435c794928d095259a407790e32e0a0ec46df8201039e24ec07a9116ad3b2484b4e909b041a574a99dc92102d611cc84d5725acc2248c4908293126e3b14492820920de3ffc0b5847527463f5c7cf9487229224e47cc88f32646474430b9699a5d2072488b55f59246249410493cd2c064eba7ebc91f0dea582ab30c92312420a4c49b93b31d8a50f4b3096cd11e624e48e8848102664c8c7fa9141238d5986a1e892312420a4c49b891f124a08248378fff02d611d4099948712724cfc7ccc9231f32487aa43c9230902521a9e6c923124a08249989603039607149e6846aaddf5bbc834966112714e8e0fe9598ade311b40e884649d8b248476280992de205748498936ade3248414996f1274624bc7eb8ec5085657d4b4c89232e4a3f2448f86ef26761c6c49c84f1126d3b1676296f11fae24841499295274624bc03891372be559b6b3692469fdb3fb4b5f4f739ee63faab5ed6bd1fd5428e7b990a2ad635af48514f639ec62dba7edcf6316d95abeb578b6c9fa73f4c7ed4ff19fe25ac27f7cfef2d653d5e7ab96b49fd73facb5c50a3a1465ae27f4cfe92d75499693296baa3ef47dc7535713850e5c4aac2d58512413c7e78f891cad23185cb485631ac624b4ab8fd71f12495b2627a96c8a13b1b0c84e53b784464eda7dcd0df1f715bee02596fa9c5338a449c53cd844a4f32789cf13124d3dde7bb891e9cf739ec49354e1a9c22482a6dd4db123d5cd648a9734a2cf459c49056e7adce24dab65d6cb126d475e43e91d6ad1f437cb474de19bc2400a721ce432a413c664858f18ac1b1aecb064efb9df63bfa811c82120455a7e822888ca67f4cfc4934f3582623cd27b5cf6b126d42be8578938ac333764b0c564ba1be592ab0ad6151259589e8a09626aa13542449b5483a906248289dd13b12394a564988fd72de23b1489b92951fae5bc448f86c9274624bcb4c892312420a4c22d84612c4247649f994db12354a56b4c8fd72de2247c36489230dde3b14490929501325a7c49b892d0702039ca569646ad3f3f247eb96f1123e1b24b4c89230dde58a29d1c93709fa24c47eb96f11d8a5c8a843ccb9065e32dab4cc92101325a6448f8937210e13d449c5699ae4a3f5c49082931f925a649d1893709e226dc49889390c2e398c99f53a3926224dcb4c8fd72e4a3f2430b933f27465a7c9c653a3926e13d449c5487a90e2492b4cc931126e13f4b4c8925126e5bc4b928fd71d8a3f24b91892f274650f48958713267d4e8e0388921252a02641498f9f21ee0e7c1d2949121ae129ca41512b926e13d449c569992425a6449b89b712424a54b4c8fc91d8a3f5cb9280992de20a4c49b8475093a1b24b91892f00e25a7cb9889391ff60ad4377900f01fa0e7c89556f1ade213f449b522196f6070c5bc5423a84603aa90fc20905264504389921f234e48849d18e6520115bc67eb8ec52de25ce44908bdd1fae5c9462a929515624db448f815d03f24e0c4968ca12de25c747e48ec5126e11cc4988d3f13664c3ca3b946b01320a4c7d78dfb2452246c79d8d931b3a473427a8fc3239e35f49ec8fcb24fa413425393c90426594493b892f2d9a591c3a88c1f208a5c6c0ee8ae51eea) (ReplayFast.packedGroup 6 0xa14a95891f2cc21bbc762944b08ea1d34492962f0e3624e4a848f2d2012131c7145499adce24dc48f8921124a0a14a1e86170c1e187ca4c86b727b20e04b83892d2942445c4978f7500d21eb4b34891b2456502ca4a875110ea198c947961525823b3491253d9a932247c35d90590c2e1874a1e96e7126e59843778921124a0a1476294d912724f647ff937724324c6494f891b246a46341f995ef125a39b449753d99afa24dcb4c892512420a14a9593d91b3a364c7628ff3123e5984377949920b21aeca6c8fc3239e3f2c49c946b0c3a50f4073904d0e7e31545c886b70c3e185c8c88b5f2792307c5ee90df2b26595482293c7231a0f7c94c900b247255ba9e3c93708ea03b4b579407170e5af45f68dcb15ca5cb45a88b6917063fa45f4925d23b64c6c558903d221a52bc129892f199a2fd469f93c6a93318744908925050a50f4b738937123e5984377906b2896039ca4c90df209a564cb2a86a7110a47fa835c617287a247c37783812e0e24b4a509117125e01a43d6891b2456502ca4a887511064a3c818906aa933185c4908925050a50f4a4c861d126e5a64a95891f2cc21bbc762944b01da039c23a8dbd27ee24e4a848ef929b23cb480481f30402262c2638e2926660ae449d8e13065a4b9c91a9174a7ef24dc4908925050a5984a25943d27ee247ab73d6e701322482b73d6e726f2364c49b891f2cc21bbc4908925050a36747628ff32a565a648b98939235a542477c91cf1e5a4024ad18f4b098e41f4a2584751c5244fc14f932118aa5cfc5c892b129b138a6492932f1c524522a25c937123e3b149bb9319296a246c1f9944aa563307c5ee8b5f123e4644b578925280e2e1cb5e8bed17ea48fc8ed931b26f224dc37793c91b9624841428ec5287a272430b860f0c3e20840738ab115ca34cc69f904d2e5a52d45a890df08ea4ac40348071039e246c4978ccd1eae3ebc9e3916b253e191c31a863d25a24c0c7878f2ea2e759844928921050a24dcb73891f26f23b148b9943d1392039c82694b527ef41dca749592a2e7247cb30871b2dce1bbc3a656e7923e598449293790dde416435d96e71272536649b94d9125e2484142952b2d32542477c9172adcf247c36386bb0d6e41649bc89372cc246443778b5f124224941428ec528d61c6cb73943d139220a430b873f15622b9469f8c552a565a6407680e7209a4fdc49687ed0fce5c0c497807126b645c49d7903cae0724dc49082851d8a5c0c8c683df275e4d248b98f4b2b4a418ab81c937221a4c64b35825321be564cb2a970311063a829fbc92512420a1449b952b2d324f646c98d7d1b3a3b147f983f327ee4c647e590df239e5c1477c8fc2a6f34de49a3517392420a147628f2d20124d247a58411233207948b9922308d6246c810892d231a1504ad256e79242249414296e7217624dcb4c952b2cc21c6c48f86bb20b21bbc7628ebd125a276499f94e92b2648ac8e49212ab4b48acad2958e9d7b248449b8ec507e64c6486f8ebd29d223b2b73d6610e36247c3779716a7ef307c5ee96af124a501c5c396bd17da2e449328be924ba476c98d893712420a149e48ec51e2e0fcc9fb9319125e333423a93c717ea121410496e7049a490aab7d0312b1d536649082851d8a01c4211935b2cea588277cc921050a54ac8479699924205ac23997269d4340c475051659f0e423c8b25625a08a5892b74c43726a6402a7abc61d156224bc66696af170e5af45f6923f23b6372c30b8ae52e5a2d445b48b831fd22fa485592691eae187c38b93c720ba2e42b30c91f1d8a2484491966120b21aec4e78293126e5ba404c96991df25364497807108465884ab78fd906960d4c99d88c30e265c5c7cf915f290652447c4533b884601c4490829301324ecc99d8ec51272120484796752aee39d40d781bf200646ec9a8962701da185c7cf90f70952520ca4854d99236248c490829301324ceca6c96cd11861c4c86f95652c4a5c5c84d94fb2362422c8228f07281252549f99001225e078430b91f712420a4c04c90df21364fcc7628fb9274a24b41f98381267953664918921052602649d9933b1d8a24e4240908f29b242ec90c90df22be474480190af26a20af415d96270c2e574aa6cc9390902423ca6c8f17125a39b63d6940aa9b346347139704ad33247cb3086bb1246248449b829301324ecc99d90591d8a24941049699125e01c4211956f1fb20d2c1a9934929b206b41ef8485237640ec82890e2ad33248448f96610d760a4c49189372dd224941049427123653ec23a90df013241bc9f993b32676273c82c8ec52d3239b485d951b125a1d443d68541273a46341ef92a72b1e4d2478d8f7524563aec765539d924a56dc244848522923cb48048411273a4ba2a8dc92112462494a7d84750526026483793b326763b141f996e71e2e546c8a48485069a4f349a482b30562092c02e9422ad3324941048099052650f430b8f9f11e645248e896989cdb2484149809927663b14b44907b12595a261f98f172d12546ab74c9210132187449089230d760a4c4e786c70d6e4164762933b27665ba477c891b1cda230ca99892f0846431c49687f3211954ce48d853d1d8a24848af93552a664f02736c92105263b1449c848126a2471c8e88e6d2a5a24ba736c8f322be389c9aa8f6b27695ba649189210526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2647ff9681211a24bc8b48efd2d1253628b4c91f206245a4b2b92ca9f5b5b9c82c8ec51242249c146813325a95b9e48f924f12425b9c37787111f5a1d34146943d29d2026447695932d024ddcb2e891b123e1bbca4a91ff2cc95b9e7628921124e0a34b73813325a95b9e0fe8926a97f52fc48f51ff9e0a47fa927c937249e248449282852dce38b4a5c80992e6538b60fc924ea303185c991524fa49e24da807c34f08dd493e927891f2dce24844928285201e46047168923290e0824acc8f851272437c23984752e6221f449780712d223e6499f573192422494142900f1c5a248c1048f8508ea11cca43893923025cc494e921eae632494b73900f230238b44919731123e1b24927959926455cc64908099287a185cb984e2dadce247c492900f124202648c086c91c5a565443e892f20d604cca425595a01e38b48268925124202648c0891f0dde5b9c364924f050a3b14aca93bf2e263fe2ba0d18d26315c4ea1e86172e26039aacad6e7124a248404c91810d920a148a09595292a246c47690df26ed38b6492900f124202648c0891f0dde5b9c1428ec51c5a403c86f8921124a5b9c48f91810dde0a1492788ed123e489ca0c97409c5b426c9f992111c5a218c996500f9242026449296e7123e3b14490924f201e248c90286c9050a1bd4104906f1ffe394c23a95f6a01f5b9c48f900f0d921bcc9278921124a0a1476296f72c164efe09982ecadef5b9c48f900f249e248449282851d8a5bdc8a0965aa97f52fc9df500fa49e248449282851d8a249c09992d4a49f248404c924ea03b0fb42399318a49f24dc4908925050a493c49182091f5e3ffc7298475203a403c0e29149124a5b9c490887d125e01c4b48905905364504991500f924a493c4918921050a08247ff90df11d945268a495ff201d407680e8921124a0a14927892304123ffc23a8faf1ca64fcc82c891f2dce3b144939181053627048a4940f10e621ec8c481c5257a45dcaff918d22f23ca2a07c921124a0a14927892304123ffc493829b21be503c88e88f6a03b40744908925050a493c49182091ffe11d47d78e5320b2247cb7381c502d2246cafb9487127251fca4a943d02665a6c8dc9396a8ff4fcc492892304124164142947f205640f2afbc9251246082448f82850c3a57dc81e969b85365a6a80ec921124a0a14927892304123ffc23a8faf1ca6416448f96e7124e460414d95f7207951fe48f92cd28fe526a927c921013224dc82c891f2dce2484492924f23021bbc80e887d283221cc4978071292e4f7c835d04d123e0a14a4a80e7283e4de4496906b22b9525e48f949d25a24fcc43194bf125a18d4956501d923e249492791810dde4f7c4908925050a407486f909b27e6416448f96e71d8a4ddc48d949529b6525ca5a501d924a493cb23918192420a14a80524fa0b2247c37981fd2c155b9e49080992dcd45e64918937091245e488656e7adce249492791811245566676289210266566281ec92322923ea2927c937249e2494b73903d287a2484142901d215207e449394e107ea3b1478f927702ba4604898892f23a64a7c796951d26f259aca848938acd74de4796871b2cd64e8449695b71cca4c3c37795950cc24c0a9d0d3a100961bbc8a381a8aa3b41ecb44892c9e3f493c49296e7207a50f44908285203a42a40fc94e11d8a521478f83f52ad2547278fc6a12b254076490816508e6407281ed493215207e44938921050a53841fa8ec5207a5a640ae94c323a6437c78f92632e0a24e49dd871b267d3c7e4909699050a538476283f502ba474c7968f49125a49dc49787ad2262185c307861f1e3e5c8448d8f75245655ac3a890451d964bd49cf846b2336550c320863529023e1c72e8e61037a24e4adb81a90e364aacb7d8ec71e72489281ed493125a42a40fc892712420a14a7083f51d8a40f430b914f203a0594ab4951da5ae58bca8e514f924e185c1fa92632b26457c49c9045288a230438d90d328f24c8c89994df229e43f4af59547219540f6a49892d03f2248414294e107ea3b1481e94d3203a246c0b294d120763cd4a5080fb01e65c1ca15803701cd40f67628921207a52baa42c927287a5214b1454afa1be11d482e94af125d42a649094092e65493e4908925050a5b9ca708ec5249e42a449381f912420fd49aa9263124e1874ace8938a1535b9c92789270c3a07e449290a92b3a24e2854c921050a5384762861d12420fd4931909b02ca423cb178464a4c7437c239908f2e0954aea958926a49f5b9c4928133124253a414288ed21be530ab73d6e7126d59b6038950a9fdf3fbcb368d43249e498c8548feca29324942449148aa3b373ca8e8464a29312148a496032a7a4cc2b73c9212dce249c4928285026652eab73c92101325b9aa95c6bb20d1526683d892cadcf5b9c49b891f2cc25264a95944aac5f4084957552bad32249449082852a563b141c0892d20f624bc211962f20b21aec8cc8dceac5f1bbc4908925050a3b14b148ff90e9a07f4b1782eca9b324b494793b4a897249448f96610dde512c82c86bb29b224e438d97172cc2249448f86ef28961aec82c94d912721c6ca4c89372d322484142952b2dce3b1475e91992632248449b959328124c928ccc92d050a46341ef93af201210447ec9199125e39b448d544ba93224dcb4c89251242) (ReplayFast.packedGroup 6 0x57e46df5117a22e18740fe8926a22f50f449096e7126e11c414b8ec50132426c7ff81cf1caa43dc30b963aa1ef43dc88b83a1074e469272ace55126d4036b73842b1d8a248449b8471052e0ea4269900d00e250f404c8fff2276529c08f929f0c2e09b48459527124d3dc6b66891eadff11f4b7f56cd92425b9c49b84712e393e16a1e861d25a9472e8e58920a6a7248484d937326a554a649195291e5d4ab6956892ea8cf2a5c54c957928cd38ae7158e2f1d61470e75c92e6a49f0ea420f84d2ae2b408486851c1a0f624ba7a7cf4f238145764908153293d5cce26c84e128755b9eb73893707ea5b9cb8e89212dce5ccc8ae9715208a24dc92791c31d8a437c7c2829302ba466cb66893924c637fc04c8fae9f0b5ccc3508921126e4574b9990452dce493c8e18ec51f0a0a4c0ae97151ee2079449c92631bfe02647d74f85924224dc8ae97332dce493c8e18ec510fe3e1493181532812248c24096cb041605dc87180d10351502676296e72e66457443f8921126e493c8e1940901323e1478986ef05265c8aa04d733281224828aec1f92dcd3dc6461915e9f0b24e4461915eae675b9c490893701325cca7bec6f120cd5c8e49083f51f5a498a8e1c9270266470ab30c691264d3eb649081531f5e37ec98751c392425b9c493828d1d8a470ab73d6e7126d59b6762966d12415a16b428938adcf5b9c4918fad2cc25c8c490924f01320a4c7be887f208a21f44978fd92d3221ec8008f851d8a3dc48ae96e712463eb4b3097231242247c364924f277e41a404c82931efa21fc822887d125e3f64b4c887b20023e148ec891b00e2489c9f988731d8a528ca7d4f71a49e5b9c7d69661277e247c364906912420a4c7be887310fa24bcb91922727e601c4822887f23b2246c49180991fb25a6443d90011f0a3dc47628475044a457c8e894a1287a4c8c8a0963f1f513dc648f89210e26230c99f915f287a53ea7c2c9212d320a4c9278481090a3e1449c90092e523ffa7bed24f123e5b9c4918fad277e3df47b889212cc21b2483480992d320a4c9d98ec52b2623b447888c323a25bbcaf4891e9efb12047be55e9927257a47eb8f6b25ae486449693790f6a115497c90af075a204475c928d1e7a3b84a8653bfae462484b7389231d8a0a3409993bf251253a44784f85890224e4461915eae472484927891f2dce248c7d696610d920a4cb9181fd20d23e14a4180992e4e073c89f887d125e4afc43993f326ee246c7628e3729f64576a1e8f6b243224b49bc915ca9f724844918f85253e520ca7d8099123e1b247628f9f292a5244a1490f7023e3e24aaa92d71d3239048a093449c6f2484927891f2dce248c7d696610d920a4cb9181fd1f0a520c04c9727039e44fc43e892f257e3b1446191d1127238dca1e93232a9a3f5c90c8eb926f24bda71bc921249e247cb7389231f5a598436482932e4607f47c2948301325c9c0e7913f10fa24bc95f887b10e63b14a51cfd729414afeac48489250e4cfc8c09437292250f495f513f9f0a248476288f1250e117c96b5723a1be5c8c47954a1adce248c92788c3127212048e889211f5a247cb3086c920d202647628f9f2942460489f954d291a51bca5154a1924624847cf8099123e528487b8e372922435c946969d2c3208341c093f3211224b47cd886325795c8eb738923249e230c49c848123a2248448f8fad2cc20a4c36490df2e4624bcb31903f20d202649d9887b10e601c423a84731d8a229422c93a3238e42bc7cf91412302528487b8e311bba5244b4e9619041a3e7281fc2df29d1598eb318920a11b22a4a854fad9242249c1468ec51f5a04cc96a4fad83fa249ab73c91f249e3b1449096e720b23eb436486ef0e221aec149908d208a476448d903f01325024b8b969920ce185cb4096211f5e5c9c70881dd03ca24bc86f915f247209ac9cc8dff24025b344649031204224e4a599263047a46341f984a9260a24b4a0580ed0b7e43f2b40cfad249e247c377908d12425b9c36490590e221aec81f940920ce185c149904523b2246c04c9717292a5a6476293f302ae5a047ff929f1bda3c1c46494b29e0f247c4798f072cae40c479190052611595e9658e272cae091c98154b3a53e230c8e88939238e478c847923308d64bac8da84a31c6252cc0764ded92420a4c7ff904523b2246c48f94951d8a098c11e8ded00e248e4497887522d137b688b81e11bda378c7038fb1210a0b0ab40c92102ae493c377940920ce185c388971705260264b4c8ec521be11d48af96551186474449c9263211e463424f84a92b1e4b9c07690311bba48e488b503f9242493c81f813329d1423649096e7123e3eb435d82930d92493c38886ef20b23b147b8908d01325c5cb4c88ed2b2623c4b40909b2cba3ffc46191d102ae4a7c49c908f20ca419c30b8f0d238e478cb6492eb2466104471891b508d652cc25180ec9e1b248448f809905264ddc48d94951ffe1bbc7629169047a3c14786902f2ae30e041f99318a0cb248448f809905264ddc48d94951ffe3b149df906522d23c147869557205f24b481792a520421eb4ab8502fa6f243f4b4780ed246640ba846c921211a05a4b18891aa11b248414995930132426ab18c9212dce247c7d686bb0526493c38886ef207e3b1430e81332c6214f4364905927e6055c0b5966326aa)) (q (ReplayFast.packedGroup 6 0x24c2739c24f12454b96972892cad9b245449887b52b695b9eb738930a02b230c80a5077921a41da72cd3191cb24862a95d51712714d4e20893ae9fe724b4497875125253c4e3778f12a2733cac2d19138ad0b5a147f951ada35a3fca7e1cfc31fe547be23291ef08c53dc6236898b08c947be20e908e9d8b072c0e294a8a20f480c49c53f5a08a21f48e9939eadb35b649fa51cd99863f727f9cff31f924732a6ecb872d794c7e1bc931ea9ab535449b4fef918e23ba7eecfdd1fdd42fe26d846aae3b5b8c8e355cb8c7218cc818928f2b95584e8189306adcf2484b738917124e0a340fe9612ac5f4de4b1756e792425b9c14b971d217e537482c86bb2c255376490809929ba441c49096e7126e11c414b8ec523de3dc49a9952b12493dc61ef9670aa572484b73893708e23b14a958f6b243224b4a6e8ec512425b9c14b893708e23dc4b66971d217e441c8c684d323de4ebcb3b8e7326f2426c9bb81d91236449495b9021289954aeb8e90bf2d9a537476289212dce0a5c49b84712a56134c883909b1ca247bc7ff913d1cb23cb425b89391ba6406c3798923047604cc7d056cda20e2484b73893708e20a5c8f794dd1d8a5b34492900d26a7134c26093aead9b2484b73893708e20a5c8f791072d9a403620693aead9b441c49b96cd133e24b41bf93791d8a2484b7384712e3a0a5c8f78fff29ba42fc89e918d201a3dc4269907b125e4ebc73984bf26a6246c9f89158ad9b441c49096e7126e11c414b909b1ca247bca6e90bf231a4034b8e8f711d8a486472c8f2d2ce2248414b84711ffe44f476284d3096e12fcb668939124641dca5581331c75537649096e7126e11c414b971d217e44f4883918d201a3dc476283a1074e537490c83f3125a407c3f980991ffe556c49194ab209a03ac71793d2a17f248404c89212dce0a5c49b847126ee246c8838ec523de42fc7b093b5275e105426084d2a76b24dc9aa93b49ec342fc7b09059126e5a6449096e708e20a5c8f791071d8a0f7c21093af2692402426084d307420e9ca4a810f1caa45d285fcf6112425b9c14b893708e247bc8838f71217e4de44cf892d20b2248423882971d8a10849d7924f1cea41ec7ec892eac273b14b098926a17f2494a4a8f6120b22484b73893708e20a5c84d93f32d3247bc7ff93771236441cb8e8f711d8a48649198e591e5a105485f84d3096e39d449c8fd903c224bc7ba94851f6214f47a0955b124647d437990570fde4b0a7a0d71d12425b9c14b893708e24ddc48d853d1ee23b14b4c91ef220e486472c8f2d082a134c25b8939290a48cc84d93f31e824ad48fa875f26be548c398945e9f63248414b893708e23ffc76281331caa03b46ef8fb0a90b249c4e7912ea92b3d8449b89212dce11c414b93771236441cb8e8f711d8a5374a4a9355276b0ea4497918d07e64ed2a6ed379133e5372a4ac3a7074224dc4908471052e3ffc76292192ab6248ca4a8f291bbe03b40998927139e419aa4ac9371caa11fc0998939124e273c897555b841a556a7b0c9212dce24dc238829721364fcc7ff93771236441c8c6900d2e3a3d8410489232956525409994849ec32484b73893708e20a5c84d93f326ee246c883918d201a5c747b88f611ff6441488186f51246249c9af9379133e24b49da8421125e01c4892944d0f6a59b2892d3792c5e44929afc9212dce0a5c49b84711ffe3b1490c823b21293fee7b089212dce24dc238829721364fcc7ff93771236441c8c6900d2e3a3dc47628ffb26be3ec470c8e1d26a54d7e7b089212dce24dc238829721364fcc8f78fff26ee246c883918d201a5c74762837f26a642fc9d74fb1924a24dcb4c892108e20a5c8f78fff1d8a486472c8f2d082a134c25b96cd1f623ed49af8220ad9b09140768133124e562499f4f6192425b9c49b8471052e426c9f98fff26ee246c883918d201a5c747b88ec507520e841d3892f26a6441488186f51246249c1068f611e524abcb66937924314d4e49b8ec512423fec794820d1bbe248ca558541209a24b41c080ea9ff724dc1bc8e55243204cc24489271ff61bbc491524fa49e4702883c9210132441cb738421124224dc2388ec526324de496b8f71052e426c8f7969926a6134c9e7962f2de14d4e49b969912425b9c238829723de3ffc84d91071d8a4c649bc92d7246638947b883a1074e58bc79490c52de2084c49393531f0e43b449251079242026488350bf882a42fa883c9212dce0a5c762971d220e416436492d50266249a883c9212dce24dc238829721364fccb4c91ef1ffe4ddc48d8f711d8a4c649bc91071c4a4b5c806971d26f211c41c0837f125a536c3da88631246502c1068485125e3e14794500d9242026449096e7126e11c414b94c29f0b3cb488bc413217d5c7649096e7126e11c4b8e891ead9b24dc7128489231a440c4914f719ee250f449096e7126e11c414b8ec52d9a445c7c292d50c2e183c30f8099201a426c7ff96991caa4ddc49793f321ee246c7ba81d7292a57e4ab8892d0f5a1d44a2092f52582548c47296ff231a4a949538dbf21fa555473e92cd0d6e3a7ab7fc921126e11c414b809923de3b1496b846b24665bfc7c389391cc64612afccec512425b9c14b893708e2445c7c2900d125e026484d943d25aa3dc49bb891b292a4fccafc93192aaa5cf48f855f98702) (ReplayFast.packedGroup 6 0x243486f8283287224928acc47121be0a0c4929159121a50e28acd15908e6392473a81c7039a24e486089150516088c114910f20a239c49878f2d0d923c4c72191412939443e145828308e611c48878e491cea071c0e689392182437c9ed892f202a249274bc9250fce43f43f68e972aa1405648a96e7123a22ac454846f069e24c4ada892d23025624adb510f850624940e681c71cea3924239910f202a24e4860c4f5218140564869014a21f11c486f891511d94e467388e431e5939d673a891712614c7649291ed1e56232498e4e759cea0b3c8a09391267e0fd448f4e7588e6392472b849f094a11c486f8e75200624341419439124937ae145933e9ceb39d49d75391adce247430b89309c935b9c48e8df9038e39249c8861712614e461459141272237ac99f891712615a4eb498f689bd70fd448f539184524c3c8a0828b2dce24749c8933f122e24c29c8c617126139262388e4908e640240da9391038e37e41118deb21be5a8488789389bd75b9c48e8925051608a46f5849f1efa185c49853db922a4f6a7bed30f0dde1c449928917126137ae49287112dce247414582291bd64c3c3778f7d264a245c4984f7d8c2e24c26f5c92508e2437c6f5890d287137ae1158229051624946f589310952129438896e7123a185c48b95bb267e3df48e8891f1f4a51440768ffd2006011c6f895d49bd712944928711287a24c448b95bb267e474448f8fa51ffa400c02380371bd53a36b73891d122e4602a4ed6e7123a4604498545dadce247430b8930a42b1bbcb73891d0c2e245c7fc92152b8147e6991920793aa3fe2a7ecc9b29f9443e492890d2871586e48a8ff8ad435a844915301a0b21aeca9c930e9eef24e47bb891f0dde1b24b73891d260224c430b90f30e22249413f961b125a443c903887f11da437caab510f87021c444929141123a592cba0910f2a2e4f6c8fc892108e611fc4978475283e4024a2e90faa40f24e4b739207123a4c0448f86c90dde5274498861721e61c44492961b125a0e048268e8d258e3dfc07382df2802411443e9419125e4b6ca10968aa8035274b73891d126224e4903904d123e1b243778f772602185c87987170e321c44492827f2c3624b474692c728020e047bf80e705be48f4964914111da23c471790df1dca5aa43d887ab0f7a24bc49e85df2dc64cbcab081c92a2a484aa00cf7f123e1bbc36485370c964b6c9f99401125e21f4ac34e8dadce24e448e9301123e1b24377949d1262185c8798711240e586c496904d1d1a4da474485370c964b6c9f9936111da23c471793671f763b6c7698ef72d524c543d88f7f280224ba9b3c92d070224c446c88db26ce4dc49a087b12c7a44cc76e87f8a6c321f4497941f12414da6a4e8e8d2dce24e448e9301123e1b243778931240e586c496904d26d221f4a0c892f25b650849f9854f280215447bf936121264d029b4d49d1d1a24e4b739207123a4c0448f86c90dde3ddc498861721e61c5c38c8711124a586c496838104fe23b471790df26d24bdc97d87b10f56545c98c892f127a0fb42ae9093123643c416f94e2a6d324c44788e8d209a247c7798fbb11b2236c9b493710a9e50842ae9031231e460cb3787f927c9586e48f86c9123a1bbc49890f30e22249413f87190e2e185c7bb949d10c61504a8f9611242e152429d891b20463dd4b0d92911d9e24f48ea9093125e4d0c16f935b202223b486f96e1275e4c62808c91f208a50648085291923e218c9489045283207f4808d011296d586e43f90d51d9e4a42a34c92104fa51a2903c91f0d922474377893121e61c6438b8617293a14f42a585470a72246c4968045240e586cb9a93e5125e24f48f490939c463a0c95151e992363dfc8f49400a40f247ca4e854b125a3ddc1f9853d1236152c4968045123a24c430b86ef1f2e56d489992fb0b961fbcb7292a3263248cc24090df240e5064b235635a08a21fc43e9634a603247c37786c91ff2185c4984f77923e1bbc3648fc91eee47ec49c84f7260224c28fdc6ef0e3647ea7bbd6e71239527648f86c90dde52747bb891b1242027c8494f77923e3ddc31a94bea127247ca4e93f30d921bbc4909093122a3c4c84d90df27b624bc4768921123e21eca0c94bf25a218d4431941f12593c4e14582831e262492a4ec91f0d921bbca4e505792725ca47d751f5adce24747e489310c2e388c91e951f0b4e40cc27a89389e83249c13e95009fbf247439b8739258e31542b68ccf1fbd54d649b951987f654628cad1952a6a119a7d8c92d0f6a4b92a42d1410e361c4ca0d89229fb343f4496568592725a14b809394a49f40843da8462a2eb15b49494e5582c606a2a4ad6cf216547367a791ccad332e0cb7c8b6aad4f1214b53563986ae58e2a21d19d1e8e510a8ded1bd123d4ed62358e5d03ba07848209540a3f347448fc88f29ec341142109646a9334de41c09498a7a73efc0ab933c9c5f47448fc88f0aab70b747fc56258842589280fc4231b9d4cf60b59348a08724dc9bc87f320864cf28cfd19f123d39de93a927317ee47748c88e769c77364cb425159926e13d449c55f1923e0574ab484732b6e57c4987500daa2e3cb27d0c2f120e53efe0ee841d1f7d5cd69bc97349ba70574490568bad16246a89ed2d904a24c3aa26d1d111e15306a608922a24b534448d5377a1fa))) (q (q (ReplayFast.packedGroup 6 0x516ca1c893909ee58daa2dd45b124958de8e8892309025a8488896372872471a837d5bb22b2411443f887b2c6a559c0f2891b1eea4f6c48f948508e25b9c48e965b124656ec8ac847321be24c4711959722be48f4a1885a720de3ebc9d991d12d52249494387b5200250e44969057070213dc8a28e5720054f6ea4290df08e24f6c49795bb22b25b9c48e9593208a21fc7c881f72a263dd448d815d22ce596c825892d22be482c91e85a712621ed4b54516792464564238959310fe437c9ed892f2b7607dc0ae9193208a544c48d8f911eea21ecb73891d08e624c4711959722be48f42d391671f5e5aa449292870f6a4004496905709ee5912a42d59308e221fc43d8873208a56ec39791410e62437c9ed892f22b25b9c48e847322be4744a42893909ee43fc3888f77124a3e347c8960902ba246c7ba920b22ae5a9491e85a71e9253ccb548f2f261e06a44518635009a578287fd5bb290a24e427b84712dce457c8e8887f208a450486f93db125e456423a84731246120487f9003283a249437e90fb2592246c7ba91b720a2429cb508e2b041a3ca475c911525f5507649186ff0412469ca0e8e432e3d5216238893122be474443d88732b761cbc8a0873121be4f6c497915908e61c6c8aa8713290a3a5447f8923124a469c3da92f7201206ecb53892d26f23d24a3693af1f523cbc48f91231cce48bca6655bba2b211c4b73891d08e6437cadd939f12725ccc476915f287247444608925233624bc71e815d2a8e4c8c8a0946d22aa375aaa3d059114e559c899806d2a8e482a71ed5bb1c7a4cfc72d4e3dae6611c486f939f127250e4492915f23a24564239914128da455480491a69cb75ccc8cd892f08e2437c9cf8939126250e4492915f118223b4add932320b20fd482296e722b211cc86f815d0d424c3c0f281dd20a2396c7ba8e3d2e2a48f47ec519b88e2437cb73891d273e24e4a1c892511da41148af97332b76456423993db20ba0fd40fc919b02ba5a94aa4946d258e48f499f930f1cb63d8681095b51dbe5aa274ace9522bd396e82890091cb611a47b08930ae674e7c49c95bb08e25b9c48e891f267e1c4c38d847522aa4504a609159124a437ca13891b11e643ec8e8945aa73f13d49cf50499262582482481dd2d523dd491e539fab764e7cb99891f27f224c423896e7123a437c47695c72b6a4de482c904522be4564b0f910d2d5254e491e8f75274d571e82c9021114e0fd4a22561fa6f21fb4b0f892ca7f35ccc48f939f22be4744add915908ea11cc8fc932327f24504ae39002ae674e7c23896e722be4744add915908ea11cc86f933f22822404758973327b61b2449791f9124650eca8f92f7125a4de4a8b941f21f61bf4492941b04125c7ab99c47122be4744add933f22824e7c48090031d62437c476904522b211d423991c72e660fcc2298451125a547c75c821722161aec4e791612c5a4144b29510ba67e45048fc910b2af55cce238915f23a256ec99f9141273e240480190df11da456423a84732e6647e44919585221a478cae8c0c722215cce8a090031d624164a2290212c5a4bec3889732a73f11c4498915f23a256ec8ac849f090211f449191f920b24e7c99f86c922821c44a0e9262a73f416486f84712dce23b4822915908e6247c9fa892f273e1b0c45396a52266057449295d103b94e7e48f9059208a48ec7f08e4b02a24e7a9fad15908e211cc86f93f4a7f3248c991914122aa1c4c9fc9111124a58dc264928ca70f247c1fa815d270e467c8c98e7108dd4fd682e93f511d956eeb73891d0c2e24c29fac91f07ea05740fc93f4a36f01b48db5159a2b20a0c4925159a2b23f24add88c309ea24e28acd159045211c4b73891d21be3924a2e892f27b624c430b89172c8e4174479904523a20a0c145892511923b647dd905923024504ac4921a9f7724c40f18f75259248f437e933f123e412c1fa892d21fa373a76cd6e7123a24c448b861729314f9e48e856d27cd3b5648e8ed51db2166caa84e878b6216dc89c5649882259227f7c8751fdd393e79684111c9d3c9e793891d247a4b2477b87031d0e24947dd913511b2236c9b5936f0d163a2c2f4545d926251748ac822908e25b9c48e90df0c2e245cb23913705060a2c49287111bd656e49915137a1be11c4b73891d2c8e245c30b945d226e48ec90a95bd240e4602a2ece491272456411484712dce247486f892328ba450416782b5124a24c430b89172302591c99f95b9226e48eaadcc91f208a41640f195b91eea246ca6591332abe229c1fa901ea8bb392449c892309024564111822908e244447d4945d126241646e290df122e56ecb2391d1208a400c7fe8e091c2e37c4a3886c324755176145945d12624084724893912461204b73891d08ea185c48b95bb23a23ff4a1d92faa8bb088c72489391246120488884712dce247423a90df28ba24549ed89310c2e4604add959323a241141418ffd124a1bf487d891b250a4a32a2ec93128ba088c7248939124612047d4911122b208a411596e7123a11d430b8917230256ecac991d1208a4bc47fe8e2b1bfa51bc99586fd221a43ec06890b6a8bb0fcc496945d122e24c2a2ece491272248c240847528ba56ec8e890031ffa5ccca8f523ba08a4164863892d2dce2474a9c923b0d3a408449895b50c2e408ca8f4e4988e2) (ReplayFast.packedGroup 6 0x486485d94992c5e4d1497b83ad27c23ff42278e351c7e40b495b8f752b2d373e49190e10e260a0c49250e1926e24c482096e7123a185c8ac933f123e438449c8dcf2a3224b2870c93707ea46aa6e7cdcf050624926e7c93120825b9c48e8617267e247c991905922b20fd4ab4915b20f6373c870892ea0831cf4397873b1242410448f86ef05163e8a9c2c93706f24e127d1c93112463e8c0fe89370a0624848ac9557125a520c49896e7123a4fc48e58fff124a4a7c6fb91fd2e5248cc240928721da50dc2ec90fd21ca456c83d9021125e560c7c39464ae534a7c49289370a064564aab892d2a3e24c448e8fd725ae48649d790bb06f25264b17915b255e3ca44979465085e24e440c880d2e5257b42f18e6f073a3e4ca1c90991eea1a54a8553f1926224dc8ac891d1efe2544acb94632546246c7ba856d125e055c0b5842303c24fc490c90bb2c5e456c76253f188460784a8f8ef512621214796934903863a5c8ad93f11f053e8e490893722b25b9c48e909b013e565ca31891b1eea15b4b0b892ea083410449b55bb923a3dfc04f95baa0832484145892112624564b73891d2c9e246c0fb94c302ba50b4acb50399242518c0ae909aaa9352f4aa44ef3adce2474b66965f2b6956f601e815f035152f62b694bca64f0e8c7944e03a53e4542b6fc92d19425724a6354959b965cb47ed8b8724ca2d445b48b832da62fac855925f17ea2f9c8ee94e7292949b6933926d2dbd43d60b4806d21e939ee3898e7aab9f166cae75705885e10342354e9ba53e4b8a931ced32aa1588eb11909aa88b1c4c486874cab8b571484d5513a6ea522c8b6515f9c023eaab2ad045084223c2b0dc6c92c355b3e4a88ffea8eb51d48f65273a4de3ccc60f96fd2df14bce979891cab87372cb968fdb2d622fb45c3926517d249748ed931b16a22da45c196d317ca497c93496d52b865b1c937927524e62fdc5fa91dd0de2539c8598ab12d9d4f6e14191429d933b244975485abfe48228acd159122e24c2addc91b285a4b1a856d0ad12395a8649192892d4145668ac84712dce437cadd94850a064f6cb2a82df11da457c82295131b9e5114810926321f64c54964891b1efe3b7c7ba929b2d52417434a8e9b125e3e54adb97051c062494ac49326ae0b56ecb2a82df08e25214281893121be5b9c48e95132e0a4f6c47690451b9e498c87d891b25923dd494d905d125e4c548af944520423b7cb548f952b6e39749198e9b2b7a4bec779903923a20b648ac847321823e1c796893921da410447f8813102e469c7d19287260d498e23896e7123a24c48af93db21be23b4add94850a06595416f9513288a408497d8ef322665c148e8904505b2456423a847324c61c14b3396a9284a51ec91e89232dc644249978f752182089c112904120a224e49dd81dd26024554b2c566788e25b9c49894852b76140c9ed90df11da4114b2a82df2a26373cb82966722b23b7c3f68e23125a44347ba90c71cba24bc82e93d2a4c711c4b73891d1262457c9ed90df11da56eca4285032caa0b7ca89944520424bec7799133208a373c8ac89250dfa50e438191ed12723a5c76f9263125a388c863892f02ae5522a89c4712dce2474498915f23a256ecb2a82d927b6140c86f849f07e624b4a8f9513123643ec79d948d124a50e42ec964ca91b4f6cb73891d12620fcc496951f2a26246c87d90df1e7640d4a46849f22be4744add965505b2140c8ac847508e61c14a3d91092e3a4a7c9db91552c013cee2d38f3aa91b11c4b73891d27b6544c48d90fb07ea247c24f915f23a256ecb2a82d90a06456423a847321be1bbc491948d276e5304888945b1e52030ca1c957b20c1544eb2a95bb07ea247c8af82d90a064564a8986ef12464edca135513a7b611c4b73893107e624b4a8f849f21be23b482295bb2caa0b6416f951320463dd494d95391d61544e9ed847107e624b4a8f849f21be23b482295bb2caa0b6416f907b125e544c8938eb19d621d32a9bc92f27ce246ab33d5bb2caa0b7c9ed94850a0611c486f84a92c5e599ab2ad65509524f6cadd94850a0611c486f88ed03fa596a758c47122be474486f88ed2b76140c8ac847508e623fc49c8def1d62471c3888eb92a6e5b8c6ec82171f5d596eb179444acab4f6cadd94850a06456423896e7123a437c476915f2caa4114b2d892f20ba220c0fe93f505da4504a188f1512461bbc3a68f5b258e48f47b081fd208a140ca9d91d72b020fcc9ff892cacb724c486f84712dce2474a4288ed208a59548af93db2b76140c8ac965b05da431c8a09431285e24b4a8f96430e9a48eca89891b20924ffcaf98ea32042434ca8589d9231a482ca2395811dd63c5478492ee9d475b9c48e891b21f6547c8a089312b6a44cc87e9023288e3a947518e9d2716479498287571e2957ce28190c7125a547c498953b07ea57cca3c8f7520454126281891f2a760fd4b2f815d209251e2b21d0df08e25b9c48e95bb290a4564281965b05da50c4491915f285e23b482293db0dde1bc448f96432032597caf9891b2266465ab2dc1fd2b7556068229445231a563c96581e52b0237fc90053dbadce247430b8930a90b5b9c48e94850c2e24c2a42d5bb03fa521423896e7123a4f6c48f965b08ea248cadd90df2b2611cc8ac963520de246c112815722be43eca1891d12982)) (q (ReplayFast.packedGroup 6 0x24742b58e22a3571b0c49b84f50d76247c1fa893120b23dfc49091592bd646aca9a9301123624b47a3957729a13d1e49b89210d76247c1fa915925ae48cc4918f7f1d8641647a38165261e588c9718925253e1c4477d9016ad8b1b0c49b84f50d76247c1fa893120b200f4b6291bd2c1a37cc81d846b125e59c4aad5047a4ce494ca788c1ea3eb47d4490555b8d764ef4443955aa3eb1aec48f91f507f2416482351f5a77a1aec48f892d126224dc1fa89212bd6456448d956909fa556c34e91f49dcb456449053bd9262185cb73891ca09f11942359021208a413a980c92102a64c02aadc91f2c8e437c48b88f12dce247449b8ec307ea556c48d93bd0ad643ec711923d12423dfc77295c120b21b0cb5490211cd24c94b8c89252c4605940a993e323ea13d4496893900960e04b0e871b219e39cc96c53e3aad211949f18eb29cd340843619059124224dc281965f25ae119420e8e691cba48dc7969301a5c637ec98055c192421d347fc90390dfa5702aadc91f122e24dc1fa8ec32c8e437c490964f2bd6556ca3b4def9bde23b2b8cd0fb0dfa4c928d7d1af2e313e06406882528655c667ba856b03b94dee16982d7059a0b6c7e4937b2a015bf62818936a8eb511ca3a4ec39d862482a03cfcd2e5a2d445b48b832482501cb7c96fd124949669349259183a49d4a039718a13f32646488caf213d5abeb578fcd2e5a2d445b48b892d7a2fb491f8fe917d242ac92b931b2da62f9493a925924e63e029b1ccad195657ec6484ef7a2665542754cea91dee1bf49b14ec3926e24c4b73891d0c2e3b0c8708fc9208213d427e89392e1624bc86692c70ad6246caf58f952646547c47f86a911e1433649b90e109ea24e449896e7123a185c76194631f92456482090cd264645547ff898125c543362e7970b125e24dc87089b312625b9c48e86171d86518c7e4915920b2273c39586c32bd6247c48d856b23ea169c2cf892d0702412c1a7804b2c3a4b640a98165219a093c7328923246e4594894570b926e438427e84f5127226cc49896e7123a185c76194631f924564b20857320ba5c2c99c94990b9e3b9491e909923a2230cb5492d927d655b48198f43124a40843d892331dd224b4b1195fd20b2273c39595eb123e430c98b804b292658740a981651f0e43348758de7049e11a473283351f6a125c24c935726ba3ecaafed0e11f9224dc49896e7123a185c8ac9041264645048aa95fd03aa5032761d0e11f9224dc49896e7123a185c8208ec323f24c8c38984f51271527e0ab949ea3f33b0c8708fc9126e24c4b73891d0c2e45648208925050647e4377892327b608240b581691ffe246c7bf80a31d1a388c95192f322823dd4a60920928b657fc71a84c91c7e072c8048939256e58bcafe517fa2fe24c28fcd1f9123d45fe3f6915aa3f324dc8ac89251d8643847e489312dce247430b904123f245fc4914ec3926e24c4b73891d0c2e456482c89cf123e057476193792abe24941419563258e3dd40ee81e71b8e06eca62930f25b239948048429125e4bccb27891aaabf24dc4989059139e247c0ae8ec321c25b9c48e86172abd558e7bf94c2aabf557c7e4891d2ac613d427e891b1272543c87d4ec3939e247c0ae8b610e5641645c890e11f9224dc49896e7123a185c69f915915c6364c8208c55255e4bdc8108ec307ea3a4c93e930f009a51dc823891b125a328487d915b0f5a3aac77a8d7d125e333c27a84fd084624e47e18d9d08d251ac40691cf23ea511c7ba8e83285a078c1419051124a30747a3907329e23e4c46187591b964eacb968bdd1f963f6c85296b117da49ac7a693d712462fd48e2923f23b64c6c9a78f211972570c8be88b71e0243b2790cf211f6e3d9cb4f53d7a08231548708fc9126e24c4b73891d0c2e41644e7891f255e0fd4823892d22b651dc48d815d09fa47d4a168283183a13d449c892517ba42945c88b6115c653c46e5972d1fb65ac45f6926b1e9a35f46ce8d931f86473c39592f71d863a4c93e804d21f63bd440694471d56230c81087ad125e108c234930f1eea078c8288f4722b241cc3ac93ab1f963e4ca358ca11a7e4f5ca738b5116d22e249328be924ba476c98d934f20ea2ac47b496f926ca090c89e80db25c54d965ee8b91139e2d84b738ae3123a53c46e5972d1fb62e249328be917ee42ac37b86f926ca3f7cb4f8f21197141d607280dd20ea4b629d5c91b1aea4eac7608eb52121438649b90e10dde247c1fa893722b24384377891f2a6a24b44ea89312dce247430b90412ad2245c74696cd20f6416480f892ea1c3248c870949d1b9e24dc8ac938512625b9c48e8617208256d449683811ed64c64ac183fb267e247aadac9371262373c8ac93852dce247430b90412b6a4c6490c9583267e0fd448f5583a2b24504389915522a23ffc72892092d4e57faadac9371262373cb73891d0c2e547c406915929064e1482090bb06fe5264b1795b52d9a3ca44979583240256449c79053873a134aac1d323267e416448f95832c9e414c9c35201a2b24504389915511fe57fc8a888f11bea41140e29200a93b248c6e7893722b24e14820893909023f5c96b921907d60fd448f89cf293a450481695d92ba14d16b7395b51239373e48b8930a1c324c448b892321c2450449b89312dce247430b9159270a373c49c848125ae) (q (ReplayFast.packedGroup 6 0x248c6fc95b0a177476c49b904b0c223b0c971961b21764c9483f90472b3a24e427a9674ab3b476c9718921050624dc8ac8ec30c224c948a0959d22aa248c7ff8f2f0192530488892092d4e39ecaff5675a3b624848ac8283241a1844b7389210506522c96396751eea3ef2823d6e723b6411c490828322b24504308904527ce104420e915127b645544918e2f2d915956b73893908221074b2a86fd21d23dfca1f8f2d091a411420e8421289a471a971c92125c6456449b52e3a3b65b9c97189370a064574490861112623d1c80d8ee502d2246c2d092f31c8a388a80dd1db2dce4b8c49b850322ba4fcc761907f0c22406c9f38e80a5c724dc281915d1242412c36492e29c8b3dd4a85892ea2bb24dc490915923b62484761907f0c220a2c98156cda0423d1a825c9371d8641fc8ed891f1242057449891591d861844825892d0fe65b341fa927d26060374141915d1249392e7258e4507ea3f82a3cd6e71eea4b1a83fd1db20b207f483f4f95adce41048d481fd258e3dd47ca81dd1dca1d32aa4d54923b546f68de892122b224da8ded1bd28f2247c14881fd124205749a251bda3b6185c4985479926e24848ac8501052210840fe9479237a1cfc3648e510e820fac1f98ee52916055c9d7916309a63e044965163a2c612dcb8a89389ca35b9c8de873f1dca1084a3c829103fa39444929377258e3dd494c83df126d4ddeb7391bd0e7e24840fe829108423b949bb948b02d2246c87d94790e823b9c77a893707e6547c49653779242456449b4e51924239448ac89369ca35b9c8ed8921237a1b2439f8ee50a021084a3c829103fa522c7288169123643ec2ec85e11dce4b1c7ba968d133a4ddc4964ee7a3b624840fe8291084246f4772873f291605a448d874128f2511c49b8ee707e6547c496548badce426c0ee8f7f291546f649891db237a410430b89170e9946f639a893712420a4427f91590e6651e40fe83f32c0e24b2993c4d320a64c9ab03d607260551e649b9719ae3213fc98c915912415c66b8c937928f243148108f46a8f324644985719ae3251e449b9379237951e69bc971903fa4314210850128f15c668ed8617126145768ed861712424564a61891705165704992912f1246562449c915d09ea47bcb1790b4a08f2484141915923cd4396498890f21c9439e8738926a16b456425a526dadce2b8a8edd6e712394ace02181a8a32b0a6caad530b8b6a4c2aa32c7b70f524372b03d3f32a3e24c449b96e7123a24840ae816b02d2055c48f891b0a8243ec77a9607255e41ecb088f81204224bca3284232406465449c92b3101a511ab03cef5123a4de487e90231cb217647ba856b269224927c0d51f2dce24840b4891b21f63bd40ab8931123a4abc83d9611204224bca329203127220347c094472c0e542a981c9212b76426a8a1c92104fa450c4a891caa88b3b94a2250bba176249a991d32320821d32a21c927053e13cc96e54359242437cb278f6d25e6246aa42d4851249405e9328fe9172257745c15193a32637e4490901722b250d48a1915112464a7c8aa9443260648cc96c54cfa99e0772971cec3220a4b8cba054858506248c10491431ffe5304a4250b192621eb4868558dadce24747bf85a12b193d8e8518dcb2e5a3da47e98f63170e49945f790b116d62e0cb698beb24ba476c98d924524d63d3485991dd17ce497c93496d519364954a7e8fc124da42c485991dd24e242d48c88bf69ecb3d94b7c90b323ba49c48234e6983ea0aac96e56a99262244c97b55c18516249c48b9066a17342e49dc9110aab707f41764df3924e07dc14892dca7cf108c49793e7123605a4490560da08a23b28decfa7255d4b8e49b937925c5444e04c911328c53e9e1c08fa6a02f4de4971d6e7123a0e04b66892ca2eb45d449756239bf608da9b1cc9726c5534648f81f72095439e0fb90e69f4f3e9c4964e7b9cf6249a85dcee521753f5e7eb8936a603474447956c5a1be11c447956afa80e5abaaddc0992b755ba614196e8a09f40ec82754758bc251d27d6cfad123d5b26b648938a937526c48f549fa93e248273dcec31cf54f6e9ed8920a0ef41dc4935117873a445a762cdf51d8958f6b1e8930aa5f576ca974e23adce388a8d5c9370702484ab6cc1c32db14d16b73891d2c9e530c48d8f7f235e4b1aabfd57f123557ae2e385c926294ef66618ff0ad3342ac92f8bf717ca4644b4c96d2a89324c486887ef28914a860b792a0a42f3dac90c892d242e5842a2cc92728b24dec96a500f87e6403a798c9272dfa4b52a4dc6f30a7a526a7e0cfd31f8239da8a6c9310f564532a42c1c529094bae829892ea65324e499492eb08fa3cc295ec91f257a270496d53ada75a24da797c92108e605ac9ed561bac36249a779c927054e4b7285dcec320fd5b660db96d8a2f74d8c9ca909f24ce49c48ee90b316f62de40e081b122f547d677291f50e9a245c49851f5926e3b948fa8ff91f2b245c49851f5a3ea456449051f5adce4dd44978735123a0fd48fa89311c4615ac48d8f95263242ec2118ef2a3eb24c48fa86172dce2472896d455225a3cba8facfc91dca24dc76185031ff13b9649089311dca24e4488893723ea4ef4af5891b2dce4d147c092f69dcb24dc77291ab126e13d435d891f07ea4b5c23e96c52602246a7a3c931122e4d12980c9312dce) (ReplayFast.packedGroup 6 0x3dfc8de8913122e242c49c9403124638441fa8fc92c9207dc7bc919528a64de4413910d2a1248cc26d927d2d4624bc822841d1fde3cb4af8891b137a45d4a658fad0eba3ba4b0955f1ad8a544c7bf83f503ee56f4b7ecdfb1f5d564e8ed9195237a5b147bf81f72b26437cb7e95f12a0223b47bc891b05b241147d3962b26f24aba7a3d1db2d8a3dfc8de81f704fe465414f89391262242cac990df2dfa57c447696f31ef2246c82297372a0200f47d382d91e8e4de40735737a3b624c42d1859b2e6e573aa89c15d12414656ac9909522b22482af8d1db0b4224848ac9500ab275b147bf94c2ad8b5b14492827f2b2657c44918503232957c68ed95f12b265b14492827f2a2646f4498891303ee374c96f955b2082185c71184f71eea4ebc49c95670e3647ec47891011c9a534445f9605123624b498791931d91374e8ed95f12d8a249413f9513237a24c448981f728a6374c82086171c4644047ba81e72ace098447690df22a1374eb6289252b2609fca5d55f182ba2482ac9d59302ba2482ac9d6e7237a24c4a1e959303ee5b14492827f258e3dd4a8989132ace23b486f90f39c062482ac9d6e723b607dc8de89312d8a249413f943d258e4ebcac993151d063dd4a89891321e657c416b829f053624e4491914d1ba6559c47688f121be540471991e1125a58f4b5492af07f624bc40b88fb1d223e848a9919d231e4c3a9d7c1bb275e057449053af9eea07a49d796ccabe343ccb62892504fe4252879d6e723b6564c498943d258e3dd4b62892504fe544c48981f7208243cc88082e11ba61b24b0294d1125a2484af89610ab275b9c8de8931287a4b1c7ba96c5124a09fca898913124205747c8959320724f747a05039adce5b14492827f237a544c4988913124250f49638f751f22564ca61815d22a223b40fb82e122aa0fd449c80d701aa40e4a1a84b5035224bc23e94cead8b5b9ca8991bd1262244c490828b2d8a4274a1e92c7262a3dd437e8f9111e14276b62945312420a2c84e955b0e265492b62d1db12420574a89893112265b147bd909d2082185c879917f0d925344496509d92420a2c0fb8f309ef75b9cb6289210516544c8de8931122650f4963917f1eea24b47c883fb1f26564c49c84f723555b168ed96e7124205741459513237a24c448981f72d8a24e427b8f79258e3bdc7ba87b51f2224b4ac994c31ef642749ee9500a13b476c82090f301aa42727bdd1db2dce24c4a89891303ee248414596c5127213dc7bc8ef70f6a24b49638f7502ba4b5482090f300964272b62d1db124205741459513237a24c448981f711863e4cb628f7b208a522ca1e86131ef2185c9bd934ca4c75b9c76b9262ad9b105c4975513aa260a2c49055bfa3b650f4adf502985162482a89d1db03ee140c1fa9513125e108c81489312a2224b47bc920b2d9a4b749cd965f207656dc86889392a86392c93e9541221a24840f480df1fea4e240d455b7adce476c0fb85031ef20fd49bc87ed0fce56dcaa893191cba24848d4892508e65b72b66d1db1ef24104b6691f5276a56da9cdc4230a0607dc96a939b22823e52a89d6e723b6140c0fb9513297a4b1c7bc8930aa27476c28181f72a263de44985513adce46f41fa850303ee4bcc9ba92c72a26246c8e98f752a924a8482292e32b7a41447b88df928b23814b2389309c0b5b9ca1a4df983ee246c1fa95bd254243e40c28e651bf24144702803d237a140c09c812f1baa37347d5809f124137568d196391c1e24b4adb90b112724b9ca6a91d121be23ba971d6e703ee4b1c9ba8f7525e6246c950951307ea140c97194bb1baa119482895bca5c74b8c48b89309bab5b9c1fa81f70a064dd48e989311baa4b7484b92e29bab5b9c4988dd5124207dc96393751eea4bcc48d92a12a2643a42818de921ce4acc496920f1f8a1fcc2e994352a7e40d2959d02112360fd41a68043256643e48d18e651b9a5b9498990d1062a54aa873d6e726ea4b1c7ba92f312364a840fb90e7125a4e0495986f32751439eb73893125e6246c9ba8fc52cee276c49c82a712461bcc72652b387f64aca8ded1bd08e224828ded1db2dce46f40fb829121ce50f449094c32c9e05747bf891b235e4b1a7d3c03d07ea3e9cb2f515f9eea457c9d74f97a6f248627d3cfa71f2d4ebe8ed8f750ae6079a988d6e7258d446637e8701236949f616884db207537be94f8ffea0ab43f482a4f19851e3c646f74e558406058c1fa803d1caa193c93e52ada3b63dd42b992ac9cab080c72a4ebf85164252b3dd67b12613f9eb698fe7172257748595067a3b6419c30b8930a0cf3b0c1418925051624e483389231d7e58bc49b915909ea446275fcec30506249414590671ff24c9475f8295130224e498884f5126d4c4649c9311124a45042338937127210fc220842f12460fcc24083eb275e24b485c95b1015e02d488d94712d1e470288dd6e703c63dd44918939223642e405780b528e224bc7f788f326023aa4964560d88425832971d2e30a0624da971c93712424b8c8ac935512614b8e8ed96e712423b0c30892e3264a450449b9159217624948338e7b124624e427a904b08465954a9b504ba3b624dc82586111d864b8cb0d90bb124a39ec49c84f520ce248c9929589124245648a0907f208e119c988842f07d64ebc85c80c9293d411e8108f46ab63))))) (q (q (q (ReplayFast.packedGroup 6 0x4c8e7bc8f110c8251544909323126e3b0c49388ed11e23c148069030a64724dc4908ec3124e4c8c7888f790c8251548c689311216244c49c9457070224b4947900d11de437c713828b1d7e53e489254579ef2197c49b932312423b0c49389311226242c49c8f110c82515432e918d24264434b25847508fe23bca2b892f1d7f3b0c493828b1d7e49f4a5d5457a3a2375435594571e4e0a2caf150db83fa436a991c9370cbe4c8c49c850320ed4c8e7e484f7124e4c8c7fc512d921644b2806cec3291e3afa956c91b126e4ab41c0815b20193de649b8f792e32444c4935719852224dc8c6971909e210840fe9095261a53ac85f92d69ef324e449b9113124e24c449b8f7908e224827bcc291126e13fc8c6931929d64de486281fd1ef25c52af1c1fd1fe5501614594049ddf24c4323918f1dde578a7f4c1fd2535436686c8926ad7b3f34b968b5116d22e24b5e94071fd22fbc5f4925d2da62f9492f9257263632646578fe32cf249d4b6a9273298d59e67e6972d16a2501c5b48b8924b23fa4b3c546b9a6634c41d6893128d624e2acbca97016e2a628aac1c31e5944be7618936a48349047f34fdd9a7e3f72949c92f1baa221c94953259d862482889cec312414c8ea618930a6a7461cb7c4ec39d864d4c9918ee520b224c4a61911309ea140c4d98939264a44bc8aa89250506565c7ba8dc728da247cb0d93231dca41648aa82832b2e3dd46e3871b124612148a0955326a624c4a6191592c5e4b62acbc93122b2565c7ff5353922e24c2991cec31262245ca618ff90a06444aa63d6c7298d3a6e74d89811bdd43262a090c8a22724c4a619113264a0a2c99151139262530c8899353051652647fc8283124a44bcae095891272248c85a892d26060fd448f86c920ce113cb1291d126a14c0e8ac92d6a16b0fcc1c090b4a22741640fe8ff8a6a7456449894c326a6444c9818fff27e637dc8aa8ef5125e3abc97d892c9d5f24e449894c329323b948a091592a3e3abcabe937920464874ad393192b1649fc8e18dd125b6247c1f589251246423c8c78815265155f6957915b204255f277ad3531262530c6ea92fb125a547c3d69023255d4bee8ac9556a6a7456449894c3260605a448d90fb26a64abc89992fb26f23bd4a239503237a24bc7ba84232e82431c49690fd1cb25b146e38924ae8324c4a61915926a644cc9818169123643ec97d8ef52a0624bc21192af26f2057448f816b02ae4fccba092110a824154a22892d124a24e4b74900ea6a7456449894c32606055c81093530f621ed4497892d288a108c883900ea6a7456449894c32606055c9a99203288a24e2991c93129864c8c992905922b2555cb03892ca0ab544cb629054a88b4564498944522821c4c8aa871b124a53044918fff1e5e5214acb92091eea57fc9a496a727860f7c06390b4a88b456449894c31dca444ca4c9445264624948aa827d1ffd4d4649894c326a23784a8f535388ce4d4c232560f9246583c8da5499924e3b947fc562fac5e5264a0b84689b8f0a0c6e3933d1f7d388649b83791fae3ca28edd0df21e64a7cb6750d984fa43627b2c4db209d49b69368f6523b55196a3291daadcf5b9c7104f63a4da3d8a8bad17523b53f069368fc0a35f46bc8ed55ebadce57aab4cd26d2d31413e82791da9d0f3a1c8ed4ec99d92476aae7d5cf23b53cee79d91da9edf3dbc8ed4ed5adce3b52979d6e725e53a5eb738e96a15b5b9c85656afa3b649b4b574ef7adce3bda793d6e71e4d49ce8ed926d24e552569369494a80f476c9369406a63b4c748ed5475a8ea476a73bd26d1ced5be693696f89fa749b47e9572da4da5cb2719ce3323b54dd6b739374a27344e48ed5641adce5902963d6e7258d584eb738e20a49b49348ed560fac1e476a8fed1fd23b53de67bc91daa107420c8ed55d7adce575aa65d6e729953ba67bc91daaaa35b9caa84fadadce4b1aa6fd4df23b553c6a7891daa0475b9c8115433adce50ca91ed6e72479540eb739502a8275b9ca0952c5adce4b12a16d42d23b5511ea2391daa7d35b9c9f45415adce5052803d26d200d49269369248a4a749b4929524ba4da492a906d20d23b547b68f691daa417482c8ed4ff39ef2476a87dd6e721f5437686e91daa1ab43548ed50c9a192476a840d6e72101470e2b391daa80715948ed4dd18ac2476a98ad6e726294bfeb7392fe9bab15cc8ed4e658ada476a860c56b23b556f62d191daaaef184c8ed54c38c2e476aaf8c61123b55a8e4e291daab27166c8ed50378b4e476a72ac5a123b550c62ee91da9e8f17548ed4f6d8bae476aa89c5e123b55b162ec91daa5935b9c96451bdadce4b1a8cac931232a0a2c4905195a32a514c8de96c52a263dfc7b6958d21be24847d7929f2b56476cb6285a1123624842d185cf1e8d56aead594309e8f476c7a391fd2d8a248c72a90369edb5b144908f6d23b646548de9593121624e41558fc91226245c0fb94592d46246c1fa95f12d8a3dfca8994c3124211cc8479577125e3de4b2491ef2b7a37a486090451e5a061409c8e651baa016401e8dd12ab2408423a940325fa23bc8e891c2ad47476c8ca96c52a263dfc1fa964903ee55844de89211f5e11ccb5181a91bf647bc8608f2d2aee40848228e651e2e3fcab51d1db0096037c496910d09b6413aa01d1db2dce5b14a898f47124a) (ReplayFast.packedGroup 6 0x44bc7984f8f9f1e465298dd31b2aa15c26b849194a36744bc8d95269a63649a2a02d195225e5012859d31b21654b3e9679194a0bb41748ca4ee59dca4652a21d12f288553d689794f4a1b344bc86c56bda6365af286dd195225e436a7f4cfe9232951668979458a5bb44bc96e55abab56465293ed27d232949b698d926c9cd346548978e68a823465489794109ec74c6c7b1517ba63645ea779d12f1de55abe98d96aea8d351a48ca56859b265a12846d08d23295b1e98d96c6ad0f5a1c8ca542fa85e4652b0bd6172329542ea859194ac7744bcb1d554baa964652926d12f24993c0e8978f02abb7576c8ca55b3ab664652774cee923293f3e7e79194a8a7514c8ca548fa91e4652a80d12f2a01473e6c991cea4cf4c6c933529ba5364652940d281232942f685e9194adcb0aac8ca5009853e465280ec1fd23294eb609c91949d3b04bc8ca4ea585164652902c29b2329530e1689194a4a70ab48ca5683854e465296fd12f25bd431689792dca5ab44bc96a4ff383ee46526f9c29123294b3610191949f233e448ca5323923e4c8c96650c9a192246a944d12f232a4bfc9448939053e37ca944d195251224c4a09892d26f24bfc14481f71fe658448ca928925fe07dc144937912623fcc73f90c4a5134bfcad392591241512649895772891416e23a8936a5ef11cc49b509588fa24da9acc47f126d564e1bc8936ae6f120449b56f3893e24dab86d70d23294c061f289369d870f7c49b4e7f87ea24da97fd2ff23295cb625089369e9b12a449b5413870224da850c3eb126d59eeb3d90a0a2bf39948af55adab5a24daa7cd4f91241439687289309edb3db4a09525ba636496c7a6526ba63649ac7a65251a63649447a6534ba6364d2c7a64fcd9f9a5cb26e5cdcb2e59495e98d9256a0e34c6c83856eda6365bb2b6bd31b2dad563e48990289da70a3c8ca50e5a1ca243c7694ef792621ed48bf8ef6a18b4654b8a90c4ada34c6cb68531fa63e24daa16d19505165584a165105a20a563c35c8e7ea63744bc62b5195a25e249a776ceed236944be8978920a64b4c9449b542da85a4c42992c91f264a465449350e5a1fa4392992d325126d495e92b931aa69f3f6cb588bed247e49745fb8be9232249945a8934eabf71a7447c51f3925e414c1ce91f2a5c324840ab91511bfe077aaebd5d712353cce7ba8faca367249c96e8ef328a646d299ac5b92669539ea7391b31245388ea808e551c4553de86094caaaa35bacb3e8f62ae1323249674edb9262242c769ced31db65c2449854f5924e0a04a7a52cfa59e40a28d7d1af26213b5e4908ed31dae544caa890fb29ed5b568d78f7f262138ee6ce8913121638ea813cf751cca409a7e0c91f16be3f0297fc4ff126d5a8eb5192fea4b311c449b4f31924e07dc79850b3a16649945f490ab24ae496498d96d529fa331493c8fc11e664774b639271192e4b82872c7b521c957c6a1e95f125a9510e49382812885417682e92cfabb623ba985c923231e4c2c49e5323a6464b3a9a7cb691711409e7f4891a9dcb41647729026a3d739548f58f7f1f5d495692a934f2bf63262814c9372052249c7618920a05340a449b8ec3124140a649b902912420a2ca8093012de65cda980d02912624c04490828b2a02564cade9577232a247c9ac90950b9a1bcc97b905b12454256490828b20523dfca808e55123605a47d7929f212a564cade89312aee23cca299289285e248cb978f6f2d0646d2814d0291272494c9ac893111da248414595011c4655dc7ba94c3255e1e44846892ea98755dc3f487ef2aa224940fe90d8a053494c9ac893111da4c0447996f3118640a4a8094c3124224c47119577262a230c90293790fe65cbc4968ea51d3a4eb480e8e231eea2494822900903fa07829d6c7f3125a4de48ca891f208a0f949d696e5124656bc72e941903fa488a902cf75126255dc8688791211a24baa61c925232a247c3798923124256aca618209240a469c0e293d0a6b3140c49b5737926255dcb9b4e239c465b9ca8052539242417649b905d24a64d6414595e51d865404803960d212a140c231918d11da1a84353952f2579401e43f88eca0bb4d6414595e520ba24bc49b8ec32a0240841a78503126224b477487f3255d494e9ac9195126d4d6649389371d862482af2d5e5124149a6a4a92692daa4d8ca3590ef26b2387c92990072399530e493827d29e9579649b8ec303fa249aa44d48929ce248a756cead2bc9566e7e4959b25b942064989613210255dca899736a8b350f4abb9458a64724c432f893726463f2428194c2a6474c8c4918f79126e46344988f110c8a3adc96b8e272c8e248476189272a5e576c7d493b711e53ade32f89372646248c49884811272242ca618eb72a5e3cfc0fe95be9e7f3de449b93231246120449c8eb710fe221c49790450cbe24c448594c32a5e3c4479f918d2c96248498088f328723b0c78c92872a02469caeb891b1e164e44a30846d125a1fccb8a564b9d6e21fc32f89311216530c8c6964b03fa596a75bc65f1ef224c448594c31e223adc99189230cba4634b2386ab1f26437c86089252286246aa61c92729863fe2788c9371ef24c8c49189311e224634a2a96471e0a389c240912d1271591e491893711da23bcb23890b23a2249c49c95ab09024b5c801842f12424edc7fa91232d41)) (q (ReplayFast.packedGroup 6 0x4b3401e80df12363d94886559b9fe6437c92c89312b1e39fc9669029121624e47e495db1d4a566c96a92cf01be551493e910ca59f3fcc97b925921be40a47e489312b1e242c49c8ea5259a566c7749463259e057473f96492c8a24b496a93ad1bd239a48e8905b03525bf49bc972d1f5e37ec9dc91ef08d6413c973902103b6383c97e95591d715bf6a848f2d1bf63ebab22ce7f259a5914025909503525bf479650b7a16e37f47f04ff39d4a24c47f995352e1a39fcad3955725aa4b7496b892d01c655a4a2c893909b6413cb27891aa8b3242ca805569aa6a5c34aab892d1fe64b54ad380d701be39fcab492dd28b258ccb8290d112715c16b868e7f25ae425426d970508d648dcb389623035154d67f99535225e4bfc774909aaac355848d7509b82ba593c84d96d5123544beb27891b02ba45444899501225e4f747ba941125be3e440f3893904c23e4c4925535aa6a244ca80964f2bad54d67f992ff2a6a3ba449696111cfe55a2a9ad2ff2a6959063aa91ecaaeb2494b6286d12ae94c66859931921be5904ac78930a443372c9108b5f123e3da47e0922121462fb48528dcb269e496c7b48fd31fb62e1c9328be92d32495c92a8f632da23d7465c8331196d5906a0989312db659048869233263242cc86f9029121624e4b9b8923264a1bcc490901d1d4a501486d91eb28a64a7c8fe8f6f23655906498957721665904a88892f25e6246c80e96131eea4c6486f9029121624e498a96db264a4434a8b90db24665cdc49289230de6248497b8ea5204e05a4a0292d523a645b487c904524a6136cb7280e11e5a38040da88ef1ee24c4c88c963906224cd2b20d0b32632437c8148931121624e4b0995772db62484b2093e925ee24bc48d834f013e4ab4207842f08d9388e7119394aae72de49109572a5931c0c9645319a8265b6c98c5511a03a5b6ca8850b3a5fe42cc4928289084224c4abb892124b2555c49687f325124a6c80e90db216224e2944d0b3124a4a2448f892124b2472c49186f312624bfcaab892d0fe6152c144957728d24654b3f932324324164772923325ba510c06c945312723ffc868929f0f5246d4b0785c72dcd472e97f90b3124a0a248e580d929e94a5e98c8e59252d42ce85989312aee37cc9068f332b8a47cc6f992ff2166108485e901d03c224846fa816b1c4a57c47619154ab8b248449895771daa4bfc85991f31be624c4abb920d1f5a3dd421095c5204e414aae2cdf32166571448d92e11f1e4074af852e1a5fe42cc8f98df3126255dc9068fad1cca24bc2108f7525c238649938ed72e5e4fbc496950b127212dcb0b816b29a94fbe9f7892e9f1f42cc6f995c512363ca404892ff216647cc6f989312aee48347d68e65125e10847ba92e11f1e426c7ff93732a6208344919403203a0784b4681c3069e535449689390fe6542aa01c91f0de624c4abb920d1f5a3a1429e94031eea526c32691ab125a1fcc3da88630ba63ec497e85b31d9a44128d5d1ab231a4c04a5596d920b20782ae2c1692b8947ce8f98ed30d2e3a6a769ced31241414e49884212aee3d14b979052a3e724c485991f31f9e48328f9d5771f593e3e7c78930a0a724bc82991f309724084ae64f8f9f1e55dc8598df3241a3a6c34b8fac9f1f55dc85984211be648347d68f751f1e2482859d259124149468528dcb269e49447ed8b5116d22e249328be92156495c92a8f692d5e5be48598fcb2dd648b2b51d6a325914d4e7ae93529d374074af8d2ff2be23a6c490967327d205a448d56739242496474d92ff218a514caf884212ce6426c8a890f304c6376c984937523624744b67892f12724c9c9ac92169d374bfc74d929b2be24b548ed8421124251e448d80e312424bfc86296831246563494d95f108424c648c68fad29164e2c0ae91029d37108497f95f12536248474d893911864314a2992d51f5a3dd40f0826726124a7c06c8ffe9d37496449051dba0b2476c97f95f1253624c474d892d0fe641ec49c950b124142c6858892f1262434490590210f6a493c0ee81e121423b12a85d0b1125e24c497f8fad21a23dd43da950aa0f741648ed92ff218a57c494d8e9b125a41eca2992d52d06510c491958d26121b4c06c8ffea0f724c43f992ff12423eb471988df1eea4abc83d950b125d3a6e49891db2536416497f90c528a657c42108e9b118624e4b4189232b1a24847b58fad246650bc7ba8e8f1daa4c540ee8f8f2e5e3d1ca1892e102d6247c379954b12264f9435c930a9d37476c94d905925fe57c42108e9b28925b6ca88892f1f5a409c4904e9ba0b24bfc862945325aa510cac689212612036474d558da4b22482a24d059127222b494d92ff2be25124b629314a537483492c8920a8f351e494d51db9242496482c92ff23b65634b67892120b257c49f4891b1bde24e4498890b2bf642026f7d0c528a643649848def12a2380ab67d2ff2be24b548628421118650bc76a893911be24c4b9792af2042119c26d80e32431563682c92ff218a514caf884210d7e247c944958d12425b3c98491d111be4dd49758ef6ad9f057470151dba0b24bfc86295f111c64fa448d892128a6476c98482632d9d3bde490958d126255dc9f48ef7123624b4a69809523bd5b3eb679150a32b247c379854b01c63b949914e23a4e2499a897d12f1c45409e81391949e63) (ReplayFast.packedGroup 6 0x3f6ca788f691fa62da45c4901717d2497490c90ab24ae24c480e90c52b56248c8c896f924822f9493a96ed29fa307493796c726c6331c852934b24aa3f8c64b890b127238ecac7945325aa50f469f8d9d25ee57747118efb0d7a1acc34f966126223d1ca1893591c3e492c93892672d0a4e5476f8ee31a6234ccb8784dd10463c5c9498fe11cf14d6679490ef26b23c5c8df4e23a012416c90c90b315623fcc5af82172cfa43bc9258e229df7402486f925920ba47448598ea51236509c94f970d203a4314a2990292b523bec49295dd02d2027c90c8bdd1fe62d7c558905b28ce3f34a788f691fa62da499289312b56248c8c896f924822f9493a8fdb1712405c5f490ab2dda307493796c7192e4d8c92e925729fa42949a59255121624e4b728e3b2b1e4b549d68e9d1a7e4bdc847918d2a12425476180df1c4211ac6f281db1f55463649c908f198e3f8c8c8901d15622d7c7968e4f082211ac911918d1e9a5bcc4968ca125ce383c7ae924b24e2499c7a79395198643bc7f88fdd1bbe41b407595c9209a404ca5550099d4a5c348048923270a520c94192091e523ffc7eb823b203a4312941cea52e1a407449892d5287a40244919283240a2494b4195ad21b6417ca7c93b112365584485816b21f6547c79696c52066445c9265283ae1a3a9480e90c4ad07402449190db1d4a5c3449c96831de612e494150099d4a5c34804901d2189402649890db20be3a94b86932528a640247ff914b22a23dfc04f93f3219224bca31815708564c7c49c963b287a530c06b93111cb2484c94b8f7503c24a640e1950b1db63a5a98fd0db1d4a5c3498f9326a8c7402449894631d4a4544b8681d31dd1518e752900928c63ffa804d453201224e4a6f942d20b25404b8689311d4a4164774905f29f21a7c48d91bd247a40dc819890b2a3d5406b8689311d4a3ba449c90db20be4c94a7c842112361504a8093f302ae05ac86890212d1a119c7ba9311258a242c81b9164a1a35c344988ea51dd224e482f893121a21fb475294f91236436c210890b1db6479caba94c8a85b402449c893121b6417c752970d1fe64c94a7c901d12363ba4a16854127e652ac8c6921d2c65537e8048939047a4a7ca298ea529be53e448d54df92623a94a7c94df27e65402a6fd32520be1504498890f0f6a537c752970d1fe6536c82c86cd0d723ba48ad90e5229a3e5c7b69415231e48cca7250099d4a402449294f91236555c498905f264a5c3498f90db1d4a3fcc76455579d4a53e448d893121b6417cb86955708424074a808ee9240643ec235846720aa463481092fd255e4b944748eeb28e94976a788dcb24ba4d3c5f68b912bba3dca764c9131d9210ac8bf943d2bbe536ca988091264f482425c9326a2ff24c43da90fb22fe44cc8f650db9d4a436ca7c891aaa033a94b86901d1dd250b286dd32520be1504752970d1262436c49295011226242c49c9557203a3ba487d942d20aa05ac0ab920329aa413c208918d08ce408497e92a9254a3bacb2055019d4a42cca8050db9d4a5c3485995a92a01479eb868ea5126256a48f3905f203a436c77489392a3e50b476d880d25ae50cc0b59405288e4d24905892ea5af3b0c72c92d726f23974b8a846cac6758cc868505fae1a555c4964ead9d5a417aa02ce65288e4c4290cd219280a24e486f92592052242c498521997ea2fdc752970d203a4b54862824d047a486406b8ffea80b2fd4b419404a92b5254b6b90a31b963f6c5c3926517de2d445b48b832da62fac92e907129fa4d8c663924524d649547f195791c3e3d8c93692691e9e4ef273bcdcb23222d445b48b832da62f9493a8e772d262fd2859c93121663a94a8389231f92437c9ee893912164834b738f752aee5c3480e904326324314868892d250259dc354908d125d3f2681495ab1f92407486253ddaa0e248cb419404aa0f541c496970d2631541e75290b32e1a541c9ee90291cfe2494ad4d0db2b514f769f990df27ba407496a4e7faa0e4fccb868e7f264a1bcc75290b31fe65c24ae5901d25aa431449880d928a656ac7088ed51f8a24bc87a957f2c2d3f167e291391d0e3bb2ae5d0b32052152c37995cb2bb6231c4775709a1662324b8488ef208a498c8568e551eea3fa448d5507a166541c81493251fe63a9473f970d1c664074862945325aa4c6437980e3126256ac485893921b22494965918d10c22174886923324fa54a47f7892ea59724c44928ed50fe64074992854b0de652ac965864b0c8e3eb4ade8e550b8e246ca32882325523b3477595cf263a42b44038e851d1e24f2a32c9310fe63f1497e892f0f52519487a96a31e6e43527d6c6470c9624c43f9854b0de63eb498a85d31d1e3d1c74194650dbe4c2c96692fcaa0f3a94b868ff3203a4314a2992d5264a152c73f86f321be4f7407180d91262541c90c8fff296a1fcc9659233048e4a7c6fb864b236a4a5c2e395eb0b6616c49638f4b1d063a3c81888b11ddd39feabb8930a59b3b349544fe1a31a3f827f9cff324b2437c8148fc925ee416c498958f121624e49668e7f2b363a940ae8f31280a59247818e69275a3a74add9645125a3d940d496fd26f25cb49dc891b216e24bcaa790f908ca11ac82288ef23a24b9c7078eb923460164aac50f9a59a10dc847843f21f205e488f53b9a09e4ee47d74f659cfe))) (q (q (ReplayFast.packedGroup 5 0x48fc855907124aa430448d942702d241747ba8dd5125e333ca2784232da207a493a8dff17ca52a47f3834b26a541768608ff316be519c8418dcb264a5c347528ef3124646445a88b6921b22494aee8b83218a2f7480490df24b241748e890292bb642cc498958f12163074b7292d5275a3a74a1e8f4525ee4864558931125925b1c937927517ca3f9cb7c91871ed259f47ae8a972912423c1d580cd1dc64b9ca8496f31c9e49f47af52c9ae1a3a9496a943d2012437c92c905d2052436449292c9247a56cc60e92191de6248c8628bdd214a4d2c7f98b5f28ce420c6e58fdb2bba53745f6923f20e24954992919116a22da45c4901717d242acb6b94fd1fc6523caed8d9d1262242c8d691cf1c76563c69f946b1c3a386c7a2905b26c65caca0f892d19425b7c3d690fd213e404c97e8c8b19121aac766876d0d7a1acc86e541fa182246c804925921be40a4aed8ea52e1a24c4ac790c51e2e5b6ca0f803f09b63dc49118f5f03b63ab2860d70d21b2307490c89251fe62d7ca3390831b963f6c9928ea51de6248c8c88b5116d22e2480b90c517ba2fa485596d72bba53745f6923f20e253f4852934b24aa402492c90df2052576c6ce90b31262242c8d691cf2b1e38ec69f92d5287a51ac7a2905b1562430476894f72622539c7b496f924822f9493a926f2d8e325ca8293951e2e5b6ca88926709b63dc49388f5f1eb2492aa33cff316be42cc558900920b6519c7e68fdb24b2367486f902925ee4864752970d264a2f74852901d2b524b5486289311a7e249460e943d2b56563c71d890b29e24d2c4918939235a3da48c891cf1fa65be45b492411712405c5f28be924ea42ac92e926f24ae5bb4b63925529fa4d8c64b945321f65b14a898ed12e023caca8294131e2e5b6ca88950909b63dc4235904f125e328c810904508223fbc84f91751e5a5ab43ae8e0a9da3402486f92592b1e5c347688f3b280a24b4a88892ea8a74c947f98b5f17ba402492c8ea52e1a42cc86f90292b522494558905b28ce3f347ed94f11ed23f4c5b48b89202e2fa492e92192156495c498901d218a56ac49191912df249045f292752dda53f460e926f2d8e4d8c6638c97214a4d2c92a890b12725b9471d958f28a64b549d68e9d1a7e367497b891b284e05a494f91fd1c462e44b43892f199a49e470f8f2921de564c98d92212a123cb270fcfe312725b9470f924923ba49c49338f4f2d0a4e546618d311a661374411881f07623c5c4968ca10e9e52547ee961516f62de4ab9906d03823224187893a9c4742cc752891b284e4a7c9928ff316be2f7480492592e1a437c81495a9124a2ac482d94671f9a) (ReplayFast.packedGroup 4 0x49bcb638c972cf63c5cb6d917b09b6413c65150f59eea5c3486c8c1d24323fcc5af94672106372c7ed95dd17225ac4922934b124a4c947528ef3124646445a88b691712405c5f7923f20e2495480492591b3a437c81490b31262242c8d691cf2b1e34fc96a943d28d63d1482d8ab121ea544448d892d19423b44a6595a129ce2f74b5e4f75ae1a436460e92191fe62d7ca3390831b963f6caee8b912d6249149a58925264a3a94779892323222d445b48b89202e2fbc91f907124aa402492c90df205242cc4988e3b1a7e4b54a1e946b1e8a416c5588f751da23994a738bdd125e333ca2796ae9eeb3dd4b8690d9183a48647f98b5f28ce420c6e58fdb2bba2e44b589245269624949928ea51de6248c8c88b5116d22e2480b8bef247e41c492a900921be49648598931205238ec69f90c52dca4b549d68e9d28d64bdc558891b013e05a487a8fe9125e333420891872df249045f590ab2cfa49d4b688cb9196e0ccc197893b006a3eac8af8f2d1b86370484790951d8649eab3ecbdd17c9461e8c38f692cfa2a5c79680cd2a115776b8690d9124a3fcc5af94672106372c7ed93251d4a3bcc491919116a22da45c490172012437c92c89312b1e40a471d8c1d1a7e4314b7292d5275a3a74a3592f7243257745ee94dd170642945f68be92696)) (q (ReplayFast.packedGroup 3 0x2f7448d8f7f16be420c6e58fdb17225ac4922934b23222d445b48b89202e2fbc91f907124aa34fc86296e525aa4eb474e8be92156488454b9597019a54247d78b9128d6420c735957300b239dc49d90872da14886a35908316be4884928931b196e423c7968e3f1c724254973523da1ea3334497970d1d4a4b54a1e900924b23dd491e90d9183a48647f98b5f28ce420c6e58fdb2bba2e44b589245269624949928ef3124646445a88b691712405c5f7923f20e249546ce90df205242cc498890b235a473cac78e3b1a7e4eb474e90c528d63d1482d8ab11da2539c5ee8f69280e2fa4b7c96d321562f94b6b927529fa) (q (ReplayFast.packedGroup 1 0x437c81492f724323a94b8690b315623fcc99292d521b23bcca1e8931124a3074491958f1c76242c6be91ad239e57747ba931121ea333491e891b02d2) (ReplayFast.packedGroup 0 0x490900921be4964814901d1272242c498501da03a519c80492591b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000101000000000000000020001000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000101000000000000000020001000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000101000000000000000020001000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 96, 113, 180, 188, 220, 248, 253] 0x2100000010000000101000000000000000020001000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
