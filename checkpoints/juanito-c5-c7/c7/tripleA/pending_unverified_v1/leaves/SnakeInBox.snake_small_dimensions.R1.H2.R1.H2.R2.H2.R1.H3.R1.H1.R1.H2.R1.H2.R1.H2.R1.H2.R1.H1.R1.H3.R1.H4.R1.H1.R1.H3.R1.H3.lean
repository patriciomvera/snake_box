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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e234458871)) (.fork (leaf 0xe21b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdbdb035e)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c2374688cd)) (.fork (leaf 0x12621441803) (leaf 0x2bd))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106e06262)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1021e43b859) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf15db3b4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc5d84306)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d633270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0xe21a428831) (leaf 0x145e84286))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xe5dc4386)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xba56d2d8)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x110e1a268)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xfadee3da)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd2d9e33a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x128e4a276)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 6 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 2 7 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1de1c43784f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe05b924c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb4561234)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1338b6)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13e23c0f80f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf5de43c6)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xccd92242)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x122e3e272)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x5a034)) (.fork (leaf 0x1ea1e43a835) (leaf 0x14785e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12a8a4)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbf57723a)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1368bc)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1021fc3886f)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1005f925e)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd7da8248)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12d6534a4)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 32 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de1c43786b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12689c)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb155b2b4)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b414)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x9a11406805)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf3de03be)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc958b240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f63746c)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023fc708c1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1458da))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1298a2)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbc5712e0)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x113e2026a)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe21b42884d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfcdf23e2)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd55a3246)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x13c848)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 0 3 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 19 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023f4768dd)) (.fork (leaf 0xe21bc34851) (leaf 0x142854))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe2dbe24e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11b886)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10de14266)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x14226410819)) (.fork (leaf 0x10c17b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd0599244)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x125e44274)) (leaf 0x3d03e0780e91cc39054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x70060)) (.fork (leaf 0xf21dc2b837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12b826)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc257d23c)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1378be)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1822e450899)) (.fork (leaf 0x1021fc3c871) (leaf 0x158900))) (.fork (.fork (leaf 0x19214424809) (leaf 0x103e00260)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd9dac248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13065927a)) (leaf 0x1e23bc76871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 5 (by decide))⟩,(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 5 2 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3d45a875)) (.fork (leaf 0xfa1b42682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xdcdb2362)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x119802)) (leaf 0x18a25442883)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x108609264)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10a20c02803)) (.fork (leaf 0x1021e434859) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c828)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc7d8830e)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11e635468)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1e21c428831) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe75c738c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbb56f238)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xba15429845) (leaf 0x1358ba)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xa213424845)) (.fork (leaf 0x1fe2043f87b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18220420831) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd45a1246)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x129e4c276)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 66 [65, 74, 98] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 25 2 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 3 2 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1de1fc37867) (leaf 0x13be704de))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12781e)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb5d642c6)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ce12266)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x420740c815)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf75e725a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xced96242)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea19431845) (leaf 0x124641274)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x43)) (.fork (leaf 0xfe1e43b837) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xed5d3254)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc157b2f4)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x117e2826c)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19231444885)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xae12423807) (leaf 0x101dfc260)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd8daa248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13d8ca)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 1 5 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 23 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1de1c437867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xdf5b724c)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb355f2bc)) (leaf 0x18e23c43883)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11e22c0780b)) (.fork (leaf 0xfe1f43d86b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf4de23c2)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x120e3a272)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4708c1)) (.fork (leaf 0xfa1e43a835) (leaf 0x14685c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xea5cd252)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11d80a)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x114e2226a)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ca38c32863)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfe5f525e)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd65a5246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12c6514a0)) (leaf 0x10f1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 67 [65, 71, 99] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 19 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 35 4 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3ec778bf)) (.fork (leaf 0xe21b434851) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x128820)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xb85692d0)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x134838)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2043e875) (leaf 0x151872))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf95eb3d4)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd1d9c336)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13b846)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x7f07e)) (.fork (leaf 0x106a0b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf05d93b0)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc3d802fe)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11b62f26e)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1021f43c841) (leaf 0x2b5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x105603262)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xdadae24a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13165b27a)) (leaf 0x1e23b474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 2 3 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(filled h 62 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1b43282d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x760d419813) (leaf 0xdc5b1360)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6e8db)) (.fork (leaf 0x12a23442883) (leaf 0x63e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x132834)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1021e43a869) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf1ddc3b6)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc6d8630a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11de34466)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1e220438851) (leaf 0x144858))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe6dc6250)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x11c888)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x111e1c268)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xfb5ef3dc)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x123896)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12964b276)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 6 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10f1fb)) (.fork (leaf 0x1de1fc3786b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe0dba24c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb4d622c2)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10c611266)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x19e23c2780f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12d8aa)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xcdd94242)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13a844)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x5d03a)) (.fork (leaf 0xfe1e43b867) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc057923a)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x116e2626c)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1021fc3c877)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1308b0)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd85a9248)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12de544a6)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 1 3 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 4 5 (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xe21bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10b133) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb255d2b8)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c416)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb21240c809)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf45e13c0)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xca58d240)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11fe3846e)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x2023f4788c1)) (.fork (leaf 0xfa1e43a865) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe95cb252)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xbd5732e4)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11462126a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ae34c2b853)) (.fork (leaf 0xfe1dc3785f) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12f8ae)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd5da4246)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12be50278)) (leaf 0x1fa3b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 5 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 19 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1021c437851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe3dc024e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb7d68236)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x10e615266)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa1f43d875) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd159b244)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x126e46274)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xf3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xefdd8256)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc357f2fc)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11a62d26e)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1822e4588a9)) (.fork (leaf 0x2022043f871) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1318b2)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12581a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130e5a27a)) (leaf 0x1e23bc58871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xe21bc3584f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b3364)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb0559232)) (leaf 0x18a25446885)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x108e0a412)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5209404805)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf35df258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x120810)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11ee3646a)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe7dc838e)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbbd702de)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11361f26a)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xf21a42c849)) (.fork (leaf 0x1fe2043f85f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfc5f13e0)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd4da2246)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a64d276)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 0 1 (by decide))⟩,(up h 66 [70, 74, 98] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 31 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 21 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1021c43786d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe1dbc24e)) (leaf 0x1e230458891))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb6d662ca)) (leaf 0x19222442809)) (.fork (.fork (leaf 0xa213424811) (leaf 0x10d613266)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a2540e815)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x122814)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x124e42482)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x64048)) (.fork (leaf 0xf21dc33857) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee5d5254)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11e88c)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x118e2a26c)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d232454889)) (.fork (leaf 0x1021fc3e879) (leaf 0x18c711620))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x102dfe260)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd95ab248)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a)) (leaf 0x1e23bc768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 1 7 (by decide))⟩,(up h 68 [66, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1c43782f) (leaf 0x140850))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdfdb824c)) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11a884)) (leaf 0x3185309611021c41006)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ae0e41a)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf55e33c4)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x121812)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x121e3c272)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x4e01c)) (.fork (leaf 0xf21d432835) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xeb5cf252)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbe57523a)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11562326a)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d638c35863)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xff5f725e)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x124898)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12ce524a2)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 67 [68, 65, 75, 83, 99, 3] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 19 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 4 1 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1e21c436831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe55c3250)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xb956b2d4)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x620b414825)) (.fork (leaf 0x1fa2043e85d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xfa5ed25c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd259d338)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x128649276)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1021e43b875) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda3b2)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc4581300)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11c63126e)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x11621441803) (leaf 0x2b9))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdb5af35c)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x13e84c)) (leaf 0x1e23b458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 2 5 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 18 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1da1c43684d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x760d419823) (leaf 0xdc5b124a)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x14621441803) (leaf 0x2bf))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x107607262)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xf21dc34859) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf1ddc256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc6585308)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11de34270)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1e21c434831) (leaf 0x146685286))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe65c5250)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11c808)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11161b268)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xe21b41882d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xfb5ef25c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x123816)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x128e4a492)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1de1c43782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xe05b9370)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb45612c0)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x10be10266)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15e23c1780f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12d82a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcd593242)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12363f272)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x5b036)) (.fork (leaf 0xea1942a835) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xec5d1254)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xbfd7823a)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11662526c)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1021f43c875)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x130830)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd7da834e)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12de54278)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 1 2 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 17 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 4 4 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 11 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0xfe1c437867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xde5b524c)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb1d5c2b6)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x109e0c264)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11e21c07807)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf45e1258)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc9d8c240)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11fe38270)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x2023f4788e1)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe8dca252)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbcd722e2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x113e2043e)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12f82e)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd55a3344)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13c8c8)) (leaf 0x1fa3b46686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fa3d4768dd)) (.fork (leaf 0xe21bc34831) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe35bf24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb7567236)) (leaf 0x15626c4788b)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x10de14426)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1fa2043e87b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf85e93d0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd0d9a244)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x126645274)) (leaf 0x1101e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x73)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12b8a6)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xc2d7e23c)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x119e2c26e)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1722dc548a7)) (.fork (leaf 0x1021fc3c841) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x131832)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd9dac356)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1306594b0)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 2 1 (by decide))⟩,(up h 69 [71, 77, 85] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfe1c43786b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xdd5b324a)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x119882)) (leaf 0x12a23444885)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x108e0a264)) (leaf 0x1d2364648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3205404805)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc8589310)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11ee36270)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe7dc8250)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbbd70238)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x112e1e26a)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c24847)) (.fork (leaf 0x1fe2043f86f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x18220420821) (leaf 0xfc5f125c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd45a1340)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x129e4c496)) (leaf 0x1fa3c47686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 66 [68, 70, 74] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 3 3 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0xe21bc36869) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12789e)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb65652c8)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xe214426849) (leaf 0x10ce12422)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1322540c815)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf75e73cc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xcf597242)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea19431825) (leaf 0x124e42274)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeddd4254)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x11e80c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11862926c)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16a2944a885)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1025fd260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd8daa352)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x12f65727a)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 1 6 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 36 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3ec758bb)) (.fork (leaf 0xfe1c43784f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xdf5b736c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11a804)) (leaf 0x18e29c47887)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10ae0e264)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf55e3258)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xcbd90240)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12163b272)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x42004)) (.fork (leaf 0xf21d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xeadce252)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x11d88a)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x114e22442)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ce38c33863)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfedf625e)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd65a5348)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12ce52278)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 67 [71, 83, 99] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1e22043886d) (leaf 0x143856))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1288a0)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb8d6a2d2)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10f617268)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1c628c31823)) (.fork (leaf 0x1fa2043e86d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x12e8ac)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd259d244)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13b8c6)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2702e03c04005006)) (.fork (leaf 0x10c177) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf0dda256)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xc458123c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11be3026e)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1021e438841) (leaf 0x2b7))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105603404)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdb5af24a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13165b4b4)) (leaf 0x1e23b4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 2 4 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 24 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xda1942682d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdcdb224a)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023f4708dd)) (leaf 0x18a23442883)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1328b4)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1201c02803)) (.fork (leaf 0x1021e43a859) (leaf 0x14b866))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc758730c)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11e635270)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1e220438831) (leaf 0x1448d8))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe75c7250)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xbad6e238)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13583a)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xfe1dc1f837)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x153876))) (.fork (.fork (leaf 0x18210418821) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xd3da0246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12964b494)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 66 [65, 70, 98] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 3 1 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xe0dba372)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb55632c4)) (leaf 0x13222442809)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10c611420)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a624c29813)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf6de625a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xce595242)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13a8c4)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x60040)) (.fork (leaf 0xfe1e43b857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xecdd23a2)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc0d7a2f2)) (leaf 0x114195)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11762726c)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1015fb260)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd85a9350)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13d84a)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 1 4 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 20 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0xe21bc3382f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdedb636a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb2d5e2ba)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10a60d264)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1322240c809)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14d86a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf4de2258)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcad8e240)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x139842)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023f4708c1)) (.fork (leaf 0xfa1e43a855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe9dcc252)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbdd742e6)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x114621440)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c2d853)) (.fork (leaf 0xfe1dc3783f) (leaf 0x15587a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfddf425e)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd5da4346)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12c651278)) (leaf 0x3d83c0768ea1c83305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 13 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 35 4 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1e22043886f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe45c124e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb8569236)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x106151) (leaf 0x10e615428)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x820f41081d)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf8dea3d2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xd1d9c244)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x126e4648a)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x7c078)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc3d8023c)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11ae2e26e)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1021f43c871) (leaf 0x2b3))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x104e02262)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x12589a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x130e5a4b2)) (leaf 0x1e23b4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 56 [55, 64, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 33 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 5 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 24 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x12681c)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb0d5a2b2)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0xba14426845) (leaf 0x10960b264)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11221404805)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14c868))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf3de0258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x120890)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11f637270)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14585a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x129822)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbc571238)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11361f43c)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x19a32c2684b)) (.fork (leaf 0x1fe2043f83f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfcdf225c)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd4da2342)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12a64d498)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 0 2 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 3 4 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0xe21bc36851) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe25bd24e)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11b806)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x10d613424)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13225c0c817)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf7de83ce)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x122894)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643274)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x6604c)) (.fork (leaf 0xf21dc33837) (leaf 0x148860))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xeedd63aa)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc1d7c23c)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13783e)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722d44c895)) (.fork (leaf 0x1021fc3e871) (leaf 0x158880))) (.fork (.fork (leaf 0x105147) (leaf 0x1035ff260)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd95ab354)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12fe584ae)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 1 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xdfdb836e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb3d60234)) (leaf 0x19222443885)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x133836)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12223c0880f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf5de4258)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x121892)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12263d272)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x54028)) (.fork (leaf 0xf21d42a835) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12a824)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbed7623a)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xb215424819) (leaf 0x115623444)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1021e438869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15687c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xffdf825e)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd75a7248)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12d653278)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 1 1 (by decide))⟩,(up h 68 [67, 66, 100] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 4 2 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1e220438869) (leaf 0x145683286))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe5dc4250)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb9d6c2d6)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x110619268)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15229c14827)) (.fork (leaf 0x1fa2043e83d) (leaf 0x152874))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xfadee25c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd2d9e244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x128649490)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xf21dc3a869) (leaf 0x14a864))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc4d82302)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x138840)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a2334648c5)) (.fork (leaf 0x14624c42883) (leaf 0x2bb))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x106605262)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdbdb024a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x13e8cc)) (leaf 0x1e23a458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27544eb89c3136e02cc4d64e799ce239d47338e6b1a2e39bc7328a4b1cfe293451a8e7d1442281c73c8973130a39ec4ca89a5137139fe51d8a391162277273eca3b1472283c45c8a109cf7399c7358d171cca28ec51c8a07141227d44fb89e913a639e44b98985132a26944da89ad135e03dc2c1885c9cf327dc4fa8a3b147225ac4b680f90b0a217273ace711cea28da738ca291c7a28aa73ace751cde39cc5128a27141e284473889b713ae34445038e7793ea22d44fb4d119a2227b2738ca11141e26b445689ae9ce739bc73989bc9cdf39bc73289a69cdf39bc68b89969cdf39ac73789869ceb399c73a4e6b9cce39ac4ba4e679cce38e44b04e679cce39b4731894b129a250c4a289351242246c447891c9ceb39d47358e6f1ce6399468b8a0d1a2227b450589f713ea25d44c38997134e26f44eb89b7137226b44d789a5132a26144b9896b12da03ec2c3885c9a2339cc7338e391cd639bc68b8e651b86344473489bb129627544b089ef12ea27444c389b7132e269a739ce731cca26a2739ce731a2e2662739ce6f1ce62622737ce6b1cde25e2735ce6b1c72258a735ce671cd62542733ce6d1cce24da736c92f1c6e24c2734ce6913b939d673a8e651a2e39cc7378e391cd627c44f989dd1b86275468889bb135226644c4897912c6253c734c943112e2512688c9dd135a22ac4d74dc393ba270c45789c49ceb39d47378e731cca345c71c8e6713b2276c4e189c51b86258c4bc8989133226a44dd89bd135a269c4cb898712ea25846888937129602d44a14d11925e34444984dc39cd6399c4a78951128a24dc6e189309ceb39d47328d171ce639bc71c8e6b1cce398c4df89c1135a26a44cc898912ee25e44b58963129e25444a189390022246c4904e6f9c7239bc4b24e3992b238e44ad4e759cca39d44d54e65933a390c4cf4e759a2e39d44cd4d17931a38ec4c74e759ce639d44c54e739ce639bc4bd897d12d625944ac8d1712b539d673a8e7312fd39d673a8e6512d139d673a8e6912ad39d673a8e6d128139d673a8e71125939d66818d01123139ce7328e6f12cd39967348e6512a939a67368e69127d39b67388e6d125539c66808cff122d39be7328e6b12a539967348e65127939a67368e69125139b667f8cfd122939ae7328e67127539967348e65124d39a667e8cfb1225399e7328e631249399667d8cf91221398e67c8cf7121d397e72f8cbc9cc332ec72fc8731971394e7298ba29cbb394c5d04e5b9ca62e7a72cce531739395e7298b9a9cab2e64729c869172d394600488dd0015393e00488db0015393600488d90015392e00288d7000d392600288d5000d391e00288d3000d391600488bb0015390e00288a7000d390600088a5000538fe00088a3000538f600088a1000538ee000889f000538e60008899000538de0008893000538d643a886b110938ce4398869110538c64358875110138be434887310fd38b63de800a9c571eec0054e298f72002a713c7b7001538963da800a9c471e7c0054e218f3a002a70fc79b001538763cc800a9c371e5c0054e198f2a002a70bc793001538563c8800a9c271e340054e118f16002a707c7890015383600587870011382e00587850011382600587830011381e0058781001138163a680069c071d2c0034e018e76001a6ffc739000d37f639b80069bf71cd40034df98e66001a6fbc731000d37d639780069be71cb40034df18e56001a6f7c729000d37b639380069bd7001c39280049bd318640014de78c2e000a6f2c5a90015378e2d3800a9bc316940054ddf8b46002a6eec5910005376e2a680069bb3152c0034dd78a92001a6eac547000d374e2a280069ba3150c0034dcf8a82001a6e6c53f000d372e29e80069b9314cc0014dc78a36000a6e2c5190005370e28b80029b830f9c0044dbf87ca00226dec3e3001136ee1f080089b730f7c0044db787ba00226dac3db001136ce1ec80089b630efc0044daf877a00226d6c3bb001136ae1dc80089b530edc0044da7876a00226d2c3b30011368e1d880089b430eb40044d9f875600226cec3a90011366e1d380089b330e940044d97874600226cac3a10011364e004839f00153646004839d0015363e004839b0015363600483990015362e1bc80049b130ddc0024d8786ea00126c2c3730009360e1b880049b030dbc0024d7f86da00126bec36b000935ee1ac80049af30d5c0024d7786aa00126bac353000935ce1a880049ae30d340024d6f869600126b6c349000935ae1a380049ad30d140024d67868600126b2c0050682001a6b1c005067e001a6b0c005067a001a6afc0050676001a6aec0050672001a6adc3230001356619080009aaf0c7c0004d55863a00026a9c31b000135460ee80009a9f076c0004d4d826600226a5c1310011352609780089a8f04b40044d45825600226a1c1290011350609380089a7f04940044d3d8246002269dc113000134e604280049a6f020c0024d3581020012699c07f000934c603e80049a5f01ec0024d2d80f20012695c077000934a603980009a4f000403880029a4b000403780029a47000403680029a4301540004d1f80a6000268ec0510001346e02780009a3301340004d178096000268ac0490001344e01480009a23009c0004d0f804a0002686c0230001342e01080009a13007c0004d07803a) (q (ReplayFast.packedGroup 6 0x3c8c436505381ca03b4717505182ca0564719504f88d21232826c1fb041a19b2825c2b10d7a2192824c59d10e1411e15482b710ce41163618862a08701a408250418146022c06c4f8b81e63e2c717503f850a04fc755503d8d8a1b04431815904123e4a81dc15f02c621ea81cc6bb0dc940de2aa863b0ccd40d642e810711520422819c85b0a2a23a4288501fa03e203c431503190ba018c083502f90c60834128502d862221ba785c7591e1540ae0bb8e32a0530d847175027903212ac43c502588ae122a811c7bf106d4086189886ea03f11cc43b501d821e217280dc59710b9406643190150c7a0834432501781a6222c06b5015849e218a809c6c10d76218c432820d049d40463d7900f891a21da806c5b110bd34b64318d2d1a56093a805c6310c6e402613d8864a00f188c314862f10be40160a081cca00721bc1718310a003217c0a6815110b63ffe29185e09ffb0b6c1884ffb90f20a942348f009ff31d0439e8e309fef07340eb8d451b6a38ca7fac10510b93fce20081cc9fe3061c0a18f4c9fdf02540448e2e9fdb16bc31c866e9fd70a9414e82a710f2219440b88449fd321e440b86bb109e21127f3c2f310d93f963ef87db1c693f8e438877f0eaa1d947184fe1849a218a7efc7e70fd238d2799c5c31e653f76390872308953f6e43388590c461b7a7ecc85f07a206227ebc7e10fba38d27eac32b08953f4e43182b71f793f460a285bb10bd3f3e43188650c623bfc2fa86b09f9b18c44324fcb8312217a7e4c55f0cc93f1e7cc84529f8b04e40a58f989dff218c77f86869f87217c0c48d97078a38ca7e0c3ff03993efe1b3886c9f7b092c4314fbb90b6224400b885a9f673ecc61f4fb19f62322a7dccfb318813ede7d98c429f6b3ec46464fb39876392461e4fb1990e393c6444f578bea3d5a7d2c863054a3e927d7c2a510c60a9415082a910ca18c43424f739ee6314a7d6cf7318a93eae7b98c569f53329c20f8ca89f4f1adc35d86bd10c621e47d2c46904953e8e7ae86291d2d3e8611688609f3f07bc1694f9d90be079c74b4f9b9c9a0eba7ccc413081638ca7cbc6bb0dcd3e5635788649f27094c4314f9190c211641164f8f90f213847b484131c653e360c5885e9f1715e407a88649f13187c3128e969f0f0bdc4364f8586be0d6c7174f838d6e1b9a7c0c6c10dcd3abe43288630c8a3aba7bfc5c902de218a7bec1a107ea073a7bdce4d080e0eba7bcc1d704ca3aaa7bbc74f0ea638c27bac86103f63aaa7b9cc4f1c9631427b8c59d0d3e1b7a7b7c4611edb20244304f058bf23c127b5c2a505a93da62708db709c93d9e0fd828504653d967128e349ec7051411586649ec31da47184f5f90be04e40ac8e969ebb07b4315885e9eb738042b58dfb10c60a947acc84310f13d5e2f88e349eab21847a9c6310cd53d46030885a9e9f18c43354f4d90be061c0c48d3d1e9736b47194f49807614ac42d4f4790be3d161eb8f438086061a7a0c7d3080621ba79fcdb51b76114a79ec7df0fd20f4479dc45311a2113279ccdcb1c613cde3af8e309e6b3a140a282290cc93bfe77f8f338b8e38d2798c81510853cbe14e82b11d4d3cb60f5844a9e571d444384f298e4621c2793c71f10dd3c96049822c9e470f441e9885f1e4314bc2f04f1f88b2118441b4f1d86d23c6e3bf88709e3305540e64f178b2e2174031809102093c5624f882110f13c4e0cc81a11c653c4643c8813109e211471288369e1f03ec12f81d69e1b219440e85810d5d3c2e42e875b0eae0424784c06910dd3c1e27388789e0b17fc0ce8e351c9e38ca781c22f10c13c0627288789dff218c2e186330d0d3bf62ac86649df705941284ef990ce047436f4ef78dbe219a77ac2f910d93bce67a8d049de333cc6824e839d06306a777ce8318313bb67418c169dd73a0c60a4d119a222b82774cd1115bd3b9e6888adc9dcb344456d4ee39a222b62770cd1115ad39d673a8a6e9cf339e452d4edf9cf2296276ece7914ad3b6e73c8a549db339e45294e719ce228d276bce7114653b567388a309da739c45174ed19ce228b2739ce7314453b3e7398a209cdf39bc5024ecd9cde280a735ce6b139d3b2e73589cc9d0f3a1c4d94ec99d0e26c2732ce6513453b1e73289a09a2f345c4c94ec59a2e2642733ce6713053a0674089709d873a044b74e399c72257a760ce3912b939b673689349d7f39b44994e639cc6248a75ece6312413aee67b890c9d7321d44114eb790e612ba75ac87308ed3ace43482ec9d6321cc1094eaf90e60842756c8710efe37b44828e309d5708c44304ea990b6004c44380149d4f1b9c4334ea58cf20942751c01b10b53a863188e9d1d3f11a44314e9d8c6218f474dc25110c53a662d886649d2f063c42f4e9590ce0a3c1684e93815a024c1ae80d69d2317142e58e349d1f0b6c1794e8d815600c406d4e8b882210647194e8990c2024c1174e83982239046094d1195a638fc56a4e739cde28247398d109cdf39ac7378e829ce739bc73989d69cd73a1c73589b49cdf39ac73789b89d0f26b44d78e85812e21742b0809910b53a0e4e989e913d6370c4e64e6b9cd639944d24e6b9cd6345c4ca4e6b9cce39ac4c24e679d02399c4b94e8192d625b473dc06b10ba14dc033885a9ceb39e473a8a5c9cf3293c7228a509ceb39d47398e6f149628e473f8e7913da) (ReplayFast.packedGroup 6 0x21928f8c27910c947be13a8864a3db092443151eb89c221e28f4c6b310c9479e3728866a3cb1b8c43351e38dc2219a8f0c6ab10c9477e3568864a3bb0c5c43751db85ea21b28ecc48b10ed475e41f8878a3ab005442d51d3831a217a8e8c18710bd473e3408862a39b1ac443251cb8cfe218a8e4c68910c5471e3438862a38b1a0c43151c38cd621828e0c66910c13ad68898eb4a37f39142d551bd9c86153a8ddce4f0f4146e6389886c9c6f38dc28e51b79c7a04528dac4e310f146ce13b8864a363137c43c51af89d221e28d6c71710d946ae726878e9c7738ec03a51a9859e219a8d3c2d310cd46962f4885ea347125443b51a1891e21da8cfc49310ed46761668866a3370b4443351998bc6217a8cbc5eb10bd46562f0885ea327179442f51918a2a216a8c7c10910b946363338860a317199443051898bce217a8c3c10b10b94616086885ca3070c544374e479c8e0d3a8c0c31910dd45fe083885ca2fb006442d517b8026216a8bcce3b0a7545de38a886ca2eb1c444364e1f8e1e21b2715ce2b1c3d3c160d48f049bc7080432288629bc321946f08de30d6145ce0e881cd034206646cb8e32a2e3219c2cb86e4a2df00e4068516d8e42200a78ad0271e2a21928b5c86f06260c441978e62a2d31eac3d28e34a2cf3d24294904110b5459605180ad1c5d3a3e4368363065600e47475163853a0a948b0c865102e21e2873c7e30fca21f270fce1f21cd42ee42f868f1e6617a2889d1132175457e42f83d1030d38fe71f81dea2bb18c480c4e6d9cda2522867d0cf15cd456e8678ae8a2b3433c575515796722cf28aacb39167d454e59c8b3aa2a32d845b2514f96c22d9a8a6cb6116c543368668b74a29743345bb5149a19a2dca865d0cb186943268648c5aa18f431c64150c5a18a324a861d0c3193542f685e8cc2a137426c66550bfa17e336a8a3d0cf15d945168678aeea2872ce45a0514196722d0a89fcb39168944f65b08b68a2772d845b5513996c22db289bd0cd16f144d68668b7aa267432c61b5131a19630e2897d0c918b944b68648c5ea257431c6425129a18a3252893d0c3193944968678af0a24743345be5121a17e337273cce7914d9447e85e8cc4a23b426c6664e759cea2a1a88dc6230c4a112a790c85f0d3a3c8288cc3c702ca063288bc137029238ca88acd7b1aea035a889c46b10ed444621284291c65443e034875710dd3c263e587c71e120732886c043008a1c3a885c06908120732884c865015a08fc883d05304f5441601b885a9e3316dc2d8885b00c23c62881c5b710b537ce43c8df31bea210a880c49110ed43fe2e085af1c6943f63a38870a1f714a4298885b21f3024406850f7891621da87ac6290bc143ce430866b1ba21992878ce1f1c6943be1528878a1db026c71750eb90be061c0a48f4ca1d30a7416950e79bc238d2872c5b70b6216ec42d8061039d438e319866ca1c338ac71a4e999d32218280fd01f09a6211a86fcdd11f2943766e98dd51f29436e08d90d98126034286bcf911a823c0a7ffc85f0d2e3ffa86ac6310cd9434e289885aa1a30a9c36588629d9f21dc1eb848a9ce716d42d88fa09d7b21bc1be905d1cc70bec181887a9cff36046c5810c9ce335f46c3810c9c73047c2cd885c9d03374c7184e7d81e238ba734ce6913c939d673a8e799cf239f47358e871cca345c7338e811c7239b44a489431ce2291c51c8ecb0172270a73ece7d1cde39c45238e7f13c939f67388a491dae291c73e8a1c9cd339a46e18ecb13cd39a67348e6d129238e47408e671a2e39947438dc3139139b67368e631d76242c4848ebd1236222448e4e719ce239cc76689f713ea3b3c50788b51421433e5718f5d15c943368668865219e219c5b882a316dd4336866887916e21b245b750cf96e2412c5b750cd96e2411c5b750cb9862391c61950c9a19221bc3ab8870a193432442e838718b143263ae8c58a18f31fc7268c80a18b324483f8c8ea187325c7288c98a17f335c66c90bf2183207c43250bf99b2409c66b50bd997e21dc7b78cc0a137331c664909b2177407c43c509ba13621da85ccf991e0d421e0349086a16f05a40b0887aa16b2e943778ba6a1672ee45dd87070df621f2858c3cb20a142be01b8186a15b029c055887aa15716c42f050a9a0a23f2a806d00d1e45429e3428862a14b21942be863b1f29428e294885aa14310e422081d0a123219435b9090a13f124c23490789bff37fc718509d8c6e0834431509b998e11ac6645099827a054c7cc50978cda218284acce719d5424e2348492a12318c47ca508f90ee11bc247508d9012130441b508b84fa219283ec09320f942260ad815710f5421e20481d0a10b05740b58e32a10707ac09f81d49b47113c6d1844aa10329c42e48a72a0ff0f4c43b507d8086034283dc50f10b541e643c901f20e941de71c8e80a0eb211443c507390c207ec81f5071974a1bd45d3506f8dda216a836c85d1fea042404f9052a0d715a42b58e30a0d3073c46181d6a0cf018c04e8ff4a0cb211c43c4f5d83e23d74433501b85260a6c80d8866a0c7210443c5045813a216a825d04b2089418642f85b30a52178282fc44f089636dc6d18e32a0bb21bc18a88910631416e35d86c110ca07ec4314fc98b6e3f2282cc061027a073282bc6e70dd2047c16a505590c202347814f23879e))) (q (q (ReplayFast.packedGroup 6 0x418a844d089216e38ca920c76d1c6148fe0f382d4a47b219491dcf05239948e66b58e2ea42b2f2c5e39213242948d67829234a42b2f7c5ed8bf517e23b848ad8c25184648547608c731cc948be917885ea46f064471952358c624732919cd451c660f146d68452a4631ffc4008e1ea45f41448e9522d807a216a915c85f00860f548e84dc590da147c8bb8dc521a548a61ae91a0a44f3c6c6fc8eaca44b0d9443b5223866621b2733cf3f07de075285ecbd517dd430e5ea8bea9db72eac5de4ec59d8a2f0a72ccbab1785448e8918e58a293452472c4e55a2463952894d1491ca945565859154a2a72c2c8a94fb19f622be2867d0cf15f143165478aa89f572a3c5574fad94ca29da76cca6514f93b467688ed8a28f451c762cec5219b4334891d1231ee73dcc7d68fab1f633ec47dacfb5218a44a476d90c31cd242f2874d0e910cd39b67368e669d9739b47654e6b9cda39aa90bce6d242d451e73691469d8b39b476250cd9cda4332891ce6d22453dce7368f729f5b39b47d64fab9cda3eaa7d8ce6d1f613ed67368fb4a18b39b486251299cda44a276dce6d1db5430e73690c2a17b39b485e50779cda41da88fce6d223d39a67368e68a4431fac2e9521f904e209290ec8270fb1486e15c84b0a4330ae423d4e6f88f20bba735ce6b1cdd485e73589fe9d973b2c90b5077a0ee27ea88fd11f13f5399e73389faa42f399c5004e699cce39a2890d12119c5345e68b8ce29cbf32bc72f4ebb995a397a763ccad1d8d44ae8958ca49ccb39946525131a2623aea764cec91d7548568988c6a9d072fec7414e8797f63a1a909cbf91d0d48465e78be2a41f2f345f1520d979e2f92729ce53176d44e67298bb4a28b45145da513fa27e44e28a5d13f22953ece7d9914aa4172c0c58d512796062c72688cab91a21432655c90c89ceb39d45504ed79cea2a7a766cecd1dad39be7379126a0ef41dc4f04e679cce278288fce67223d48266728cea9d7f246c75f50c1923a3afa88ec91b22393b0e48e911ca18f431c6515133a2663b0a75dd13318d93b068998c66a197432c6324ec3a19631a2733ce67139139ae7338e6aa0ef399c83b512199aa448268bccd3224142fe66890be9cbf32dc72f4ec7996a397a730ccb31cc144ae63c912a9ccb31dc8955131985244c2764cc2722613a0e6078e829d0f30347414eef98163bba770cc091ddd3bb66038eeca2b730147764eeb98063baa8accc011dd5451e8a38bbe9d8b3b145d651479d8a2ea2729cb951ca545165c98e529cbb2e4472e5125971e397272dcb8d1cb545365c58e5a9cb32e2472c4e57970e3962866d0cd1cad39565c18e569d8b3b1472a50cd9d8a2e1289ccb5f2271452e5ae9138a2772d6c89d513796b244ea89ecb57227944d65aa913ca29f2d4c8a7515196a2453a891d12322a145265a691509d8b3b148a451239d8a2d3a89fcb37227d3ece59a913ea2832ccc8a04fb9966245028a1cb2f22853ede5969142a2ab2cac8aa5157965245527b9cf7322ad454e59291569d8b3b148a94f73964e3b167628b089f5b2c34762cec515ed3eae7628afa9a232b3c68850c995a23442774cacd1dd144be5658ee89dcf2b24773512d958e3b9a772cac51dc93b8e5618ee49f633ec477150cf957e3b8a762cec5219d3ec65608ec59d8a2a9a7dacaab1d8b3b1454650c595223b167628a74a25329e4762cec514c53b6e7628a669dbf291476f4edd94863b72861d0c31db53b6651f8eda9d8b3b1476c50c39d8a290276bca1f1dad449e50e8ed69dab286c76a4ed394323b5285ed0bd1da53b4650a8ed29d8b3b1476850bd942e3b1676289f89cd33b144fe4e6b9cd639a2765cecb1cd13b1676289dea23f278c762cec5138d41de76289ca9cdb39b483b4ef199de3bc284dccf11de13afe4848ebea23b242c75f4e5f9cbe4472730ce612135397e72f911e9cc3398485e512ba256449a863d0c7218544ae8959128a18f431c862512ba2563ed2863d0c71f6144ae63e912aa18f31ec8635131a26244b2899d133225d432e86590c8a26344c47d55133a2663eb2865d0cb1ee544c68988c4ca26744cc62550cba1963122898d1311f6d44ce8998fb8a197432c7d95131985e44c2899cc2d2265432e61590ca9cab2e0472a5139a272448a89dd13b226944f689e9136a29f453c8a55151a2a243328a4d149169645328a9cb2322a5344668891249dd33ba48a24ee79dce451a772cee522b13b8e771915aa19f433c55e8ee09db328f476c4ed194263b42733ce671d0d3b167628ec89ccf399c7324ec59d8a3b1a733ce671a2d3b1676289811d86251c7604ebf9d7e3aec48f5027a04e4302903d0fd10d948161b0886322ca0d7471781ff090640527f1c52f0a623a140684ef399da3bcc6748ce719ca3bc467888e719dd415e82b91a6a13f427c43b5109847244227f8cff110bd3cae7958fe29f873f0c74b4f0f91663c3a8b3c52f22cd446688c885ea1d30a048744f098f923c2287dc52f21f540de81b8860a00304fc8005203a072219a81fd03f10c13f267e48860a027412c8094f839f06219a7b8cf7110cd3d3e7a78860a4033a142b251ffa0fe1ec278bc5a11e2d47f624588769ce339c442e4e7f9cfe217280fc819203d47ee11788609f773eec7514f699ed221e28fcce4b06f547de7218086a3eb39441f451f384fe) (ReplayFast.packedGroup 6 0x39247bb53a98d761ba295fc0ab014e45946b892bea74f0a3c04992ff10e14e96466919ea73f07fc9cf4e738a6a463a822c5b3208a39ca9d1cba505be2e9a883d10710c94e8610f93a09a2b3fd468a9186a7431174110821b204e3dd47558865102e4db29cfc0a320293a568688e94a73b1adc374539b81a203646bb8d331c5d42e685c8878a733447427e8ebea72f02747d0539590de38bc97b830123054e4e6979014a723216c16d917aa4b304ec92c4d53a042354c81653078276368e6d19307089d4e3e684887aa71b1d243a291d9079e21b29c5c9f70afa27d26ecd1df1bb247326ebcdd71bb63e5292dc86d0e3e496a8e7c879239e4b529c2d38510c94e2603481d8a70f21dc88a835d201d4e167ab91cca70704fc7845381a586471a9bfc35d1c5d4df609f910aa693445c6d48e9aa5fb1eb497e9348a477205c91d537b82763aaa868d04721a14de695780d910da3d243908e1ea6ef14a470f5043870a410a9bac46f1d354cbe1e6932ea6e70fd49b8c1a103a14cae995885d0eb221c29b7c1990276075a8cbc85f232e46929b6c87908d207f485c4eff9b46113c1e49306a63f4c7c77f536b8d1e18c477f536984d247329b3c465201d3e7e43384fb1f3d4aa6432820925514d96195840108953f561e78fd4a6c34d8442f5275995249d46535363a5924ccc0508e2ea1e3458c14e90f0a6c316c485d535f983e3ca460e4e8f90da0f3c7475275a4ea3a2a9aec80521754d6e5dd88cb17714d665d282e7174d4d5e5798de315e94d562d69096a6a727dc2bc89f4a6a32bf4587534f94e64ba4538534d85fa21ea9a5caa51e0a2a8a9a4d07f21ed4d1e6308c631bc30e4c1c78e2ea62b3e848ec8fd1262943c68788de11fd6388c71a5345938602bc4e24ef580823bd29a1cbe9119e2f9a9a0cf371c354cfe0cf805b03a14cf688e85011d7d4cee43381e709f6467299cd07f23414cde5d286f3174d4cd63d386f12355476e8ed88c91f0d4c9e97b9326a6672fa45f3830b05fe21ea998c14122f54cbe1e38e32a65b218409f8fa0a5f3010c97c4e1b9c36418a926d24d10c9386e70d8f58a657219c08d931710ed4ca60788feea64f414c088532588e24052748ca731d2229c2991c8650fbe3f94947863923994c8617391aca63f1a3c431531da5ee414c8c7531b9e163ddc7249052a633219431d923aa62f219c27d81ef233942ee42f868f21763ccc8cbc8ed232d4c5683f9188a62745446118e5722b62ebc5f9931197822f5a987c45f20a54c3688e85031d7d4c2e8299302a613355443d518990be46244799194a60f36ec71953059fea22d40885303a03a22748c35301a32e23dc8c952ffa5d61d5c3ac904310dd4bf61b1886ca5f714a47a4886d25f30d8c06852f786fa0e0471752b59036204c95a50f19bc243c277ac32d1c754ab602092ac9ab721b419484512562356c6d08ef4a207217c7a480392206465297acbe906122f9a979d16501ad4bc64e1856d13894bbe4319165202a11d471752ed95fe2c4a8eec4511ab24772975c75b10e141560ff9054a5d33a447288f7ea5cf16f442d52e59c9238c2943c3d5250d4b8e0a390aea5c3010c7c280d0a5bf0cbc01f8e3aa5bb016402f887aa5b7205c41b52d998c21dac63152d79eae19048e652d59e6e3d62969c7c30f9e38d2968cf5723bd43468688878a587173c96152cf90263d62966c86f064e11446ac9180a5970e348db52c997d20c145f352c78de6387a962c52910d94ae643792b92582232481052c38b9a38d2960c86f230640b416b92b8a57f40848168d1f1aa621ea95ec20103f6478295dc20103f63e5295cc0ab014e398c8b251119952444465352b78eae21ba95ac87905422192959c0912206462a958c415081a38ca957c0d7112a0362956c03110f54aae0489102a553066484552a7880221ba8e7d1cf1baa471a952cec71a2d4a8e5d282dd174d4a8655281a315454a7e40d87c1106d4a763b88f58a53737446e590a6a5331d5c437529790f2218c43288171eb23cdc32190dd214d40be74e902f10c94a56158902ea52721748299186a5231aec82d886505623a6a947c5ff0bf238d27e8cfd102a22182795c3311e554a36291852f10b63ff4436528b85ae391a7fec86f06563ff2944c3c3250f0cac228526790e23cdc93352859eba4a0a793cf2710d942c643c904723d53f9e436832b1fcd42a6446814b21513e26312861f1f1242c48e85283858e3bda940c943008a251293fcaf3213a2bd293ecca91d16329a93dcbe917ce49ac38d887c9faf32a47eb8ca6a4cf499c438527994e6059c5385277827e05140a0918b0ab2216a815c85b1cf601a483d86f510dd3cde3b28f369eff3dfc81552759c8a3f7a938c13b24e249ce6d48e32a4e304ec7a58e9aa4df02f480a4ffd90de01947fe526d93ee03bc4fa526b97d21c745f3526997760bac5dc526792023c6a7fecffd10dd499669e902aa4c7388471a52619fca41e292fd0511f79497675591d31a8e3d2a92dc86d0a4a1bb470f525983fa3aaa92bce8b20c549561e083c91c65494e42f87ad1e414906630924118c549466548fdf194d493e7ef8452a49339ec03480612491493671a86390be24732925c13f0399492683d86ed10dd49063b79240a48f35ec7c95245827e08ca919c85f03d6075491991d2a4870b947cd50b79fca)) (q (ReplayFast.packedGroup 6 0x217c9fc8e7710ed4d263828bb89e9704dc0a48dbb1e964d22951c86308164a8a71cc28127bd4a8e7cc905103fa3a6a9fcd3f909f621da9d3c11b274d4fe641893f8a6b34d64951885a9ccb31cc73253f990ee21c49fc8e3927e6218c9f6885f03ea4a748d482d527e221749d3828310ca20cc8e5529d90e24fe471c93ed10be07d49f98863253a37e442e93f51ede473c43291cb05224ceaa00d15f1b3e3d3270cc879102e4b528e5c86110be1b747aa8faf8b7e16f49f0d10523a1473e9fa8f6f253a37e442e886121a21f44437887127f238e49f6885f03ea0a84141933b0dba473c8078d6906ba414c98180c51e6a457a8e7c871105a473a87cc03721f1473e88987751eb14fd694e8df910ba218486887d110de21c49fc8e3927e6218c9f6885f03ea1f3c3e193f510ca0a84141919f27d64cec8898d750dba0d848299303018a457c7e58f35258620a440391cea7eb43443ea87c903ea114c438919f2226135c43c88170eea3d626fcc75910e142be7e290aea53b21c49fc8e39274e1d6442e53f9a7da217c9f987d110de0cac43693f910ba4a746fc93f502364e9a6fcc85f27e64fe442e883303ea218c6fc811b27c137e608d93a6a7eb43443e8886f066220b443887531e364fcc43193ed0656217c0fa87cf0f8621849fa8f771e6e37ec6fc8df710f20a847d7924d11f2472c9618e191f9601148ba53f590c220b441993f310c64fb442f81f50c6a4fd4a0082830d1a046c99d529d8faa1f240fa845310c621c487e90ef02364fac9d391131ede4f8486884d7105a4a729f0c86127c20b54346828310ca3d3c35b860d0dd14fe63ac8870a7e721c49f9875910b943be87e900ea7e721dc27d885f10e207d49f98857109a43bc9f053f390664fca70bc28327bd4fce41693f310c21f543e493ed10be07d443b84fb08a621c43e787c31c2e0a0c45b88650ea64fe48d493f708d2102c807919f27fa1b54a01940190c2217c8e185bf0b7a474401b885aa7fb1f243e8886f10e24fcc70b828310be21dc27d88b703ea1f0c3e7875327f246a43ea93ed08a64fdc20f93fd08d2467c8078d69065621b487e841d08161d64432886106620c9c92693f51eee1bf4a008f1b1bf61da43b187671ff6500c8e693ff0c0a181c300869b0d1a463474294051f4a03640b38045006e45dc8bc885b0a1238dc9dd54058156029c8b292dd1cfd500e234885f1d4245748288d9f017e4742a00c46910ca218442f81f50dba4ffc750915d20a202fc6cf915ea7ff473430291c2a7fb1d4c43288610f9e1f0c35d924d27ea3ddc79b93fb901621229fac86527ea21829fbc86510c221e435d93f724994fe6432886121a20a94926887927ef386c79b93f58c7637647ca86051b9a463270bc11b27e621843ea87c927da217c0fa887709f6114c3e8886f065621b419887cf0f864f7c16a8f6b21a221e49268f3d1c2e41d483c8e21201e43f48ba91ad008a23a48af885b2152018c1738db925d640829f9c11b274d4fc63ac8870a4ff2bcc57a927f0c7a21929f7c63923854fb642f83d110ed39de0fa84fb1ced471643191c911fa47128c0d05d2306460473d907b0de6216a870ce1b21c2418a9ebc71f27ad4fae1e891d8a7d30a4478c53e799623ea476351ab8f5620148d553e597761c045dc53e390c618c48e44f7f9efe29c29f0d1a7116e46a29efc29d05a94f76030885b0b6e4922786c8650c623c329edcf3323254f661418864a7af0ff44374edf8d6e1aec4318d1188d221e28a3c44d08960fe47cc53379fe6074469f8efea60f07440a79306a42b35147a553af8c3e0f4442f53d183ae4f440e6539790c205349cb4feb9fd64ebc90a5133a75e44ca940d281266e451a866d281266e43327b9d281266e3dca7dad33725023ed276bced71a21432676b90c89cdb4cdc7364ecba66e3b2a83bd33720ed447e99b911e9cd34cdc7344ed9a5023b62735ce6b1dbd485e99b92169d934ebc7645123a5024cdc8914ec5a5024cdc7625131a75e44c2895cfeb22553eb69408fac9ccb3fac73250c79fd6431a760d3af1d81432e9d790ca9cab4cdc9408e549f634cdc9408fb0a7ab4a0453453d3a50229aa73cce7915094e5e9cb8860a7a336d46a58e32a08b41142d88860a79f00d443d50f1a1a23ccc87888629ba7374c7028e309dff3bfc22553cd8a5214b48af53cb86ca481a9e4c75710e14f1e23088769e8b217c39e8f4510d93d267a4804510bd3cbe82388790d821aec4318f2f10c949ce6db9272a78b0f3c87b53c390c611bc6d68e9aa6ef21b43769376a7833d2401b9198a77f219c34c9202a77b0a3c0499186a65321748c7932926094eee2f985ef10f94ee603183851fe94ede24d837f098d4b1e4368529258d3d2e6dd8f4a9aab35548d753b588260f142295237832a48da9d9d1d51d52346c43d53b1826a050c7194ecd9a7e38ca73bc3d108953ff69538ffc9ceb3a14331932c9bc7081c6f188649daf39e476b8a8b151239d453888bf14e539ae99b8e6b1422283c73b8ecca6872ff49a18bfea75f31149d7886d244a311a9d7cc4521fa311a7f5cca11e82327a73cce792503297c7e88a60a66f251499b886d2502217c2988942a66f251402389429ceb2a0c73a4ecda42e3b32951d2a3266e21b270bce171c2a3faa9d6c363201d4d2e950934b10c94eae078857d1c5e) (ReplayFast.packedGroup 6 0x52de43c838b23614f5e9eb8fdca50751847ae9282a96b18ec33754b38dd2479c7ae82d4a963217c0f5922aa08f0ac482388630d9621e2a57c86322ca405277ecefd10c152b601b80d0a447488c42f54ab82363be2a49d49321093cbe15e8f5d1e5e3a9aa54d461057e479a9ddc06927754fce0b893f29ca72c847358a7f1cf22a5c55b912f16022c5c7dc91371dae482c7d991251ca62ecc90b8ed327ea29ec5498ab3225a2bfc5898fb7226a45345d88bcb241a39b47688fad1f563b8c57e8b0f22ae454472b8baf178e2f847438edca447445c91751b9a37221b28b0c46903f64582a10c41b28413ca67949222a94f01a47f954a590ee0f5c80751b5808603526bccf99217235e48da54a38f9220daa50c74910e15026a048866a93f451c7cc88d108a552760f78ff2a9374f1c8c55499a2ee23b48d6549782364672a4ac75910e1524e72892c2a9234e143ef9078a91f3d749d791d0a91b215c77b548ba226120c76f846923a64e069c08862a9133d740f38ef6a90f3c4c0eb5485a3e636fc804548389e221e2a40d08b1b1647caa3ecbd326b62f4283dc6f320f551cea398864a8eb0df41c09474a6034ba4980531f8eea4382925cf5d0c4618a442f8069249551dea30947710de4c7ca3e885d00d2024c9758ff4a8ff21740498361284551f698f829710b9382e4328e0b10364e12a3dc86510f23fa4a0787e91ead35ae42e80e701e24bdc7178d6b1fe951e66d78ff6a0db217483692f70702023c985531f90ee4c7c43894610b2e4c5a98fc28d10ce165c4384fcf9f9e344640d88171a224c7aa3bc75710e151d68298e2f10ca039ca39c8170d763e526b3c6bb1c3151ae6c18e5f28d6359c0685471a04e4022a37c85f0a4a149c43683d723a151b64368363234143b6789908a9a5712248e84d7b9e92400c6bd8d2b01a135ee7a4900301a235ec876546b9cbe34ba88ad11506ba4402837c04310da3d2401b906f20f551a601b9467a0de4432a32c04301a534be06c8d771a5d397e01b8f492329431e8638e5e9cf339e454e53d39cf22a6a735ce6b27a5518e10681fb2319518608e885d0b320484433531da63a2172938cd9f24e14eae07393aaa5231b0494850a9a152217a6e2cdc510b54b9e04992e69e4b3c9443051cba39621da9b3c4f126cd517e2798f6aa7734ee442e537d85324df292cd25910c14b7e0fb92dea207010c88152fb8a464bea821c29b208540ae030902aa52b19d494a4f5ba1a23d6a8d5c5b923554c0e981885ca61b4c3442d545d8942131aa2dd09d21154c06980885ea8b311bc71954578c724632a2ac8171f29514e12291a0a8a321dc42f8fd907a20914807542597ae2f64a128bd2a89f06ec0e2909908a5513635d9434a89746841228fcaa62711a4a2453d5a892091c80b4edda42e3b4c76e93d510c62c849a28fb71cda44d4768914d1db2502c5d88aad178a3b8c5ed8afd17ee2c3c770915726263992a22c8630d6e51129b5d36b10c551269e39100a88f46d446391aea88b18c47005443a886219a8d5c7cd0dd646aa7b0c7611ec1510e314943d8d323bda85ad359216a21ba7a1c85f027e3d0aa11d42310b936667fb8d990399446e225911b287951069e384b5287f409c41b543d83f2219a98dc75910ba0a2498d4f6d8896100495b53c7a78e3db2a1dc8670b3a50e643386b723cd50de31c8e34a86b21e48238f00a867219c34a86c123cd50c63ab886ea85f1d5c437542d80ca074a971d2e310bd50ae5798de315e950a60a4846305c23e6a985c85d050e4c2a8e4c8791e0223848d84d7781a235dc06c4df990c607ec6fc5427a84e112a92fd25f10c53ce67008f392391509e4708450a5cf2184742809125ce462a8bec88d22f9504ea09885ca84b2f449ad8edaa6bf2fcc777941726bd508e1439292a843107443d51b9a37223fc8ba4ea990b63aa48bd91d5006a346443d53939a6e4e4a9afd3e726be308c73250df9b9a437aa0fc0e71cf950766db8db923f1506e071887aa8333bbc7328c23282f456c776934317d9505640d8e34a82746144598ff4a823230430a506d90ba0a1c836540f90ca205c8e64efd8b7a3bf2833d06710b94f2e43b93cb23b13cb62008f2ca7d74fac43b4e75a78e39d2697cd2f1c5d4eb69d68876a81b38747109074a78b21dc1b193c4a8172a4c54a8a8924f23eb27a2cf4510ed38068e38e01239150260f3919ca80f36bc6d68f06a7771d6442e4f85a2ca3e140695179909e4b6a7d2c85d1fea40741c19052a0073d240694d75a3b235d48cf4ebd815602b405180a710de4bdc75e8063200645927b7cf6f233d35ce7c78d8521714db643c846903fe07f49b68e2f1ae63e3a9dec85d02364ef2898d21317ea3b846128bf122b6308c8988bed22b23084899912b18de31caa02d2a308a53e2e4fb89f526a63e2c43253ff9cc2500e63893fda18e32aa9fbd33317e14cee42d90c1001a3b0a8e7c9c3014a2712720ce4110f94fd676e93d4a6cf0f049b352d7a5ae21928fac301094a47d26fcd16520293fee6c08d7d1ff5472e1e4845d233d4db60fe887908d24db46c28f8ea35340bc8e1529d9c3e4b1c9f6c2e710b54fce0b68e32a75b0f3c9d652ed954a17dc5515357a26e44ec5a48fb726ae4bb2732cc2522623b047325349a6922eea73bc5230a5e3a3c42d52d7a5ae38d29fcc7c90faa)))) (q (q (q (ReplayFast.packedGroup 6 0x56c20d93ceaae70a24432557188a63f1401b915e9f871d14436556f90ca55bc8835563a18a395c867952522a62f1c89495629f13217c7af8f891f8605ec85453a990a24ea2ab7c20b1c5d55b68ab9544aad721e44268e18a94352848075569a3e2352c8045567827a066483455659eba187ca94500580c24012ab1cbe12ac339645ee942517ee5582860d0c110b555867419418a5cb3c4c0ec54df93ea554ca6f92e4a7ff31cc9ff555fa9be38c2a94c0612a523f1a802c1eb20095576854922ea97b217ca9e94bd08a5556e8ac95229c47429c71193e2a9cb539484a5559a29a546aaabc86710ae50eaa7acaa5251e2a8a859c86d17a242cca7a548d8b3a5232aaac87708d23dbaaa9c9f7283e27d2aa8c86710ae3dc2a7acbdb29e9342e42f8d0b10b5553e7719526a46b219435b9234aa9b16b49f7554b909e205c6ca55499b0e362ca1a554788d2403a7e3d0591f8d55168a895439cae5492aa0cdbf24a9342e0168d0aa01b0f449d7900c9a173a5c6858ea2aa7f3c4ca9d813d20d154f642f91d3111a3f62a9dcf131c660fbc0e855398eae21c2a9bcb051d963b4c9fa8e6b152e548453d8a9315663ba4a8e8b1721923ee489f914510ca2d2493692a1226e39b48928ed12a323eb490890b4aa6b3eac7719527161e455c89e914d2a363faca928e572a6745448a78b4722a64a8486290ceaa633ccc79c552f88d23dbaa96c061039954ae43b84fb10cd54a60a981cca4171a848e14e539cb22f74a128bf1282e2fb4a8b94eda2b23b04a918c73219631c4863d0c71f524ff293fd41f23d14d467ae862903ae050442f50b5a16a4d4291cd23924fe53b485a8e52a84b42d4a1253f5a9da4fd276ed27f29da42d491c8edc9ccb48e47325131a47244c2940d27f29da42d494050cda4fe53b48664f73a4fe53b47b94fb5a9da3ed2768d4ed1da144e685a91389db742d476d4ec9a4723b22891d27f29da448a762d27f29da3b1272cd0b51cb1395693f94ed1ca9451685a91449f6353b493f8fb0a19f49fc86750c9a19249fc9055127a4fe43248935527a4fe2bf2a92d0b5175d548e91c8c209cf339e455a4e6b9cd62a02a90ce79156d547e93f8afeaa3b49fc580551ba16a2ec2a8cd0b51765545e91c8c22aa2b48e461255139cd629fa838cbdb17822fdc8385511a7ca4c429d2d3a52201543e7e891c2a9bf27dc93694deaa1b05048e8550b9e262192a63c7450e923b3c43650aba156217aa3ec38520613fae91c8bcb178e2f845fa8ee11d0639947f58c2328fa531aa84c327065e40eaa83d051248d54160fd886101263aaaa81c1491e4943d687a885eaa03046477a54ffa096478aa7ec1fb1d1153ee6ab9182a48f491c74d54f9812621940fd8e9b202a37e48848d8101da45faa7bc87118de4b64a0c5399a19239ac73c90b529da49fc55a912f16022c5c90b8ed327ea2a0454b8ab1225a2bfc5899141226e44945d98a7b15262ab47718afd161e450c89a914d17624d6c905914b2272484442d8e6d1da23eb486290cf22aa454472b8baf178e2f6c5fb8e8328322f5c5e08e59216644a49cc8f729eff3dfc539506da8c21674749906ca9eb2f04838cbd72831527e278949ea83348e4a0c535980d207429e9c297027e529a76bc59710b21ba2a15ce6b29da49fc85a923914fe2a5c558912d15fe2c4c7db8ecb1da64fd453d8a93155a3b8c57e8b0f22ae44f48a68bb110ca2d2493691511cda395c7688baf1f5a2f1c8628bdb219e2fdc8a98e83225239645eb941997e6506273ec865040a3e2e43280e5201139a67348e6d1d7e27dc4fa8f8b1a6a39f442e51dba3b621b2864ce79219250ac4328ed725da2aeaa15ce792542432273cce6b1cf229fca15886327a649e4544542b9cd639e453f93d321022a2a93fd27f2856218285ad0b510da4d64838886ea1932ad486454f3a3a23d7c99754f190e21d947565039a072219aa77c5df008a47426d1c1cd03a234fc6d14e6b9cd653b651d946114714e8e7658ed31daa283c9368e6ca6a348e4430927f160a2ab47738aff16263edc89a914d17623fac5d78e5722a243148ab8ee526a141c683893a310b553ae06e8e2ea9d32ac45598aa5152617fc7488a7a9ffb4bac3ab8ffca9cf3ca470f54e5a7ce345aa2ac8650d8e5152761d35f1a2d438e43085ad21c54306860800f1d85538e6308f6118c5538620093e8a9bf160443254dd9dce4a84556535b97962f7c5f08bd126b62f129f4c1ef27d1500e76090cb18e6500aa6dc4071e253c8642f87ad0c4216c479054d98276053c7198f990782114aa6bcdbf03a54cd640285c1266953568c18dc103a54fb637993eca9a70fac1fb8e329b27364c6c792091a2e49f47635239983e3ca460e4d2d9a5a48e2a68c7cf2499533e8ce82d50c3e434437454cd8dfa38d29cec61f27394dee101937a9e4f0f3c2008f26a93b18a434986e8a60f0a3479481ef08024c1ca4e54cba22641fc8cf528b86be0e0494554b58b6e1554a5a4d95920620da6d3cda7039a36547fb54c9a8ee1ba2a63cbc122b62f745f854c5a0fe4762a61c867109e480aa60c1eb0816114a7dfc4530896355c6d4887b035638ca87ed0fd1f7d3d4e3468f52a94b21dc1b194a4a97f4bac2c79184a72303c4697522da45a4e42a5ec40b20a152ee4318f93118e3f82a5cc8650d6e18c48488e2d23d1) (ReplayFast.packedGroup 6 0x21c443c94f11e6e3ca4415845120ca108421182892ae948a62389228aaff217c01781631f95560e438958309ee21daa15d42b1d8d560e42f95832afe0f4443b5583a28e13ec43b557faa72217c742887725f221b4abf90fd0e7a52b47bb855510b555feabf887709f6219c27888791d0a54e442f92f90cb2192c885958310b615542b18f371eee561c432935128e6205c35d954b20c620dc7ac8e1b25d621bc7a08e251bfa5344034918527560d8406891a11e9235c48168f2922ee45d470891ff0fae48743d955879d0a442c975875728264eec437557faafe21da943d2872b0b0fe41f69050aaff3a14a9c885f25f221b4abf90fd0e7a52b442d85551eed55fe74295832afe4bfaac1c85f006e05048e8557f89e221e427d88672afe1aec1448864aaff3a14a9c885f25f221b442d855509e221e42b18f372afe3ddc724875710de13ec43392eb22164f841448865102e55ac70d9063222637f4ac088371c4a53449e991c30c7238d470786f12359560674293c70ca64684a398361283e01a48c2557f89e221e427d88672afe1aec1448864aaff13ec3be91e6a52f412c35d901504162192abdc879109a218c786957b252d55f643c906323ae2054abdc80d1c61409643b9573204a414aabcc55521e64b8c42d5577a0b642748e14d0f90be00bc06a8d0f1f9555d696e887b01d240d2a27c85f10da513c02182d91e994f3e210842325b955ce1ae836120a536aea56803706c234ba9f0c85f1fa223ac9f0535190f2444c43294731dbe3fce6e68e18a89f21b40218fe6a3d73cec3ab886ea643107420d92dc9f8f4b24a759332a9e353c478d51ed902e1dd47ac510b8eb221c2aa8d3471c86538a8a3c86710ae21c2756c87708d23ab4917556780c2559a69dd08923a53f161079014a6a74fd47698ed514224d4c7365467a95a519c068547da2b6545a8beced11f593466a098864aa7321dc74285572a7221bc2ac885b00c634648be92eb02363fd2754d4610b3a46728bec2911a315596329863925a64b6a68ccd192aca219c82588ef23ce16744384d1990ce215c438545ba8b62192693c85b00c6349469380eb1a32038c71782e322fa3aa29dcd48d10e152f640d9022aacb5594a5e511ba5d645fa82cd46125fd559614884fb03de046c16a528d8b3a187c9d455719b0e41269c98e2ea84f4bac8bf53afa33e35a480754bda97a54e443793af070a219c2ac885b11de15742a9942705361024824957110be21c46c7928d10f213bca468f5d2aca0f2482c557188120a6c8025427a97a4ebc43388ef10e2523430f885f1d0a1564477953910de21c4a138d8f10f2216cab883fd10ce403427b80630aae3d7488d829b08a60c9c19793b928fa3f1469d91471a3200dc7514d8f90ce16744289432a28f451c42d5571aae2219aa5ec8712a7221bc9d7855910b623bc2ae8553297a363c7ae95509b1f21bc43888670b3a216ca5e928d07fa13dc1c28d8f0536442c0a99058a51b219c42c9442a0b321bc9ac905910e2167403193371faa4a34794886d0e8a47b47e39320a3db21bc83f9255253a37048104d8f90de21c442d94bd10ce187caa8542790b6509c0f58d8ea84f219c30f9550a97b218c42f81eb10be219c438859d1b1e13dc7ed83d107fa112ca5e932190f2214479b8fc2a97b217c1e88469297a3ab622a919ea45b16749d455718b3a3f6a6c7c29b0282442a9d7c8ef275e3d74438948da91a219a7c4cf8910cd4ebe9d788670ab2216ca9c886f00c623bc2ae85531d0a363cab8885510e21674a21885f028248b443687210e8a3c6c75680371bee47448bd907f2641555e1fa8407245d535643783f529a955c6433885b10de018c200957110e2555c2ce88572986479c43c8edf09e2509c1e491ed089e47ac7b08fc2a3db100442d90991f32074c6a68d451a963a8c06091eca84f21c420084f11faa21b43a288570b3a216c0319529284e3f74a278fc31eee37dca4c900f05ce033c8bd557190b6217c0a083d1006e47426c7c86711de363c42a86231dee16744384d8fa75e363cab84f89909e3e5a6c7c8670c3e5544438557191de219cab894c30b3a21c2ab8c85f11de219c806953910de156442d887909e221c4aab859d10ae218c77b9571297a363c01b8f88a75f219c66f8ccf0ab2216ca9c886f00c62ffc2ab8a1111de15742a98e8510ca2d2493692171da64fd4438859d10ae3bdc7ae93af05123fcca21900726a2217c0d9922d10da1c843a280371d5a45ec9758e4905c6414c8184ff395764a8473c912f2a3a449c9b9886710e2215c84d859d29c631bc7358b7f1962559c7f99255080205040a6815310be2a24582953f293e49f454b8b1710f24824558914b1e6e50cc68b912d228a3f0c4318b211d8e547c2288f7f1f722c4c6d58a7b226e3edc5dc8a93224a44d45569519229a3b8c5e4951b2a4e48345e28b0f17c2455c74391511cae54945e08bdd17ee50645eb8ffd17a14ebe43388710b3a215c77b8f5d10b621bc03186230c3e4ebcab98f372866218c7e192eb2ab93f0e4388f2906563f0c78d555d90de55c48c18451205a36e4172955caae30fb41fc955caae7219c43288710b3a215c77b885b10f24bacab9903101be03a4ab85147883a3f14685887aaae3188c278861f10be4ebc7ae953d2ae2217c1f688d107f2451c2268f4d02ae)) (q (ReplayFast.packedGroup 6 0x3a14a9c92f910da1c8468c8f41105a01a4a09918510ca51cc35d8dcd01e24eaca078f371eee3fe41b080d101ae3d2401f8e1911ca132c2678fe7257e4684723907f27da387a7f3c1e102be065c71f4e1990da1c8470c90631bfa1fb48ba4d199d0a20dc03488171a31475e47493ed22f54016742900510e20a4497f500590e2560c802886323ae3f9c6f884f110f13f9e3e3886f00d254e4742858d1fcd37c6ac191d70f7e1f144338df12a723a1443288170d763e24a6192ff21be3d743f78775052e3ddca56884910b6202c47593ef1c69475e4388df10b1a20dc9758e850eae21bc034941310ca205c2788878a1db1e8c37e91749be313ec6f8521f85224bfa6f8c8711be213c443c4fe7a8260a241c0837d203a55cc9794df18e9e3a14a9c885f25f221b4ac18721221e219c3298df1278e16347f38f5d295a216c2aa8f371c623fe478d92eb1056392436b9413230a51cca0f83611c8e03443798f49221a45dc3f98dfd10913ae63668eb9243e1b3a7f3ce851f122194943d2eb0eae504c034886ea00b401443382912655401627d9583088e40144385455a21e4072695cbd110da2774545885f268a49e49cc54ad90be52b401b81411a55401642f9583087e10ec27893e110f21b0475386230fea4014abc8ded2ab9401643c8df10ca655742aa8dcd10b64014a2a555d90f2561e79b957cab07217c0f59582a28f4abc05192e0a00b0a248025583ab0613dc43b558390ee54e4ac1811b228e518442f8e8509e20f4443c9587279e218cabf955d10da3d1c0218363236a3f2c11c8245047e05948d08d9f250e21947f38d95204e0a248764fe7814602b443792f71fcd4a1ea30811b279e218c433954b25d63f9e828815902be21b40218117023221bc7f3928707da0b5c95892dd25714f3e43386c10d1a479aaaec8712aba1cf49e79064aabb54e4ac1811b10ce13c4aae868d0cb62c148a388790b1a51849e794f123ae3ca46f6811b16fe2a2c42f92792a262a5ca908a1113ba4d147658ed327ea29ec5498ab31dd2547458b912716423ee489f914509e221e443386bb169244dc892951910ca5374a8f8b131f6e44d48a6951b179648349e48bff26b63a1c825886f2136482466f8ccf1a2e0f44abf887125b231bc08b811919623ddc9f28bc5207a10b41fc83ed194e41447638fd9203e39941049458a07b046c5bf887910ce1aec5a48b211516217c93c8a1113ba4d147658ed327ea29ec5499513152e2acc43294dd2a3e2c4c7db9135229a546c4388f7727ca2f1497595211dd2547458b91271f7244fc8a29137224a54645e5920d17fe4d6c743886f2136482466f8ccf1a2e0f44abf92d918de045c08c8cb108a240f414482092b0a32a476393f702be08ecaba8e65259a4ac46d091d0a7ef4bac437885f07a255fc438887925b231bc08b81191fb2474c732846f00d2460c8168db91b4238ca9e7c85f07a2155442d8037028247428ebd5392b06046c8a3946109e221e42c6955d0cb62c14433868d0c96426c9048cdf199e345cac394f11e5237b4a30811b23ca4f24437885f07a255fc278887910e2045c08c8f3725d6475c432940f102e20dc8318f410c02114420884210832108c9e793b110f6460c69081d2a3af21c42788f7727ca21bc08d8b7f1516217c93c9513152e548450889dd268a3b2c76993f514f62a4c5598ee92a3a2c5c8938b211f7244fc8a294dd2a3e2c4c7db913b224a54645e4920d080221e44388f3710de217c1e8957f022e046422891d71692205cab59063222610442108423279e561443d9183205a095c12c8303203e405482882e122c9475e2288bff10de55fc438887925b231bc08d8b7f022e0464658885f226a4534a8d935b178a3a1c14495851952475c76391131cca3f2c8e8815f02b255d49668da1256139965ff886f008602e45e88bdb17ee3b8473295171f7a456c0af93f69f7b3ef44628fe0ab0b045c08c8421084655d2aaed58710be0f449f088712af2557439e8f76aabb046c433914728c2479c82588790d82561c42f83d127c2480c4329577203e4bacabc858d279253c44378f292aba216c2b195852079407e7ec80b91f255576437885f07a2018caae503d8236219c43c885f07a2114443788652afe21c408b81191eee3cdc7248289207a02e405d8fcb02be0914aba91a1081a500281ec86f10ca1b04825903d202a3e4c0af9575259a4ac421082e1203e441aac3c87910be0f44a9c811b228e219ca308e85278e19648f386c110c6561c436804306c6512c8da5587aa72046c43388790d82218c9e3885f07a221c4742958721fa1cf48d090650aaa216c9a8c0372a7a4a5e12280d4a0cb3ddc43855878236219c43c86c110c6518432c920310ca4f1c42f83d1279221bcac383f907da41447ec80cb0172423c81e8e32ab0f5184a9c887910be0f449e3811b10ce1b044319229279221bc9758b7f1642198c58290c90cb2480c5a48fb3228a2a2c93c9513152e548443289dd268a4e8c9fa8a7b15262acc774951d29ba547c58c8fb9226e4494a8c8b131f6e44d48a6951b179648345ff926d1cda21c42c68a111da23eb4abf909b2412337c6678d1725b231bc08b81191962561c42d855520ca444c41e91a119524a8405d836306c23b1c94b8bd11c5e4b2485a558790be0f4401b814123a141969e4886f1be2) (ReplayFast.packedGroup 6 0x21baa25cf131c66129c845528988020a1ca5380692512053c901c13b2a7535fe5fe8d7f240553f614394fca59b21e42788876aa5b0a5c7ae814d2a594fde195840108a147267388e7f239135f66be8d87230d51b683f87ad28d94e7e9cf8862ab0b218414b8fa0a8b30d749794df590c20a5c99654dfa716537a8ddd1bb10ce13ec43b53ef9d0a4bac2c6875710de01a47bc917e9c0b4cc49c454839ae240828ddc87709ee46eaac1cea711e247928ddd1bb10f2560c42f88771d0a520c702886310e237446c751bb89e221daa41c87709ee21dca4191baa5af21bc5ff93331fd5520e4279482a7cf219443c881725b64f9c3e187cf0eea386c96b51bb9d0a560c8dd886327de21c46fa86c11e8638626fac87709e221e2844cbe917ce4bd418582ff211139d618091f8a7df4fbc8dd886311f6560c430885f10ee3a1414b813f265a39d47558485090e11746f184f110f240f41028e651bea0b2c90f88709ccb217c0f588711a1e457c8e98757007e21bc034840103b2064c0cf8265242a1144193887b022e035c08880a925ed37d68dd886311f64fbcac186231bea21c281ec86525b6182ca0753ef90be560c43081eb10e24f4c3ab886ea44f2194aa5886f03d64f4a6face8523ca518470c51bb90ee13dcac1885f10ee46ec7028878a37713c443b4e1990c20a5c97f4df1a0b64792a61c4a9220d4c2e749930a9c0b21847428297027e41cc9968e751d56219422f954b1bc6416c40b886f28e6437c034858925d637b47028e3122fe3924a0f524b9eba555c92555799da64fd2a88cf5d2a214f86390916d1c3a4ffe8d688e922e944ce9648fea9de74a446db9050a7cf4b6c9fc9038a26344c45f693e722b2345ca918ef3212a44cc67092d927fd3ae60f28e3e9c07378c82d940eaa2351848f24dd18596487a6e6cdcd1ba247a2901cbe71fd542fe3ab886ea5ab21e486f92d49fe7219443c8ff328e53e2e43282af20123e2c07692eea7ff432c9ff90beab07560c901885310e15066a0c95111c6137a60308de8a407480c43b4de990be050401b950d1b4e3a5aa86c85f006e54327a1d4610236479a901c4f72405421e14d9086a8a7514c06a500590be3f2c45e8f8ca407480ca9c90050236219c43b8f4306c63a1442f804301aa1a344318871022e04643ab92eb10de01a4803c86f015621dc42f83d706c6010c80381e1117a3e3412291a126624ae496082d708b60c948108de920a14cc620383f520a1401e43780ab10be010c7e58e2d02be0fd495c92c105ae0c948108de9860e21ea7a1d0050236219ca30958310be3d0c6f491e50fee21c43e3886f27763d0443687211d0a1d3c41690071eee3fe478d8df722ea46b49f688e910b63d2499850078aaa437c42d8289200d37a6ac184471bd1475e436917523ae46b26f4d0050236480c433868d10c6560c7a187c910e21f1c43793bb10ee51843a78de90d7613c443c4f43a00a046c43392030cb221c4a3088370eae21bc0348f431c0537767658ed327ea29ec5498aad1f562a947d686a91da227dc7364de990be21946f4828926e63f9a701c68d10de560c43b844710be0f444318e031bd2205c27888789bd3217cac1887110da1c84432828926e638b401b885b0aaa3fe4a7884f110f138b642f8fcb23a2050c8284f43ab06401408d886710e2480c32c886d0e421a3443b865528c2217c31183d123ca3d0c716885b0282111c8e84e2da09620dc701902710da21c42aa8f771ff238b478d86151bee143428591769e87412c41b8e03204e21b401b8f4310b618542aa8e2d9c5a1a8c6f488711ff23c6ca788ddd1d713d0e43688711e9200dc42d85550a1a3ddc7fc91771bee3c6a901d20310ed4e0e14b93829a3343cc7bb520390be480c0218d19200a046ca30886710e2560c7ed91e729564a0c1b183d71e8e3d0c9f095791f96470ca618df10f8e1f143df87f70fde1fec70c886f10ca476ca1c863910c638d40b38f770e1246ec6fa92269be320dc3ab86a110de219403491db05124dcc6d893b0a9873464802811b28c2219c43895831fb6480c941885f07ae3d0c9f091c300863f2cabc91e729561c84a6187c50f7e1fdc3f78e1910ca50e431c88631c6a059c3a78f770dfa3fe491391baa987560c80288710e42217c08d946110ce3f6c94192031e8e050442d85631a320f5c7a193e1238655e402191e7209620dc8878757204e380c350886f29863fe443288791e360a249b988e51ec23fc48d85203ab064014a5587fd240538663e3886f00d21efc3e2828926e63c249c18fd102864ec48e18e4f1c6a18cc431905108de4a52901d5831a324014438886d10ee518408d886725063f6c3908837221e380c3ab886f298613c443c54c390be479c43894c31076219478d828926e63fe47f393e12af134662c690050236518468c8865240621e427888769a333464ac1900510e2046ca3088671fb6443c42f8877278e4a0c7428e1910f223946f891a12ae652b697590349be321dc4388fe726e61d5c4374fe7878e0f349d894869c33219c4388fdb221e217c43b93c723ce1b0443192eb22fe55cc3ab886f26e610fca53908f276134668028877023651841448865240613c443c500590ee3a14802921f10e14016438885f200a219c34688630cb2192cac18d1909e221e268cc75710de1d3c2c68ded25d6))) (q (q (ReplayFast.packedGroup 6 0x13d4a958878aa0f218c84591071b6a541a7c0cf8110cd422642f886317d22f9c84482ff06163e4c80f81e52159505e72c942517ba2fcc5f6941722b2545ca919402a747111421d9182aaf71b04abd88629fb7219c2ce869b1fb53e063498f80a23b1aec432828720b6412c431847d08be117494890151bf241442569108a5bf017c96f535790ce1a347c0511b9bae40ca8ddc46d234155ee237816525213f5e47d91e49c8b55cc80e5111a22239147eb53e1a7c221b2966d2cd09f621daab1c865168e53d48a89562a59b4b34abd88712376363c43151bbaaf654ac8dd92cd10ce1a7c2c6887710e2167481c88652a72218414b8e8503f63dd4781814d08be216c2a8855b0aea499e43892671eee21bc724806920a6446aabdc87909e221da978c13f1e494b3643b84fb25994b06ab99454a59b4b34a9591bb10ce4b0443186c10d264bc42c591e6a5e34b0458f92f1160e46ec966952b10ce218c36086932b1e2aecabd92a11cf244bca8e8b171f723a1443b8861050e4dec840951316fe333c9369217213627745088ed327ea29ec54c8ab1225a4d5c8929519223a337c9d1946123c640e44388c6f0c52186c3138b4925b232c427888df2412345c6e7806910de2ff46fa845d24fa3b1ca388a890bae40fc6f191c51c02372c83254719cf244bca8e8b1721923ee489f91452a26485c76993f514f62a64558912d2a3e2c4c7db9135229a546c5e5920d152651c26facb071cf244bca8e8b1721923ee489f914510c2544c90b8ed327ea29ec54c8ab1225a4d5c89295192a3e2c4c7db9135229a546c5e5920d1f4237d40a78a8924fa2a4c7639471955a3b8ca938b0f22ae454472b9525178e3fac5f095612252454c86790c51f5a3b4473694711385373e43892d91eba31bc58f8b0715764a8473c912f2a3a2c5c7dc886110c64204a89926d242e284476993f514f62a64558912d26ae4494a8c8e8510ee0a1c9bd8dcf08be117493e8ec7239e2a2409f93eea39f39e4897951d162e43247dc913f228a544c936921714223b4c9fa8a7b15322ac4896951f16263edc89a914d2a362f2c9068a93155a3b8ca938b0f22ae454472b9525178e2f84ab0912922a6433c8628fad1da239b44e189c5239e02c48298e2f22fe0df46bf4dcf960e2aec9508e79225e547458b90c9163e3ee489f914510c2544c93692171da64fd453d8a99156244b49ab91252a32547c5898fb7226a4534a8d8bcb241a21c496c8c6f1d0a0a1c9bd88631f4237d49cb814f151249f45498ec7155a373c7719527161e455c8a88e572a4a2f1c5f095612252454c86790c51f5a3b4473689c3138a15cc7bb53a3a5e24b34a95957b10c23a1414392ff10e151c64e2856f0ae249ea88ec4f710ed4b06978887710c24b34a95957b050e4b048dd8e851eea53f4471847d090e4474a30845f0b1a4eee0fd828710ce4eec34988f523ca411c35d94f8a77707ec14388672072479c82386c129f337e4a4081b129f1447643094fd08be3a141438f7510ce4bcc2c6930aa77f479447a91e6a6173a4c82981fb050e4c2ca11901d10de36040d8954b23654bc6966952b25e251849df93cf10c54efe2c692cd2a5655ec8dd886725e20a244389461277e1a6496088771e86411c27b911d01f201849dd885b10de16dc6ca957728e144765bf91bb259a54ac9789461277e2d24433911d157655ec9508e79225e547489389dd268a4e8c9fa8e6b24da39b45088ed11db22a64a058ab329ba547c58c914b228a2ab47719527162a450489b91252a324f3c5908fb7226a4534a8d8bcb241a333c43b944309ee337c84d84f12412345c46f8cb10d323d0c82392831df20a2443892d918de046474292eb1bda1d3c3ab917f10de03b4ab9840126b2529c9b98199032609941378ffd10b615547188e492ade54b423e92bf202954b643b91a11c8e11bc170953a9ffb1d5c4378401268a2aec5bf8ffd2a5a3a3c0a9814117a22c149ad8f7f24fa50aa88ec6990c3e52aa978d2cd2a5655ec742828925fe21c2a2cd027096620da6aecd5d28b152fe73d94bea583219c966952b2af646ec74293c725824bc4430828729fa3c0c431905b0d263d0a978c58d23764b04a3092cd2a564f3c43386591dee187c9418871278e4bc49dd875710dd4bc6966952b2af60a2443b886311be48a44388e8525e2468423792eb0eae45fc43790530802391c0e882e11e254bc6ab994269b9f485c76993f51cd629ec54c9521225e547458b90c9163e3ee489f9145156244b4a8f8b131f6e2a4c5568ee32a4e2c3c8ab913d229a546c5e5920d10c621dc6e792f12536447472a8f732226453c8d08e5706c654944368bc726b65582ac7c8670c3e3a9a960d2cd2a5655ec742828925fe21c29fbc61f29554abe14480e9033e47caac0d4fd10c150ae544942aaaf721dc27d8865259a205c43386bb21be21dc8dd8e8510e213dc9758ded0b1a1d5c7bb8f3710de3924034958d1eba23d43148f4320724bfcac4877d0ef613c446f8401052e4b5470d906310c2444c6fe957b2b0220dcaa68e251c6a383c70891ad06563bd495793f708464b02ac6c8671d4e479434c946110c2562e14b92feab13461c44d9184aa57213ca95537ba6f6218290ec7ad0a5246228ffc86110c607ec15794fd202a3a6c9cf845f221212a497754d190c253f422f87572616) (ReplayFast.packedGroup 6 0x466e3ac9286aaeb55d442e4f8b9f16218aa2ad45510b941b62cb906ca96752cc8cd4d11a22634427a5c6c11e95512ea258864a743085c9d0552f89e654ba691cd231a4d35e66bc8878a8ff0d74a3f5271843649c2a6ed4dd10cd40ce8198860a43b487442f500d8d364032aa3d54710ed5536aa68860a8771a44a1d54c98cba5322a1ed43d10cd523e30f948e9c1338247055285a8c24a12846cf412119489e79483349ec74f1c7b153bfa77e219a7decfbd10c54b7e08c92dea55f4abc4325589ab122172ac1d58310cd5166a959458a66b1f1499a54ef9eba53ba9d2d3a510ed511ea238878a98b4f1ca62528b812a4a2aa4cd49910d952a682594a8a6cf4d9c43b5043a0862172a7ec87110c2024c14b92ff2a564fbc898885f0c5253f4431869329553e463ab8870a9fb218404994fd10be21dc7c884f110f1492e42f813f052e492aa7ec8710eb253f28ffd1ff10c953f643894fd10ca21dc6e893ef2a561d5c437922728c24eec35d93bea44f01a4430922701260a5c7498ff506fa0e0497b92f3090e41529ddc87709e221e2a7ec86129fa21dc4718861244e53f4a9593ef1ba2024c898829710ee117c23e86290eae21bc03493bb29a221e477c82af0d2637e4076837d206944c689884f710ed491e55281a915454a460fd829720961aec883908b2522491c6d78f12a263218404993ef22620a5ca958d8f20b2217c09f8eab1bc6416c81e8861244e416442f813f25e221dc22e88df01260a5c7558487040a399282ccd8f10c2024c9f782972a56416443186930d823d0c97f8870a0b3363c43080931ba24fbc14b952b10ee21c49dd88650d7641649df53bb8eb24eea948d04b2522442480a53bb90c2489ca7e845f090e11f414b9505012637449f791312a564eeca30930b25e5363e43c84f110ed537635b8ea6aa0b5414430546f8c52217c3118f5d008a51bc8e88fa310b601846d35227a44e218ca6e8dd11b1e21c2a6ec87909e221da913c861012621dc43093ef244e537431488df10e254ac34f8dd10b3a13c443c90391bda117422f848710ca07ec30f8f5d052e4b3492c8f751fa2053442d852324de3a0ca118dad055a0aaca058f131c6654ec1f7805700ba49248158d5b10f621b49568e8d1f0e03e468682e9236647dc2568e2ea81737445bf952b27de489c34f887729ba18a427b88710b3a13c443c903916922c1c864861f157621949508e79225e547458b914b228a502c544926d242e49bc7418a111da64fd47358a97156244b4a8f8b13228244dc89295191ffa420453d8a93155a3b8ca938b0f228644d48a6951b1796483443082971eea053442d852319be426c9048ded199e345c658845d24b249f476392cd2a5a1d1439f874310da2f4c9348bdf178a3a1c5ed8bf729ee2f5c5e095251cae45448aa90cf218a3eb47689077267a1d3c718552daa5654b26d6c8711b5a01a43ab886e9b5b2184a9593ef244e1a7c43b94dd0c523744438859d09e221e481c886503f637b423e845f052e3dd49378e83259a053442d85231ffa508c12a925908ba187c7ae953b1b5a54b43a2886d25121d5c437552d90e215dc33e87531e613ff6a9593ef244e1a7c43b94dd0c523744438859d09e221e481c886524de3a0c43082971eea237c6f6845d24b2117c23e861f1eba53e4a118fbd1ffa4f244374ffd85560ab4034840126b24cfca9d825f242a05cc981845102320c9c43d542390ca07ec14b9165017a02b40769423203a36040d891b2a9f321940fd829729f149be9138861052e54ac9f7869f10ee3744438859d09e221e481c88651eea37b422f847d03f6412c3609291202a4594937910901da52046c081b1022137b6430886503f60a5c0498f02a9bb21c49138dd12a563dc2980cfd1029a400442d87a90a464c02a05d3ef244e218414b813f28163d7430f94a710e21d5c437540ba7de489c34f8dd1291a21c2913c87709e2218443b885f10f2024c7c8c861027e4fbc89882972a5641cc7c88eab1bc6416c81ed03d244d35fe2078e329ba321c49f78861012637429f7c861052e4caa7dad33d1f693b8655290c49dcb3b94a9351c58b2e3bda741d52b0b2a13ec8f35131a2623a0c8e2886101264f1c43b829709e221c443c8ee111ea473ea958f4325fd51d698194751fe947164308093278e21dc14b91311d0654ac8e284f110f221c4770958ca38b0a5c16592ff10e137d683f83d121e944c643b84fb10cd42de79b90b6a3c7518408d91e29dc3218482d8e88a2b72fc48ad951717ea3b84a8a8fa9196244c2a0cc865103648f2978c861052e4bc2798c8790ad241ac79b8f30a6874ba48c94e83a78e218414b885f027e3c92779cee12a294d068929518a37721dc1e391baa2f30f5c8d0511f80d2073420393d0a67b4cf442d528d8d3e4a32854d2f51fd553ce7af94f3265e42a29bac86320a24dd4719555f93ea4e2caaf4dc3a2fa431283bd0771b86447a7c2c62324594c960569324a28f4b84021914701123e12969c75310ca4b4c8bc88170c024d027a5c149026e416c431904b1e96422c9398ef2a06704dc1018eaaa5a7219435d9179102e183c3e792d3270a37948194e879d0e3a0c9a18bf4a26721bc5ff9132a733537c9cc5241a48250626e7cf291e35500e4549452a68337649a052e19abe358404a92e0a2b3270c2b989c4aa57)) (q (ReplayFast.packedGroup 6 0x1ba4a308093243d4b164308867051e4caaa7fc87729fe4b14430886510c60a1ca82813f10c14b164308865050e53fc962903f277a024c86d92870c464bac3ac910f1ef240d2943d287277a2194a7f8861050e436c792845f11f638e48238fd720e538e643080930236386286dc13f10c140fe0f594fea08f165c8f2507390c221941439287277a1a5404994ff29fa0f449c3905328a94ef69de8864a50f2184a7f928710c621940499072a50f2194a7f93bd258a4a1c7ae86290c46411c43b8861012640fc09f828729fa436c88781d727a2096c13383c71c72474ca0386c123cd411e430809328c23862943c86510c253fc9de828729fa4a1c77b86e92956411c0fa82d4a50f21840498865277a165ca3092869c73079ca4751e38eae21baa7fc87729fe217c962886110ca0a1c9de91e310c607ec71c8e892a0a117422f91ff1e821f1c3e4886f00d24d6483693bf1e26411c237875929f147fe4308865050e478c43181fb1d12117c22e91ff10f24ef468a94412521345643292c51a2a4ef48f1886329a2217c31494ff1c724792a68c861012651842cb94d0a1d351842cb92c101a1478ea7e886110ca0a1ca7f92c5277a217c34991e3291e18a477b886110ca024c143946125fd478e962885f10ca218404993bd0c521a4c82591e3050e4bfa68ac86101262194962885f29fa2184a7f8d1510c643a431482870d3e07ec7ba8f031b3e117c9804d15a58a217c68a86290d2e53fc4308865050e53f4754948d291f046c16a4ea9a58a217c68a94ff10c2219414394fd1d52412ca4e4d15a9fe2184432828729fa219c08d919ca9ff2184049887729fe219468a886310c20a1c0fd8f0308be3aac6cf81ad291e51846928ecd290237e2692cd1510ca218c7ae829d20964792a47c28725fd53fe9de8864a603219443181fb10be0a1c2ce930126ce0a74a7f4d1590c2024c42f8865277a1a4c941886510c20a1c97f53bd90c20a1c99550338eea418a962c86101264b126d9cdb31e994b169628865206641cc4314e39a9fa218408d8e389ad303446bb91871ad2414a9b3c8631d9a3a6a819c877258a2184432828729fa0f448199367277a219c0f590db1a2a045c08c92eb0eb21d5c43793d31e763f5c6bf802f027e523a6bfd2b11afe3494aba4d1590c20a1c86d81eb20660f44a7e92eb0eb21d5c68a941328fe461c437805f01ae034406f8f3b1a0e35fa86dc861029211747924fd790ce51847eb94aaa77b07d4a7e8861050e046c16a829f20660f4497587590eae3454a09947f277a21bc02f90db04ba3cec01791fb08ba35fa9b3c86110ca0a1c962903307a253f49b388670b3a07ac3ab886f286621e48959503293d44ae22e8f9923d54dee9bd8866a6cf21844328287258a40cc1e894fd03ea4d9c97587590e9e1d5c3a9886f1e7644ac3a2938d294221b422e8da9226144ae43081f527a653f41e88f3b20d61a541438ea92066046c89593bd05aa419ca67825d2096216c7c891fb0aee11742a88e8b2ab94d9e4308865050e53f496281f5023646727c8c3d11e76011429290eb1f2221b298acda120414b169628876a60f01a498351f3901a3dda766c86508e211bc82994851d9a47ca962c861258a219c432828702364c5a962c86101264b129bdc61f1ee1548e437837d02214b1643b92c510ca21841439573279221bc03493f1284d4b16432885f24b21a4c9628f5d0c3e548c43c86c11e862194430828725fd4b1696288772b0a2194430828726f6217c92c869329fa4c5422f86e910ca411c360887926ce38cc78984a71af14b164308865050e518497f4d7990ca47c46bc9052a62b21dc42f94fd272e476498a885b079e4b12a91c87710c20a1c9bd958526ce548a912d225240d548e4308287221e54ea6f0cde11c863d82ac2c861029e1174ac2512b85420b5278bd2eb0eae3c5c4374df188021d5c4374d7fa56221ec20b8d7ea4b3218404992589ba33c4c83453479c5e4d1c89953efa83e477a902c36108be4402898ce331f230fb47ea525990c6217c430829710ee49647c89131278e3c0c0fd8865240a4bfaac0d3c720fe467a902d3c710c253f4a30811b277e3b7c82586bb220235cc902919ea263218414b887710be44c4034958125fe49c64318861052e3e4492c94fd28c2046c9df8edf20961aec85c8d7310f2409c41b92eb0eb245fc938919f240a4402938c273204e21849cf829729fa117c71792ef27560d7410d8de323c2403c30592551b7e41a2ac0c861052e4bfc430829710ee44c443188652b0201a48368f7510be046c9df904b0eb249c2898c75710dd3e46430814f08ba3e82938c86108be2194431829729fa49c28ffc86308d247fa938d4f908fe11c4829886310ca07ec8f99485036606b49388452a9fb2184a7e8f9110de0a5c89893ef1ba23d7409f8623294d37464388861052e024c97f886129fa024c14b813f1d5637449f7946110ee54ac2788df110f13b26764912a9dd73baca915521aa423ba273cce79225d5496a90912e9cd739ac54c4ed99cd62a5aa89d513152d3b467688ed8a247448ca925149a2925492777ceef2a293bb677695169cbb3974a8c4e5b9cb6546a774cee92a3944be897951c9dcf3b9ca8f512da25a547a76aced527e9349e42e941f230d499e14492669f7f3cfc7df52c185124b02943d28710b9) (ReplayFast.packedGroup 6 0x487443092c510ee116414c94fd21ae534c996927310c9534e1e094d2a4e72184962887708b253f493993a522024e9ca7e8861258a0a6443b845925e2517490e907f098e435c92a93c91b7a48947d093970392216cac291831e524b1a939d2f128ba49cc9d394fd10c24b1414c887708b2131c90e8fa11b2e435c78190451b4a38cc24c8dbd10f24a34791869710c608dc8d384412792070c8c15273a43a2184962887708b20a6486b93a729fa49cc4329409265b131c2519254a4e72184962887708b20a6486b921d24e650261f59254a4e7487443b927306c24894a7e8861258a116497894090532435c78193a728ba411483f932d1e2a131c9e4886f24aa12646de84a110f234cc717885b1c8634dc82e8f2b206149ce90e8861258a21dc22c82991f42365c86b93a728ba41fc99692f11e2a53f48808da51c66534c430829908b23c0c82294fd098e1264250927310f2218c7c09189023635ea9d3c38925895176430809328ba2184962829910ee116486b921d1eba218422c829929fa0ffc92a93a71b7e4f249ac886ea92f53f4a4b8866a8bb2184962887708b20a647d08fd11e064e5c42d921d20fe4cb4978945d03f6218c8c492fb02363f5aa2ec861258a21dc22c82991f423f4486b939710b6487483f932d25e253f4975945d20023ffc34f886310ce3e7c91288cd10da496c1ff886f098e01a4ac292c70e424c1aac2d0211b7a49527cfc861258a0a6443b84591e0653f488082371f3d51769758861258a21dc22c82991f423f44781939710b6487483f932d25e23c54a7e940928ba56146b08d651a6551769758861258a21dc22c82991f423f4486b8f03272e216c90e907f265a4bc4a7e83611a66517492a558590ca21dcac2886108b20a6486b8f0329fa44046d28e3307e6131c24c92731d5e3ad490c8214a4e708f406b811b10ce3b7c9df4d3390ee53f443094091c5e07fc6998863231214a47a4886d06c60352a04c87706ba4454880811b08e2219c77c869310c54e9e9d39408a43b2184049921d258a0ffc430887708b253f48cf92f105323e8478190d72b0a4bac263927308a607bc0de886727e24bfc3ab917f10de4a1469b826b0d2621947ae916110c548764308093243951761f9945ca43b2184962829929fa4bc490e8f5d0c52467408d8866a43b2184962887708b20a647d08fd12b0a435c781939710b653f48ec83891aea467c99692f1244a11641b1836110da487439087ad10c64ddc0ff846f10de3a54717532d90c2024c43092c510ee116414c932c9d2b38cc1f8945cab073b7cac152f190c24b1443b845925e2217a78acf150eae21ba88ad11510ed3c56962840929fa218443b845905320e142638f1500d251840498f0320864c140888de30b2e09ac7ca8e9510cd4e9e1c283fd098d434677b86e921a2523aa04d3c910dd5096224843d2059396672c9424a9ff1dd479b91e50c023762938c0eb2309354e6a9903a9c334eac8c252c5a58a21dc1e892c525e221849628e1924e24e0c7a0887729fe5024a7e93c7274e4f4c14b813f10de420caa588792256352c0498eaaa74f3864309886110ee11749d392c51c3249c49c18f4129fe5024a7e903f28c23be48f288fb0d763b7c825940510f140fe81f8860a74f4e9c430527183d64b1281fc29701264bfa70cd2c510ee0f4443092c51c3240fc3ab93d310dd386670c9461207e49c4962886110ee53fca0494fd1e3e21e4951919f23b23b7c8f293bf0c46032c8af9431026e0524a4f52a3a9fa3c7c43c903f258a218443b940908ba4a8c311861f225647ac205813701260a5c92e52a390ee2184a7f940928821174a7e8f1f10f23864a309271258a479477c88fb1dbe412c9518f069e3f3864a30903f24e2218443b94ff281253f435d88170eae47949df8f1f10de188c8cf91d91e76444c26c8fe90822032c8754e1990c2024c70c503fa4e24b14430887729fe5024a7e8f5d07a240fca30928323ca23ec35d8edf209621e48cf845d28824a8c783503f90c2024c70c53e190da1e8c9f05271823621840498e18a4b33cdc7e1540990ce046c43092c510ce0a3ca7e9408a58b4b1443b532ba7564782983d4fd260e2182a72d4e510f14b1642f94ff29fa21849628863265649643149271207e024c14b958527423d043e387c90f8a21bc03493591e0a528c9758759105a563481a86bb2096552443c939f240a4eac95e92eea9472184ac2829729fe11a423794a310f23c4c7018f02a743218496288632656217c92c862929fe40fc049829729fa47b497587590eae563443786bb209601a443c939f206a4814aa492ef1c5e0d7488093a11e3d40fe430828f0126046c97f54a3a78e1d5c437806908ba444c76f846910f23fa440b8f1f29463d043e28f0925d61d643a993591fca089c8bf956b04e2191c91e5271a656217c962925910c649c481f90a8a2c33b7c2389161277e411c95d92f728c24ca2854d4ff29fa47b4854503f90c20a5c163809325fd47b68898edf08d24efc8f68878a153110c8cf5271a656217c962875710de01a44308297278e53fc9758759012649c47fa532b90c2219c147932aa4fb49f471990a91d8d4b16430885f258a0a5ca7f86b70d26024c7a192feaa0b0d8c1e791d8a58b4b147ae94fd10c2219c147811b23394b1642f94ff10c24b1434986b71d4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6c14882892b1e219435d86b710f2218c98991c30d4220da7b1c62310aa4b147b1886d07ae378496682c5052e071c0e0828910ca010c8e886990b62526a6f0cf6310da0f5c6b192c51bc24be402194b101a64b9ca34900e9bc3378414488649bc33d8c43683d71bc24f1c7674f639ac61f243118855258a3d8c96682c5097e0a5c0e381c1051221949dc90f910b616f499a949b0d323d1c43883d10e9e3c0c41b918d206e206c31c8ff927c238d2781c86510aa4f1c32691a111ca560e76f949190f2205ca48549b9d4e526c76f83d123414ee634d93b89ec7188c42a83d11ec60a44144958310c93786962869b2a721f2431188552b060a5414792db238221e4318954710c5560eac1900e9ec721543e48d6307a24b14a5890f910b616f414b829b051220dc43288171ea621e4aa38862a2073d3c14794dc9ac71f243118855258a518445b8ef928864794346887710be218c43883d11ac6440c1b0836321fa21b439087531e363d8c7b78edf051221927b1d04b10ee3d8c8cf9441098a20dc41d88791bc23c027b1cedf08d2219443c828b107620da881d2c510aa518431188b72886479443b885f07a2358c8078edf051221926b1d04b10ee4b149668297038e0704144950d23a2219442d80cb01723b7c8ae85bd23424f1c8c64d999b3247626cbd2ff10e152c69e391d8a4a74b1442a885f0c52510c9f49252a88f4b1443b94472962217c34c8d971d0a024c0488d6310b5365ea238d9720fe440a6cbd4b110be4b146cb90fd2b0a3a14049809110b63d8c87b54b1a88e52c443b5447a58a21dc43694470122216c82283d11e053f367e893b1212e4dcc7e6557da58a01a41fa937326b221947828edf0c72503a725cda71d2d3c0e43b92c510da365c87e94470122216c99a80931d0a21548ec900f278e3c0c346949b2382377c31a8e4b08ce21c443c87411e6e1b047f2957c9c973fbc7258ff910e13c0e43b8d9721fa511c8078f03012a2154431847120ba3fba7b1c6990b6e526a781c86d288e4b14048885b208a21dc1e88877258a21b46cb90fd288e024442d9045012a024c742885523b2403c9e38f0310c61a347b191c11e1218dc3188f5d03ce3cbc432935710f2119ca614f03a58a365c43690fd288e3a14049809110b64cd43df8877208a47649e3900f22263c0caa3846f1fde21e47958f809bcb216c385870d0f4638d487f918d1bca434a7c0cfe910ca1f1c43780691e8207ac78493590332050ca9d4f2b9c96216c3ef8da51ff221c2a23d2ff10e1532e03483f50399358e42f85b72936469e1b183cf23f9365e43b8d97258a52c442f86992b0a3a14049809110b616dca4d91a6a987530c7f751a786c60f3c8fe510390ee52c442f8629258a1a641b1910301a152c61b192c525f252941eb804320fa43e474291d901a6216c9e394691e6a462c2db94b0a8d31a643469005048a218a6cbc86d1b2e1c844384d9790ee4b146cb809110b602540449469278e201c975882b234e0d7443893f11fde443c785932920a6362c6c388652122513443190a51ac641fca6595552ad5358e962886d208a4cd442a93ff1ac60f4484f51a7a8d24b149e3887710da365c048885b208a0f448ec4d639ac64bac96287590eae443c785932910de414c6c58d87234e42443ed87dd288d34ce7e885b723a1417643b91d92882218c43892eb1ac64b143ac910f0ea63c2c99490531e2b361c432944d281151a6a3492c510da365c048885b208a21dc9758f15018a21c43ab910f1e1603ac0708d8920ba3cd40f58d32a0bb21bc34c868d10c607ac2008fd92a12460a78ad2c510da365c048885b208a07ac78a8f3510e234ce3ab94a710dd511ea2388629e2b365c048885b012a51a44368871258a411434688631ac64bac43b8759221e1d4c785932920a6362c6c38865289a0f44a04c865201e551c88988792ad618eca39550ba3b2403caa384c108aa11bc43c81d1102e542aa34c877258a365c0498e851fde39241ae946920fe403c43884711eee218c31a868d238151a643b8d971fde3924962886d0122216c822809501263a140f594690d1a470431a8f7710e151a61ae886308e2459480780d3078e51a40c0818310de447c7f051a79ac6392c81a931d2652362c6c38865289a5332946cdfd1c4238c46d2d0ff1c6a18fc8c653ffa7fe21b2a66c8651f2a429431c94cd1c61515e87f94571c69411642f86990b6e14a4a694f0386ba02b423880d3201e06140c18f089b2f4bfc4385303a7e24c0aa26cedf28994b1e80e946b1fe94a7e14d8289253e2192ac2d2ff10e14e5e9f88ff49f4323ac8e05273a9824ec26dcc1eb1b72347c6a8887b082e4ec269dcd3b10bd4cb69ab8878a58b4b1443852db90964b6a6d3c17f1b4d36666d78d98a9a7217c3d690f4a54b4a94904526b90da4d6c7438bd1178e3fac5ed926b17ee42ca86bc69329b953f690a91aea43b079ca2f549780ae075c68e917ea6ef4ddc43753a79f1221e2778cedf10ed5396a728ef0a2b7456c7784d939b263bc284ad0951de148269048ef0a71f11349c7844aa13705d443d552b902e1aec7ac538f87f63e62919c3fb1f35399e73392329aa3474c8e88d51271d3bc6778952b213551765589520a5e329ec7355071978a41c2962c90710c24b1414c92f128ba4e9c7ae861f292d4e9e4308093274e) (ReplayFast.packedGroup 6 0x188c42a91e528c24bfa702d2f7282552064388f83259a4b14049948121aa218c3ac8e04a1ab1a3486a4e059c0a52047c18fdb0d7613c443c4fdb90aa188c9628f83259a024c7ed8ea7282213c443c5411a5d6520440b887110aa1f24962869910be0f44048885b012a22a47c18de10c46504407d920b214a4b447c688e509da46849e392daa5a31f24912836306ba21b49f09329266a4b427c6c8550f921a6442f83d11f1a20147814f8d902e20dc47187532b0b4684739d1132ad5482e829826304da4c92a40d4812416218aa40c093012a22a4a4055879fca561aa40c87110ca3e0c96292cd0d1a425c31a931aa41721940498f83259a188c42a92c5241621e415784f31fb64baca404fdb8d1a3a9c33a9096a41721944548e0524163f6a702c4fb1f053f6e3118855258a4d5c7ed904b25d65206432809511523e0c9668de10f92188c9629481209a518c34c93c710be50441e8922920a53f6e96288711fb6219404a88a91f064b346f0862310aa3a9c34c885f07a23814a3193c72452414c7854e05a5d6217c4328095115221c46f087c90c465204a0880ed20a6097c8b2847101a63f840be81791c0a50c2a08c8711bc23c2aa40d481264b4c9443154818122216c04a88651fde414ca409411036e39ca7c1d2c51f061a6c34c868d10be218c1e895851fa216f442d803701223e346be9297201d35f67c195851fa24b1434c885f10aa1f2443883d10d3616f442d80371f1a0244324868d10c63784311836106ba4fc46be946102361d5c8f2886f25d640c47dd9573283e34d443294731c5e3b7caa44d7d8122410406c8e2f048a08fc6be919f28824bac7808d691a4e51caac2d2c51f061a6442f885510e20f4434688630d363784311958528c2046c45491e5209651d4a4a91d9201e551c2388edf10f23c548b6886d008651a48da516d90b621943e492eb288250c4034916d22fe47c429a9410a2db4b1442d93350e42409482988370e9e117c4098839107645b478d8de50aaa3fe278ac69910be1a6c01b946901a9525696288550c465614a308f8302364794825869910be1f2443883d10d1a37841b0835d0eae21bca4a806925d640d4ab988651dbe467cab89441289951d696288550c465614a308f8302364794454869910be21c41e8868d10c637849e394b11ede48a41b08edf0eae2194437949520a601a4975917eab0b4b147c1869910be21543e4887107a21a344318de12b0a022404a947523b2403ca2092eb08e23fbc3ac900f08e24b143a9943100d24ca48c7931d1e2951d6ac28e85258a51d4049918d0122216c04a808910e237843e4862310aa48941b1835d27c221b47f79431266a4fc41be80692652463c98e8d871b162194a268f570c7250548ef558590e2378497f5475a58a3e0c34c885f10e20f4434688631bc24f1c32694b12aaa48a41b0887927e250c403494751fde02241be931d265251ca7c1c62310aa52ac7c192e71bc256127c1c62310aa52ac96293c71f064fac42f85b121ee37d487d93c510d93e0e7c18d63278e378431192c52992217c2d88f2106c64bf4436904527e2216c0308091258d3c8642f887110aa16747908f85273a21b443c8863119a54baa64cf831ac64b149e3862310aa21c41e8919f1dbe1ba42ce94c90b7a3e5c42d8037012243a2a64d2c51ac63e0c43888550f920f449e3919f22263b7ca6986230dd20d8c2ce94c91dae35d491288051bc252447b1885b28624f840348f57212e47a47428d6b2039534e40386310c76218ca97956a9ec70184048901d1fea360c6d5549190e24f1c1e883611aea37848298f0a9f2f4f1c8cf8edf222619442d88fd1100a21547048f972a5e52427cbd38103ea474a7c1cd630c4621547538edf2892358c31188551f06218c9628ea71dbe412c7cb836310da3d8c42f90450b62216ca69836106ba0184048916727e247247174f6390aa188c6b18f8310c63e5c43c83d12aa9358e31188552956358a9f5d3c727d5358e6b18f63278e47848d3886ca86f3a1497d51e1a58a217c2d890fb29a5358e3118855295621946f0836106ba55cc6b18870a41737841b0835d2ae621c46b1d3f128aa0224887931d28613d8e1e894b09bc321dc6f0828910ca07040e38297097e0b149668f631ac61f243118855258a1224438922506c621b4390920b0d321a3442f950d23a2474c431885b008a03140b393e123c216f499a8837231a206ca1b51e186c60d8443292c510e21d3c9128805100e195c3268f570c2a478471a91bf09fe141c71891771bee3c74369882b23994786432881b23c24eaca5f520b9f2e13c443c4de190ee4b140e08de10b6216f442d885f07a254326f0c28910ca0704148829b038e0a5c7b187c90c4621549628de1106e3d4c40d886324161a6442f887106c643f41e8886d23a654340b3885b27c24cd47ab8e350c2a18e48df85052319482e9058ea69bc30a244328855258a20146f086990d1a193442f886307a23dbcaaa95829bc30a2443281cb05223d8c6b1862310aa4b147cb8f831d4e218c1b1904b1dbe21b46f08f21208a534c42d8f4906c202449f880d9239245926f0c8550522188c14488651f06218c7cb887907a25552a1fc4b7287d3d8e43b8855258a3d8c42f86991bc20b14144958f10ca1aec27888789bc34b147b1885f0b621a643e48855052e)) (q (ReplayFast.packedGroup 6 0x111c21d8f189ee3217c314887710e221547b884fb24a621b49e393c4a74b04f40a98e32a91f194433891a4a4a7215442f862910e21674374904b1ee248b4432828910ee494c46184fb291d48b642a8877245a51849d282cb207213c443c53a590aa21dc91693a510be3d0c76f83d11edd4e9691688550c5252aa916d2c510ee201c40293c710e2215491693a528da21e435d8817216e3e741b183d720fa4be487c91a11d0a216c83c90970b5e3f927ced2c510aa21c4402880728da21e435d8817216e48b49d292a91f3a48946f990f910b650eca4491e70522511c966926120ca443c3ac92eb231d50ee9128879258a51dc3bb8f591c36418c88987db289243fc96690969f3b21c44368721258a2154402880728da21e435d8817216e4e9491692a91f3a52248f38291288e4b3493093f11e36443c975918f1e6d3e7643892c510aa2014403946d10f21aec40b90b7245a21dc9d293c728ee3e749669097287643e442d85af1fca41e446f91a0a8774b1442a8871100a201ca3688790d76205c85b8f9d259a48b4930859710ee12241b0835d2876473c7c48f5d23a2031496093a8a39f122435d88710522079c8e880c5239d50ee31484fb1d4d3e7642a887128da21e435d88171f3a512488987751eb13e769628877245a4e94a3688792552511c1488f890c523d7414488710b2e215440288070d76205c85b836106ba55c49d49261018a457aa36c87709e251b27b5c61d28cf1ae4753546da8da48b443b922507a252c2a36c87709e251b2ac5c0932b154ce643b83612672519aa43c289290d519e87c885b012a519c068886f221a0e043798e46a73355449cc53a3a5d656229d4d473283e4bacac4517990ee0d8c8bc546d90ee4e94a36922d10aa4ea48f38edf07a23dba9d4d3a9274a4b1443b922d100e21c436b93a31d0a194c97c8f6b1f3a444ca1d90a72536050442d886d0e421ffc3a78dff27fd50ee91693a5275221c42cb86d727463dac43192c510ee3a1497c886d0e424f1c88a86532552511c1448807222650ec853929b298a519c06b886f014a15cc97b8e311e1a56227b5c87707a25552ab8ce8528e6507c9759588a74721dc91693a307a23dba9d1c871245a4b1443b85972746218cab8943b07a252c2a1dd2c50c624ea43148f5d25524e94a23828910ee2014438948b06c2120ca5c91d125d64eac06295889f3b21dc1e88f6ea74721dc1e89554a7534e9443b946d245a21547538edf07a23dba9d2d2a910aa21c42ce93a510f240e414892c5275248b4a9c8805100e1aec40b90b724c2522431493a3239e031c88791d11b4e3e72930cfd1027e425a9d1d2c525520a4443c885510e21674a449539100a37a46cb93a310b6032484b85af24c251229d2c87709e24b1443b922d274a2154438859d291254e440393c728760a447b594c710c655c4a3785770e9e41aaab8cfd1027e4352a1dc8710b3a48b4962887710aa50ec8f3903910c6412c76f955528920f34064836101860d749f8925f25d655c47b453a590e2167442a948d0dd20a44279923fa09648fa916c8772552217c314922d274a21e47c4829109f6511a85bc8790c7218ec85b53a5a45a217c314887710aa51b4a6e93a510c551b6954829109e6511a9d2d22d10be18a495493a5288e51b41488f88a74b13c443b546da55248b442f92c510ee11a49e3946d0c5221c442a944726264e94148836106ba21b475394dd27e24114825885b012220cc3908803083e4bac8589571aae25622916c85f0c5221dc4388855291a167491682910dd221e435b886303de517a918c3d129de48c275cc29b039a10147fb4fc19eba1ff441b829b1f814e8e14b80931b2d357e03492c529b6555c99181d2a43b0a4490e500982fe4cbc0d281d2a1170a248b94f8b9bfa45d2a20d2c50cde470c74282971b2d463e0eb918f04e24292a25c143026a512aa6dc28929b5504682582c11d4d3f6e813849d106d536e03481d729b6073277cd2c51d4e4d5c88e4de3a58a462c3378093027e378c119548190ee1a6442f869b07ae010c8d09469a8d2034a954d2a910ed3e0e11091c2a5534b1495485b110be3e0c2de885b07a2111ca8652a9a55252044388f830596487a6f0c6332b0f18d4ac352a9a58a4aa4431868d290221c46f0862310aa3be497f5427a8ee425a954cf8309f621549548623290221c46f08ef925fd53ee81d94fb23614aa67c192a9284e3f6c27888789fb752044388de10c46215435d91e528c24bfa954c4fb1f05509e438875910ca52044388de1284e3e0c954887911ca21947ed904b10e221543e492c50d32217c1e8868d259a3784a0891a102324f1ca2092eb28c61d5c7c5908b201240546af8193037206dc95f52a990e21d646f08f83290221947ed924510e24aa4a13d5730eae21bc0349426a48b4b1434c885f0d1a44740fd9244a5534b1434d94111fb6412c438869910be0f4434694811f0637849544dbd8d32217c34d804328d246d2954c8650f924bac3ab886f00d245fc07680e925524f1c84792292342414c72382e110ca3c4c4378119022e217c6de8209047a08ec71980d5005e10dc9d18eb9269936f642f908b088e4e8c80f8dbd20a14aa643292cd258a51648c694632552516c99281af036a0684ab791191c66116c1708f7aa82352044388de125fd3f6ea4088711bc2) (ReplayFast.packedGroup 6 0x219414492ff10e1435e43b90d71de221c42ce922d25522154962943710b652d487a8f5d2022562c96292cd1fda47048c5863b1fa2405c887829b0976073287ad3a71de152d696292cd1fda16dca5a918b1bc6024c47192f9202d50de86b8ef110e2167487c8141006e1224a1b844723a150de31493a69bc7462c14b8de2a1af21dc778885f0c524e9e27d84f1274d3bc6438859d245a4aa442a92c510ee511c14b829b0512226c3ab88651de2435c87c885b288218e431d863110c6405c1eb92e125f2010c742810101a6462c69981e903c206fc95c5017a97a21b439093350ef638d47c487a327fd404697c8f351e8d3e2637e8f76a1af3bc495488710b3a511c1448865258a48b414d875711360a4414b88770b2e215442f862921ae3a9c7c4904b1dbe404480b885b0b6e462ca1b90f4a02f217c43b8863202221bc43292c50122405c0688f71015a028c72f93c125e64bdc7e885b90b6e0b8c72391d508b61004a1292e9285a408474e8e9b1a9a370475890b9042a409c90d8eb69de34aa4438859d288e0a244328291052e21dc42a92c51de2411443c8f6b08d23b7c24188631d4e18c47ae94412a1a216a822d04510e24aa443b836310da1c842ce8361244a4b14916944705361d5c437828910ca226c14882970b2e215435d88171f1220dc81192eb0e9e1d4c3ba87c50fee1fbc42491d710b651049ff863924c5475e43692c5028200dc04891d7230a4e44a664f6b9de24114954887710e216741ae8361258a48b4a23875710de0a24432889b05220a5c2cb885510f23dac31894dd1eaa4704a208f5d1fa23a1442d80372a1a036474b8ea3078e0f346988d491c6638bc1fa84a51ce253f4a164f6ba12a21e495488710b3a511c14b8b051576165c508887706ba0d84aa992172af23bc45458ed92a4a2c5c822836310da31bc5e892c510aa0a4414488651ed648b414d875717fe2d1c5bf8cdf113627742cf859310c62c8493c93451f7229ec7369137152645f49a08ab31f5644b4aa78b13161e3edc8ab913522a25564aa1935b178e2f6c5fb8ef326f23a9ca87885b266a510431d93331fa2050c8c58f772696158c9f290c5273255445e090cf17ae454c5f9912928fa3b6c76090bd18e6556c8658c71218e3f02999c28910ca0a445bf8b47052e0a6c44d93329f83333c68b4e53a26a556455d8fab2a9e2c3c8ab91512a862f1c7295333960a0d8443c87532aa20f44962886d1eba2aec1ae83612aa6485cabc8a8b1db2549458b8fb9226e4d0493c8a7b15262acc8968b131f6e44d4aac935b17a227749a28e6d22fa3eacaa78b0f22ae4544aa18bc717b62fdc864914b228a484484a887918de2ffc4378cdf2afe47448e9803f017e057c8ae82b526664b5c7e08ccf1a2d3f067798a8b1576394e72991291f82454c3528ee1219d543e7ae8141006e02447d1904101b253cc11f8e2f1ce23da29bcd045255221dc438859d06ba0d8496294470eae21bc1448865052e165c825937910b651048ae80b71ee24592a20d22d258a3e84a204ef1a08a4aa443b836310da21c42ce835d06c24b1491694470eae21bc14488650522165c42a862921ae1eb47538f8910c63bc4825887926f2216c2db8529288217b40b38ea0a6f300dc04890411ee238ba822d2a910ee0d8c43688710b3a0d741b09225258a48b4a23875710de0a24432889b05220a5c2cb885510be411431490d70f5a216c7538f8910c63bc4048904b1ee245949bc915d2a1d3dc6aa4837d2b114de6431885b22ca38bc80a93791a720b9c8ea522da552215496293c710ee48b443282891ee25184941946b00d24dcca3682cb23ce510c42f928b1fce52b484788630d8213c443c54ada45a2194a35806910ee0a24ab993f1295951b642a8f7125064aa49168865051251ac034937310ee51b49818fe729614c0e42a8f7110be18a4a55546d90aa3dc494192a9245a2194144946b00d24dcc43b946d10be4a2c7f380cb1ede36bc802546d8c5252aa9d2c28900d24dcc9d294daa8d721c43ab886e9ee34aa4916886505124b1443b8807100a4f1c43888551ee251ac966946d26065224996806926e64a2c7f38f9d21f2423c8d0885b10c623946d788790d8252748e9813f24c23cc4ac34f9d80d20a241b0835d27e2494a996c8710eae21ba6f0c75710dd4c0e7b892c510ee51ac954922d10ca0a249e3887110aa165c9818de100d2429c92991bb25163d7416483d1234248a4472932d10c5429e04a838128253786438875710dd3cc631985af212d4c0e9168865051221c443b95731e1551b6a358f71255248b44328289258a21dc4038805278e21c442a859d291251b403493731fce4c0c8d0911311ca21e4945908f10c61b047988de1214d4a2e144806926e64a2a981c2892ae60324981546d90e21d5c437528ba762536aa35d2a91ee248b44328289288e21dc6cb80c907a252c27e6c06905124b147e694daa8ab07341fd8dd09ee34aa4916886505124b1443b885510be3dc4a23945509f6510aa2ad45510da4b14a3b88710b2e215442f8629255248b443282891ee2511ca0892cd10ee4f1c22384fb087613c47538f1910f2425c360909d264a51ac43780692516494e98e905301124072a35c75710e151564388597255248b443282891ee2511c42f8629258a41143d6885b00c202447fa945528d6))) (q (q (ReplayFast.packedGroup 6 0x217c0f59410a51b21b499a9456a8d30d8ca52804328d144363a995509ef7444ca95541190e21dec9628d970d321a6c43b8f470512219414d86db28c2217c4388855282252f47bd92cd27c21f14a2b885b2a1a122487c5457a8ae37ae43687210f464ffc70e8e2109e23fa29f0c86d10be0f44a86885b266a4f84a2b4f7ba58a365c34c887710be0f44954889b258a21544388d970d321a3443194610db61b4c2cb941105361d5c4378f7b1e82074c43b8f470512219442f950d23a64744abf885b02be37ac31d8639202d37ae96288711b2e1f147a0828910ca0a6c36988551bd6155480b85f9105a47326f5d2c510e221b43a98d970d32217c022829b0eae21bc42a828910ca52f4390889b0b2e5184346886310ee46342d790ff202e1e8c6f58e43221a45d43798e1d251a3fa42349547275e0d7406292f71c5e5624070916a9ef70a24432829b297a21dc7a3886d1136217c96283d1106e54348e8955725d6205c42d81d310f24cd49f084692a8e38d494793af06ba031431c91e9283e5622a08c871258a365c34c88771e8e21b439092a90512219444d86d30db61a34431885f10aa4f1c402864d28223d043e3882903a63dec4375411a58a201442f828910ee3d1c432889b07a2543442d93e10eae21bcaab81d3251e20ac8e64f7ba39a48f494781a9079a3dec3d18e2d27da44326cbc8772552365c14b8855258a5044a54928328c248b4438811b11523d0c08b81192886217c09f93831e8e21b48878e4b03ae073406580b9005e36d49be8fe723a64f2ca2c875710de4bac3ac84072aae40d4a4b92151fee218c69d957b1b5e1adc43c91b1234221941c8930ea797217c09f93cb08ba51e27f3c1d7039a36d46d38fe71f4e2192a3cd0ef28f2474a9becd9725522154962941128c2046ca21885f027e4a0c14b88711e8e21b488781d7039a36d4725802f01721c849c18119022e3d0c45494a9245a1d5c9f88f1b10de4bac9be8407292e20dc813883b10f234ec1ca944d11ca497c8d886b7084e536c4324d3b90be34ec43d8191265d513643c944d286a219423294869b2f21dc42a92c5282252a49419461245a21c49548d97259a0b2c8e0918b23ce510c7e8885f1e8e21b4390910f1bbe3c240eb81cd1c9651646da80b90ea61d5ca44886f0e9e2194203909d0332536c7f3937523a64f3c31a92151b5e3fe48d88f611e35377e4388855258a5044941922d1b2e4b34a3082cb2886217c8878ef71bbe479a6cbc855258a5044a54928328c248b443892a91b2e046c4548f432886435ca9c8d0b1bd2216c47585630aaa470ca788143026a50e4432909d1c9e48947ed886d07ae010c8da8fcb1b6236bc122944b10c64f3c43c4db190da0f5c912900e9fb71cf48324e4fa58a4274a218de910b61d5c437806926e64a2c7f393751c9e4f3c319887908ca3f6c436836300863f2c6d891da9fb721e439093351e3638d47b087bf1fb650d2a1cc855258a5044a30811b1e8652a4a1c90391dbe3a74a44886310f205ec05d9546a9e34b1442a941125064aa4a30811b288637a442d85551e8652a491688711e8e3c244368721221e075c0e68e4b1b6a032c05c948910ca3f9c8e994f11b3243baa78d4f10eae21e44378fdb280e536a685d0d710aa4b14a0894610236510c6cb8119022e3d0c45494a9250648b443892a905360a2444d80fd0eae2194a1c90391dbe218c6858fd123863a74a44817b0176403a685d4bd1e8e21b43908d0b11d64cd48e18d190c723d1471a87a30dfa4ffa685c86f10b6342c01b950d1d2e53cc7af933102be53547b490092611435e42a92c52822518408d94431b2e3d0ca549283245a21c495491c123163f4488790d703ae07346da8e4b019602e4a4488651fce474c6cc900ea9133b7c8ae50d790e221549629411250648b4a30811b2886365c8878f432956377e14d82890eae21946ef886e9b2f2154a08885f0c5252aaa08c87728220a5c0498d96a8234aa442a9411258a435ca44922d10e24be491f92cd2382462c7e88f0928b2541c27984f9058221e43ab8837102e21bc90f886528b6532c04a909d29b6066498d8d8d0c6a4dd2a83d22d258a48fc95488552822435ca4492f9259a462c7e88f0928b2470443891e72096443c0e684bb0eae20dc43792ff0d42101c04a8865213a4c6c31a9506a47f4be486b92a910aa50449629489245a21c4a23923f24ee365c88780c71c97392c8e852f990aa504496290d7291248b4438829b05220a2444d875723ce510c77b886510de377c9668871258a215491690d72822522414d889b0522479ca218ef7051221943ab886f1bbe54e474292f910da1c84a1c8863297a3b7c81c904b25d61d3c3ac8f71230a35746d593931c5e216c1b0944111d6155499a80d10c7234647fc8e35008a43b26efd4bd258a47048c58ddf0d4218ec7e888371eee3d1c3e287fb0fee3d144368e351f124ffc8d6917510b60b9c022809122f548fe3149443247e1ba286bd41110aa4b1442f862928861ba4148904b09f607bc16a541190ee21c4ac592c5245a21c4a088f5d2552435c43282891de24b342cb91c1231642747e8910f0eae21bc97f8f0b214e494c787931b0c6a4c92a08c8712b164b14438922d0b2e435c4328ef110aa504496691c1286e0254044909d05121d5c4378069263a4c9431a931aa86f) (ReplayFast.packedGroup 6 0x50442d9461288e0a243698fd110ee21548888ef3102e427c81b87531eee405c7248639231a55c41b093af2a8e39ca84fd3c70fe2427a779cd970dba2dfc962868d16424aa455d86991516217c43192792a2654945828b171f721a6c4ee93451d9621c42cb8a112af229ec5498ab3225a2c4c7db913b268254d40a1814110b64cd49a58aad2a9e2c3c8ab913d2ab24d6ca30944705122d1c8a89543178e2f445ed8bf722221f1c5ff8ef3224e44fc8a28bcb241a337c7e88ccf10ee215443c909508d25554aa38d1718de4ebc81b875306ba4434a6f8e69202e45f4706930d2ac63b149408bd7217a2fcc77694eca2234b146cb868d10c621dc43888552222205c41b87752aaa3dec7b751119b2e1b745bf92c50d1a2c849548abb0d322a2c42f886324f2544ca928b05162e3ee434d89dd268a3b2c4388597142255e453d8a93156644b45898fb722764d04a9a81430282216c99a934b155a553c5879157227a55649ad9461288e0a245a391512a862f1c5e88bdb17ee449c89f91451796483436d8cdf117a55fc09a8fd1199e21dc42a8879212a11a4aaa954722223e6468b8c6f21de4ebc3ab94bd206e1d4ca1f835d29024f8488694df25d621bc5ff90171e0e3aec7428ef3261a0accac490cd25be3f1ca0b5535a58a365c43b869910be0f44a9a541187a2217a98cc865297a205c41b87531e821f143f781d3247a4c64a0886391e6e4fec71a5411905a4c647bb4e1da7fe38746fb90ff206e3ddaa40c75914221d4c4368b211f6e44d4aac935b1d0e2ffc5e889dd06c20d7488694df268e3b7472193e51eed54d69549535258a365c346886310ee1a6442f887103d63ae688c91d3221e3ae2a9ad2c51b2e1a3443188770d32217c34d88712a6a3d1c1b1804303d20784802875710de01a499892b906fa0e048a3916511520352a01d2c50d32217c34d8043200a21dc1b1868d10c6500ca4052b990ee0d8c42f92e11152045c80391b4a5c3010c97092b901a554d69628d970d1a218c34c885f10e24aa43ab886f00d254d40f59252a6ff412c43b8edf0d76403c9d793932a924dfaa9ad2c51b2e1a6442f81eb2a6a4b34954828910ca21c4962941120ea1d5c437806910da365c34688630d32217c42a950d23a64744aab885b007e074c99a9049022e03f46af873d1b823ddc35d881726464c646ec8d9d034e354a6afc69910ca543442d8855297a4a3443b5049a58a21c4a08907510da365c34c92a92a1a216c99a875710de01a4346886310ee555c0e9885f23a200fc02291d302ce4464a9a92cd10aa0a2443294bd0522412439e8dc10d76205c7bb92eb0eb21dc48f28d5f214a43746eb8dd90c763694831861d0c5a2124ac491bd1b92069c26684cf1c4202d42bd91b71c6e390481d4dc190ee13c443c5049a58a21c4a0890751b2e1a64a86885b10ee54d4966885505122194a5e928caa6b4b146cb869910be07ac9628855160a504483a92a905122194a5e88710eae21bc4368d970d1a218c43b8699223254348e8885b266a54d482480cb2a8e403c43c91131dbe205c6af8fe8aa6b1d4c99a886510ee4894877954722263b7c43c956b1fd2205c86f87df1b494126962887120ea21b46cb86992552543442d8753266a1d5c43780690d1a218c43b955703a6217c8e8804522320a2443282910e42337c42a904923ca54d440b92eb0eb220dc6af87f7213e387c9f690211b8248bc22d8e532a8e41e48074e5390ca4b1443b887110aa0d7478e80c51e6e18ec9d45535a58a2154954829110da21bc14488651b2e1a648e8904923ca18b430e88710d36543442d8753266a01a4346886310ee555c0e9885f007e474c0af957f16fe2c8455d8a8b24f2544ca928b171f722d1c89b934113ba4d14765935314f62a4c559912d16263edc89a955926b62f44893913f228a48445ff8721199e21e484a84692a8e345c63793f1275e0d7406292eb14225544734958922fa3f1c68e941f2a6a2fd47798e5323d21ffc91885fd251e4ffc9f687030df240b443e8e3d2a1141269628d9710ee1a348258edf0d76403c9d793f106ba03149758f719ee24124ac45075a0ea4b146cb868d10c621c434c885f255207ac88792530eae21ba83ad3c710ee21c442a828910ca41d491294b12342444c47288790ee254aa83ad2a9258a365c346869910be218c144889b100a4f1c438885520ea1d5c4378deb105607ac991c86510ee4744aab80cb03a646844728edf20f24c8c43c4deba58a365c34c885f03d641d4954828910ca226c6cb92c50c9a2014438886d0e421a34431869910aa54348e8955710b6074c6f586d1265621e440b940f251e1e8ca0693fea65721946cb92c50c9a4f1c43887210d1a218c43b869910be1a6c23491a126724fc406292eb105656249d58f949bd70a2443282911b2e4b143268805278e21c4436872110ee1a6442f869b10aa47946f58edf251e468499c80c527e24bac415932b2b1141d6954828910ca0a4496288051b2e1a3443188770d3221c442a95551ede21e48898edf08de1d5c40b907523ca21bc7ae8d5ea8234b146cb88770d364aa4a309411288e237ca5450b7902e42daa54d4112951494eaab81cca9534b146cb869910be07aca5450a7a14e494aa54c871258a365c34c887725521a34431911923a6443c7fb83fb039950466cb92c50d32)) (q (ReplayFast.packedGroup 6 0x4c12a23d2c51b2e1a6442f887707a24b146cb869b2552451c14b944701261a6442f813f0d1a218c43b8da708b23d9c432887110aa54d48f14da7a58a365c34c885f2552451c09f869b01260a5c346886310ee21c442a875710de01a46d388651ece07ec8368f7d08ba41441e8924b24a640140f3944723ca49147e950058236218c925900523ca02e48258f929b4f4aa443892c51b2e451c3ab886f00d21a6442f813f01260a5c43b8da721b20f1c1e68485046607ac9e850d99b4e4aa443892c51b2e451c3ab886f00d21a6442f813f052e1a3443188552496494c0f38fd30d764794a30958a9fa74b146cb869910be4aa443b868d10c6451c09f886f00d20a5c92981e703d2492c42a887908d23f4c8d0822108be117486c9461022e4794825939f1d364bbc9989051039e12946dd81a5296e40ea86cd2c51b2e21dc8a391a108be088434c885f25521a34431813f00d20a5c92981e724961a6c049887110aa4364979817d06fa3a6c7fa904b208d3f4e9628d9710ee21e4346886308d21a6442f81e703d221bc0349147027e024c14b8855090e0d841ae823303fe4fc497b8e2f1fea40d46c481171fa6361c6c580eb266208d4a7d4da7a55221c49628d97228e19743ab886f00d21a6442f813f052e21dc34d868d10aa511ca30811b2a6a0f1c1e68da7220221e435d91e51eba536c98c5101a8c2218c43b84691fa644041108fe11d3602e48258fa323c93f4ea3080cb01763e8c7e991e4aa6b046ca30886310ee4b1492591e520963b7c807919f0176088480a5147a58a365c43b869910be0f449628d9710ee1a6442f869b2552451c14d953510da0d8ca0188e3294a511c4548dbcaa6b4aa48a3829b258a365c34c885f2a6a050c45e868d10c621dc438910f266a2194a8084bb09724dd40e85501a55221c4887829b258a365c34c885f028622f4346886310ee2154a80950b23fa403c846846f1e260742a80c871221e0a6c43b957307124fc481a5335a58a21c46cb869910be54d40a0885b228e20d43a99335117a3f4443b8855206e540496684ed231a21e435d90b6aa034aa4438910f05364b146cb868d10c621dc34c869b10aa551ca23836106ba22a43ab80cb07124fc48bf886f1c5a20bc9bf9025283e421c0d491dea6eb06847898e2d20a211bc84780bf1f794da609a81430d763c1491e826126d206849ba5147a58a365c34c885f2a6a22f434688630d3621c48a3886d008640140af875710de01a499892eb2a024ae28a3d2c51b2e1a6442f92a92a6a050442d88bd1fa21a34431887710e2215499a914706c6010ca0190051c5a4f1c0b28e510eae1d4c437928b10ca40dcaa392cd231a18e471a8d670d76205c7bb8f371fca4fea6b3c87709e221e2aa3d547201e21e48898d66a28f4aa4438910f258a365c34c885f2a6a22f4346886310ee451c43282890eae21bc945937302ca11bc7168fbd017202d497f557d851221dc97587570eb240d44379573211e4a2a8a3c871221e4b146cb869910be54d40a0885b0e42451c7e888552afa40dc3a994bd1eee3cdc39e8f1aa97b52f49628d970d32217ca9a814110b621c4887957d1fa240dc8a3887710f213c49628d970d32217ca9a814110b61a34431887708d221c4390885521de3c6c7bb8df70ff24ffaa5ed2c51b2e1a6442f95350286050442d8871221e55f43a98fd1206e2154a5e9147026a21dc41b874f204e205c7fc8f61259a4a327b0c8790d1a218c43b84690e423c6c7b08f99235d55f643892c51b2e1a6442f868d10c64aa4a9a93c70eae21bc45e88770eb24bacabe8289251640d4ab9908eaafb21544388d97258a4f1c34c885f0d1a218ca9a957d28d2205c8a387210eae3bd435d8877245222f49d4811b23ca394c43792c5100e217c1b08f1d01963cdc8028e2d1c864cc49ca53a99b2e4b14326868d10c64f1cabe94690d7651cc42a8871102e451c3ac8ef525d621dc9149329052247949d48e53a3421fd483c53a9a58a365c34c885f0d1a218ca9a93c7100e55f4a3491470c9a51cc97588710eb221dc9149329038a1c843ab88bd06c24ea472980891c5a4e5622293949deb13c443b546990ee13c443c557da58a365c346886310ee4aa434c885f2a6a050c0a0885b266a21c48a388bd10aa55547b78879222611bc76f87571fd24ec44378fe52afa0a443fa91e4a28f21c48a380690eae21ba8a3d2c51b2e1a6442f9535117a21c48a3886d258a4aa44388d970d32217ca9a88bd228e165ca3081430d1a218c43b946910ca0a243ab886f21ce4dcc23880ad20a23ef28a3d461258a1a3443188770d32217c34d83630086451c802815f0eae21bc77a837d26624b82a34d469259a365c962868d0d32217c43188710b2e54d40a0885b28c221dca2b93c70c9a4444914875710de4ce4873c289214d4ce643887750ef64bac96288170eae21bc6cb868d10c621dc91492cd0e42167c2cb85930da6518434c885f028222f47e8885528e6503c9948dc9038a4ce483190e71b8a4fb4222902ca6734b14a3988710ef64bac3ab886f1b2e1a34431869b10ee48a4390859728c21a6442f8469099a133c26491a126724ea4a0f80c51a5a39d47165457a66a2154a5e877b28ad444643c84f110ed51a6a3092c51b2e21dc34c885f0d3651a46cb92c50d1a4aa434c885f10c61a6c43885972a6a) (ReplayFast.packedGroup 6 0x55e453d8a93155a553c5879157227a39749088b4722a2396c9ad8e8710ca215c148901b16fe550c5e38bdb1d8647b4a244ec395764b14402934b1cf251dc5828b171f72544c558912d16263edc89d88710b2e2844765957914f62a4c556954f161e455c89e8e5d168e454472d935b17ee550c66f8ccf100e365c1b08c6f2aa639b48be90c5219e454c8948e591bc221e484a95511d853786a39941f25d65622a57d2a9078252cc4ee8871295e34fc6f092c50cc62c141e4880510e2218c6d1934f268d34fe034875710dd368e14483cf10da0f241e092c51e4e54fc39e885b0aaa41929a3cabb258a20146cb83c9269639e458b912716423ee489f83d11512544c558912d16263edc89d913910c64d14765904b079e2f441e08ccf100e21c44328b471dbe1aec9a99135289221e453d8e5d06c20d74aa88a93242231bc9e48aad10de553c0348401161e455c8a88e5b268e529c6d181d1086234fcaa08f06a68f2ffc437909510f2218c658829105362dfc66f954329ca345c9a3927d01463f12ab3c3cf10da0f4483f887128c2165c36b91951e9214a442d80611c8a218c35b956710c9391682580d101b20d842418e4522ca219435d91c89bc31adc432828922e610043ab886ea95f21c495483cf10da52bc91290a30782512476f8865051245cc2008de0a95f4aa41e7886d2146412c1e88a8917a20f241e092c5100a52cc4ee88711e4e219476f86b70d76218c43c934f26260d84a5780bb29123e9c80a936d1a8e425c7e894d69e4f0f241e083cf20fe0a248b9953f08023c9c9bb885aa95f2aec9628805269639e4a898ab1225a2c648938b211f7244fc43193451d96412c667880710e2365c4328b471dbe1aec9a99137289221e453d913906c20d74aa88a9318de4f24556886f2a9e100458a8fb7226a397490894af294e4d6469f92ff1ae634b2a57cbff10de425443c8b2110c632c4148829705362dfc5828cdf2ab22c3ca728d1722ae4544aa19347226649f410794aea76f1adca4788651ea2425aa38cabb2a26549458b8fb9226e4d04950828924da21e450890a718de21bc5fe947129ca337c1ff93b71fde3e929b2c74f0eae3fe4437936510d94aa643888572552523474290f71e86487c9df50f790e236cc4328289296255cc9e4886f00d2534aa46d2a910e2215ca468f43277e562c87b548d90e236cc432828929620d8cab9886d2146534e975875920694aa6438946128ee4aa436c90f71d0a487a87bcf6f278e4f14436829121ee428ca6995731e15534e8898291258a201443294d31a22504484b52a990e251849548e85291a0a2497f548da91a4b1495486531d0a21c42cb9461100a4f1c43294b11ede35d41b08d111f2a507c9759588a91b4aa4742887128c236cc432828925fd4aa6962947710e2518440393c729623dbc6ba950510da428c954909727ba3a7c43282892ae63c2a74fd1130c7618c474f956aa7bb0d84438859728c24b148258db310ca0a24ab98e45213a441c81a8d811fdd4aa688988710b2e518496288570b6e216c0488e4510ca3b7c75391ed255139161448e44a1474b1403090a327b94c6e14492ff012a4c6aa59c87129663d740f7948ca967365c43894b30e8a21b41e793650eae21baa59c8710b3a4b14a9c885729663f0c7288f4329c24efa728d2c510e239441e7886d0a5e52cc7e1859d2a7215dc80693dd209639dc8c5866f1e4619cc432935d10c552ce7ae81ef29193f0e962880510e21674a9c8e51079e21b42978577201a0f241e083d120fe215c7e18f4310e216749628857277e0a44402953910da14bc2bb93dd2966458c8c990f1256a3d6cac58f771baa425a8b1c291258a201c4028fd10cc219447a89069247a458ca0c4fc3a58a0f3c43693dd07920f4483f904b1cee464c33d8863015e4ba47d38f93209a219273bd04b07920f047e88f5110ca1adc35d8edf10c6535c0578fa71a8e4052728c8711ca23d740f7948c9ca33944438859d10ae365c96295390eae21bc73b84010aee112c7e18dfb1eee375433791c1052e3c62a70d2c50eae562c43794e123154d7605794889ca3394406694b09ca34f1c4388e5121ee0a4406492fe9ca321c42ce885723ce36cc4328289278e47f406492fe9b673b7c7b74d9b889611346cd8db2a5330a247e894a72531555643b83d12aa9559e14483cf10da0f241e083d1258a0184ab3953f24aa3d74728935c9ea30a249628fd10b6e3d446e85419a58a219443186310d6e1a649aa90d51fa216dc42d806120d23c1491e941923d220749b58e3510223a04711520390ca4c4ca2488792226503c7158fe89e470a5c1e7886d258a14bca9c93dd07920f047918dd11186480a791c3cf10da4b14297953927ba0f241e082891e2645cc8728f5d1e45535e1e4925521720fbca6b4dc3a2ae455459090cf2102370a9b5c8630d6e206c9b55071aa864d24838524387f2490a8acd2171d964564aaf4da785125152a28d45101a5441642f8fd10b7a44148af52a98ca217548e3514790f21a6482586a11e0e470c20e842f1fa216dc9d981d2a8234b147e886511e3241a41fd923ca6ab18e49aa54678c36519a6cbd2c51b2e1a6443b94111b2e4b148a3864f01264aa434c885f027e1a3443188771b4e11647b3944709da21e4a3988650d7612f427c829710e221548878eb92a22)))) (q (q (q (ReplayFast.packedGroup 6 0x425c30f909d1aea41fc1e8948e9aeb4f1c6ba950510d935d685194af258a51dc2d89097278e52c46ba93dca13b4b14a3b94af0b62425cac0887110ae4fdc30f8805278e218ca82886d213a41fc1e883c9232e42ac97490fb09064a5284ed3c72a0a21b485192c5295e4f1cac091fd28ee412c2d89097213a4c949ee558190e2165ca57861f258a20149e3885710ca56047428653269e563c70493c510da43c49b083d11ede54bc8898fcea1e34b144388857295e2194742934f2b1e194c704861f0b622014431952f20fe0f448d290f10522415aa97c653100e215c7b7952f22263fca9a7c87110ae4fdc30f92c52966412c6d98edf0d6e1aec9a7907f079e0f44431887910da42ac98990611e920d8442d939b00c24722ac0d2c528ee21c442b861f0b62201c40293c7212e435431e88632a0a21b49a7958f1d3e3dbcac083d1079241848d2885b25d23a9415d8f16a69f218c30f85b1100a412c6d98edf1d3641fc1e883c925d24692a57c87110ae52bc7a1934f1d0a4454954921f23cd4456742887105124bfa954c8710b2e4b1440292a920fe0f3c1e8934f0cbe34fc3298e8510ae52bc7a1886d0792201ca598865222a39e480e8ff51b0634bc9019531246a37c40e84d2fa58a0d841ae8d2f283e3d24a5c93da9cf3365c95483cf17a22aec962880507924d2c73c934f0cc62c1458b9127168e452c1e88a89222a4204a898ab1225a2c4c8a09137227221c42cb8a1110ca52cc4ee880722b255e453d8a93155a553c5879143226a3974908859f0b2641fc3298857295e3d0c4368ccf0522406c5bf946719be55649ad8e871d86480c58f915722a2550c5e38bdb17ee54c486f9091239a538c6e48c6f216653944038f37100a38ac9f18e011ba538ae71591f3109154c640d881d2a613b0e1e792c5100a0f44438859710ca201c436885720fe197c69f86531d0a3d0c1b0835d09063b0c40d881d102e3ccc8c98f4901b23ce48b38e2f04864722761c8710b2e4b1474288571e864244a0f92eb2b1144564388597258a2014954907f079e0f449a7865f1a7e3a1442b94af1e8621b41e493c72966218c88a920306c2120c761901d1fea360c8b28e2f1a6e4d0a901c6530cbe20149018fe323253b0e962934f25520f241e88a8910e252cc4ee8857295e3d0c9e38e85222a0f3c5e8886d0ca63b0a9a7c87110ae52bc95483cf10da0f04851934f23ce0a448b18df122e5458e962887110ae4aa483f83d107920f3c43694af269e0f0485191e71e860a4416a916327be2194ac590d4a7bf479c7a18291258a201c402886327be21949ea863d1d3e51247fb92fea7ab3d0cac59096a69f4aa41e7886d21460f04438934f051237c48b9534fa58a201495483c928ee4d3c43883cf10da428c42b94af1e86201ca59886521aa18c47e885b727aa50641488ea70baa4f8c7008e811be2074a740c865247a3c1440e8e8123d14f569629477160a2aec40283c926960f44544908110e2165c50889dd100e21948ac957914f62a4c556954f161e216c0488631278e4d1488a93d5079e2f4455d92c5100a0f249a58e7928ee2c1458b912707a22a24a898ab1225a2c4c8a0913f168e44dc89c9143226a3974908885b012221944388597142221b41b0848318de554c7368dc322a2396c9ad8de120d24074782927e9bc3554c5a392c528ee2c144388597142220146cb83c926960f445448abb199e201c148901b16fe337c6f0954310f253945e395512ac244a47b990c1267649547cc8e2f094a39c48d7534f95764b144028d9725520f249a58e7928ee2c1458b88710b2e28442cf8593079e21b48518857295e3d0c89383d115122f441e08ccf29662774658886316424d149a78fb91d96544c89f9579156229ec8968a9316262ab47db954f22762c3c89c9157227a3974908941124da0a248b98da72a763c9c9ef8e6d2a7e0ffc200842b1a8648943bb8b7f1d4e45f475f8cdf10de2ff4653931318de318caac861b2a66448c93592a4a8234aa41e78bd115764b1440283c9269639e4a3b8b05162e449c5908fb9227e0f445448863269e544c558912d16263edc89d913910e2165c50894b313ba4d14765957914f62a4c556954f161e455c89e8e5d242221b48518857295e3d0c1e0907f100e21945a391511cb6504484b8e9f0c7618f4a24836106ba554c736917d218a433c8a99149178e2f6c7fb9363203a3fd46c191651c5e4d0e7f0916726854d8e962880520fe51247fb8b2128ee2c1455d934b1512218c9a79513156244b45898fb710e2165c50889dd268a3b2cabc8a7b15262ab4aa78b0f22ae44f48a88e5b2aa639b48be90c5219e454c8a48bc718de201ca718e79162e3ee489d8e5d26b6333c6cb8cb10522406c5bf8cdf22523964ab094e524ea3b1c6f88d1726c648227fbc863012202dc42d8fe10a524d0a9b1c863258a333c4028e7f09ba0ad4159844f18de4bac3ab918510de2ffc197915b25924d8c7e38d2f1a123f8273fc86320fe3a6c80a92e922ca464c73f8e710a5213ac42d842b213248540e9541190ca218c4388597258a20149e389dd1fa219442db885b0122445476194111fee4f4480e8ff51a223f846c1944906c24592761cabb258a20149a58e7928ee2c1458b912716423ee489f8863269e544c558912d16263edc89d913910e2165c50893451d96) (ReplayFast.packedGroup 6 0x21c442b8d3f27ee187c96285b110c6412c84092b32966434483f83cf07a242ac4368f4921f635dc1b08483273e548ca1e954910c9548e868887110ae34fc9fb88630c3e4b141e8907f21560f3c43690fb090616c482590812566548c4328e17238a35baa91d2c5210234fc868887110ae4fdc30f83d120fe42ac1e7886d21f64acca5750d19a7e4204868886510e2215c9fb875925664baca09543d90e2215c9fb861f258a16c4959836106ba55cc6b7939f0b2e50f49e482c32a454346868887110ae34fc9fb861f258a16c4431904b21024acca598edf2a9235749d7939eaa931aec76f904b10e2215c96295492392165ca1e82c31ff60442a17c0ad01464bdca174d6fa8264b141b0835d273e0df4a17539f90c645947179019273e470a868c87110ae34fc9fb908125664344432828925fd43466cb8871210242fc229844b1a7e187c43190d110ae4fdc82592b329663b7c35d94af092e21e48e480d101ae10749798d291ade56243ab92be9a7f4204959887110ae34fc941939311364bfa9c9c8711a7e3d74962885703de3bdc2cb81f303c607ac9419081217e218c95994b3272641fc1e083c9088239147a49195233216e42db8f5125d2216c4328fa70eae3af29c9c8711a7e215c941908125664e4c432828925fd4e4e4388d3f1eba215c0f78ef70b2e42049598edf2726403a69fc8711a7e3dc41e08871217e3db484588649edb3dc47b686d71b2e21c484090bf2096215c76f86bb254e3a8285fc401217d3a869628ea1079e21b41e4919b1a7a495485c8f8f20be36fc79490a11a321cf43b48f1aa54f3f448cd8757254d3dc64388f7100d21d5c4374f719ee2046408b904b21024acca5988711b2e5224432828929a645fa7c1d0191f0640528bfc86325d61d5c3ac886f22fe100479d9337064e4cfc0e88d4f215a21ec13280d51a123e4a95bc2891fa2529c95b54d3851255cca6954899dbe52248074d19852e3462a44c6bb10f23b7c7b88f6d20964b1484092b31b2e48941b180cb017652247d390152792351c437938f1e763ca4209917b23860a5c10e911ea2f73f442db85db0bb24a748bd4f71a1024acc4388f7110ca0a2497f511587920f0414491152a764dbc8c54ddb90b615543378ddb23213dc684092b310e23dc444d92fe9ee31aec76f9081256652cc7b880d11e92412c43888571b2e3a749e24ea190f2218c7508e9b238607f410e94d69d3b0f3c43683c907a241fc43c886325664b143a787572b164bfc437829b0802466c7e891c321e6464c3508e9d1ff220dc93292e908163844a73844ea337074ca6b8d4b1a8a3a6a9e2cedf201d3dc64388f7110ca0a2497f4f7190e24f24437835d06c2412c76f86bb25d61d647b84f6da1024acc438885729563db4432828925fd451e438885729564204959886505124bfa7b6c87110ae4b14a5588632096420495994b31dbe1aec7b694af20fe0f441e480d11e9246648ca8fd10b7216dc974885b1d360184a6b8d4b03a6100485f52b3a58a3a1404992b29edb3b7c43190d110e2215c96294ab210252cc6cb94af092e034406b8f6d1a52451c44d92fea28f029c42b8f6d0d7621e476f904b2392459422f8d6f08ae35c4ac491eb0836107421792bf1b2a409c8a354afa1a221c442b94ab2726226c97f539386ba0d8435d8edf10e2215ca55904b239238bc9c992eb2b1143464388857258a165ca1e829121a147f61ae83611dbe218c82591651c5e52249cf91c0a10321c442b908123fa563c0f794aea3fb4b1484085b110e2215ca5792831eba47f483f83cf07a24654436852910b602449e286b7233621929e2d1fd079e21b4a578f5d258a42042d883d120fe4654294885b01224f144388857250652cc8859056a3fb47f46d9886510e2215ca57928327b947f64388857295e3d748fe81ef1ded47f696291fd210216c4a3b90970ce252bc7ae93c703d6465ca82886ca3fb47f44315081a95e3d74a59887110ae4b140f78ef71d4e42049db8e850cbe559a9dbd08107920f0483f92c5295e3d74438885703de3bdca3b8ea703d64edc84083cf10da428ca57843307920f0483f8f5d258a21c442b81ef1d4e3bdc0f58f2f25062014a598863289221941448dd11ea2559c8d2904d012a4ba49b35449900a3b7c35d944921623c1c1b0835d1b0a45947178fa722ce4ba48cc5081a95e3d74438885703de3a9c9418db310ca0a248408e8525fd4f761448e8525fd42066cb94af03de2dfc9628f5d10e2215c7538db31dee51dc0f58a890b2e167c0f981e311864a0c40393c7296627748fe8863163e1b0435f908121465414436508190f24204432828916922c1466792c527ba468c233947118c2318ca719551072a0e5c31a8095212e504c7e885b721ca35b49d953dd90f22d24432836106ba5544a3851fda58a52bc7ae887110ae07bc7538db310ca0a2477b94770b2e4a0c9e391fd24525414ab9886d21464f7480e92ab212d52be4388857295e187c9fb95810dd23bdc825829105a956064388857295e4fdc2cb9581213a3a149e292eb2825415e7a48e4510c54f1669f8870a13b5604962947710e2215ca5793f70c3e16c44038805278e365c84b909d2b1e4f141418e1710da415c43182a121c618d443c955d1e6e3f7c6ba83d1232e42ec33b92ce9aeb3cec3ab886ea13b4b14a3b94af0b62)) (q (ReplayFast.packedGroup 6 0x377643888571a7e37747ae81ef1d4d377643888571a7e3d0c84092b31bba187c374859724f64bac7fa527b90e2215c69f8ddd0522563a6eec87110ae34fc7a1908125664bfc8408ddd10e2215c69f8f4324f6445443283cf052e0a6c148954d21e6462c9df877b20fe21e440b87530efa1dd47bb883725aa418c70d8dfd1c4a52647088e34a0ff21c469f92c510ae0a449df859324f60f3c436829b210237747a1911510ca0a5c879877b238618f48b8918b2a9a0f241e083d120fe52cc431921f0c4e186c85f92b308d23f5494f8ed91e5210c419783271cfe381c7a490fb22ce03641b082b3246e38fc9f991f522c9381e703886d10c6464c94e91751c3e371c6f78e110de24804a1f88370ace4bac40b9221230a408478385d11a3e0ad4159909a9cff218c23483cf10da0f241e8907f1e864acc7c490fb22ce0d841598e7e9db3218c234887110ae4b1469f82911b2e49ec1e7886d277e42046ee8f43222a219414b877b238618f41e4907f217e4acc2278f991db2426442d92fb0de21df470f5099883a106c431909903a635140cd8fe1215a00cc71d4ed990e234fc42b8291277e164c93d83cf10da42046ee8f43222a219414b90f30ef645c4aa6907f243e189c30d92b31db2216c97d877d1f113b666cb927b079e2f441488b7f2102377443888571a7e3d0c88a8b4716420a5c5828abb07a22a24431934529662774765886526a63b641e4840b1efe29ec5498ab3225a2c4c7db91352ab24d2c556954f161e455c8a89543178e2f6ca928b171f7244dc9a0886d26b64a7c5ff921f0c36189caa6918b22e23f548938fb3228a484450893bf0b260a6c66f907f217e42640e992c91fc653a294fc75710e13f56438875710dd49ee438908110ae34fc7a192b325fe365c43890bf24f621b47ea875710dd49ee69f887110ae0a449df90811bba0a5c8c590f305122194aa6829b1b2e42fc2258f2908a63d0c95994b30ef649ec94f8879102e1d4c3ba8f77106e4b548318dfd1fbe3844a4c529fa9664204959887110ae34fc7a188631b2e42fc225927b1bba0a5c8798291277e0a6c14488650ef6164c8b891c32a9a114c6ab8f29243e189c30d8abb08d24a7c1978d4f22d2206c9c393af25d620dc8c28e2727dd353e431841d22ce387c7c486f110b642646a781d2a2cf3d248b390fb1aee03641b092f7215a49c48b24f8990ca45d47c492eb1eee38d48c286f70dfe206c43e85fb0afe477a94fcbd105222dfc1448b4716420a5c58290c91f6645144388857258a34fc8b88a11277e164c431934529662774765886526a60a6c66f90812a9a365c4378bfd253e36548d58e911c6a45a435286a714f64bc49a48aa513ee5494558920f1cda2c5c896917d1f722c4c54a91371f6e2ab49a091352a9e2f24aac8b0f17be2f148ab954521a149ee1b182f101a143469a48bc117ba2f445eb90d10a4249ec6378ccf22b5487e43888571e864acc90f8ea69bbb4b144389081217e215c69f8f43256652cc7e885b90b5a16dc78c93e903a6216c144829716fe4efc753917110ca164c2cf861b0bb617742ec85d514222a24539916f1bba0f2478291b90ef653a43a9877d1eee3e2cab554e99b2e4754a599081256621c442b8d3f1e86218c8b78bd105122d1c5908297160a2aec9a289dd1d9621949a992f129d244b45898fb7226a556453d8a9307924d2c556954f161e455c8a89543178e2f6c1e092372a4a2c5c7dc9137268221b49ad90c91f6645145e5920d0536337c85f90270eae2ffc96480d101ae00cc856832720654b26431934516420d841ae8c6f2aa6333c736917d218a433c8a991291cb2456c97a92c924aa38bc8b2820f1a8a52ea8dcc8650c7637348e0502788d252cc84092b310e2215c69f8f4322de21b414d8cdf051221946cb90bf10de2ff494f954b1b2a38d48139349178246e406880d7006642b4819841b1aa947560d2819b24a940ce2278eff0836066c85651b9a44a46e26eecd97258a21c484090bf27d22dfc78c8289168e2c8414b8b05157616e4431934529662774765886526a634fc42b8ea70baa29cc9788fd103a6177454494e9225a2c4c7db91352ab245c450885d90bb6186c9df859f0b2616dc42d85ad1e864acc22584531e52355c6ee832f1a9e21e440b8fdf2065353e6a7886310b645bc436846921de4a748ea93b31a9a0ad40538f9901ae4054921845b06ba34e471780e1259537761448b4716420a5c5828abb10c64d14a5989dd1d9621949a992f12a4a2c5c7dc913726824204959887110ae34fc7a1916f10da4d6c8648fb3228a2f2c906829b19be365c4378bfd253e552c6ca8e3510f237749a4954f178a2c3cab690d0a2df0d8c8b750d188d243bc9a48bc117ba413c8dcc36318de2f448dc8bd70e0649ec667915a9a7f21c469f80690eae21ba69fcd3f0d8221e435b8865210221c442b8d9721a24fdc94192b7217e0a240e881cd03420664a6c925521e654a4a69845310b63e647e48d9f1b424bac95990351c8e414c7248f769a53112c2298d29284143464389081256634fc35b886505124bfa69fcd3f21a2070c69f94af0c3e451aa57d0d110e2215c69f93f70c3e4b144319081256652cc6cb86bb10f252bc06880d71e92029c055952320fe0f448555523a6421d5c4375321a6423ceaa57cd3f0c3e420495994aea1a3) (ReplayFast.packedGroup 6 0x4b147d492e72afe112c6ab887110ae52c47a190af051e089411190eb244645c424b8f9b0eae00fc1b0835d273e21bc15a830f10f63bf48c250af9b2e34fc42f83d108a621e49da8fa92102112c6ab887110ae52c48574efd81d6038c71750af90be0f4443c90af10b64b147a18efd28624b7c882918b0abe43cc8e1841d08164b9c431957f1fe24ec48e9922f1eee3b7c72482b5047e4bac43d80d72b1203ac07190289f53218c4388857258a52c47a190811b2e34fc42f83d11f52219470b828922e2493c0e681d11bba3f4479a813f02ca40748e1825f205d3ea669f885f1b2e0f44a86885b08a652c4840887110ae4b147d4881729c63474ab581cd1bba04fc20c918b21e6418c2b18f36aad7205c69f885f1b2e0f44a86885b08963ca4229887110ae4b147a18291052e0a6c8f391c3231643cc41b859d0c72158cab58f371eee4d9480890631bfa3f7c70793fe9a3b217c1e8886308a64b149da84d9298213746ee8ff1052e470c80c80bf209d538e40b885f07a2543442d92c51fa217042d78d3311d607347ef8291052e1d4c8f391c10eea3a7c83184dd203202fc8074fa99a7e217c6cb83d12a1a216c55d88632afe114c4388857258a52c47a19081151621e49da94c1243a37748fe8ff127622dfc8f39171052e0a6c5a381d3245e16745828cdf13ba1d4c7d48fa123853ea60218bd11642218c93c95132a4a449c7d99145162e3ee489b9341242221b49a28ecb26a629ec5498ab3225a2c4c7db91352ab24d6c7438a11007e0f442298879083a3ea484a844b1aae32c431d94e31dbe0ad443d8d1d1a42069c68d89f517ce2a9475f8bf5155a3ec486692812a9e2c448aa90c322a2550c5e38e5917b62fcc5f68eef1dda3bac76090cb18ea3b2476391211cc24ff46378c709dbf218c43c8469203202d405f91c9092e116c8b254b190e242fc82590811b2e34fc42f83d110e24b1422584531aae52c435b86c110ca21e49da841d081647f488290af10b63b7c08b811929a635bc23384d109aa343c14391171cfa3544074943120164bdc337855f2069343e08c8117258a4414973886510be0f4422584531aae3bf48e18d0f0c6e21ec074900b23de03f46908fbf1a361d5c81091f910de0b846d08e2f22be02e48fb4d6fa9a634fc42f83d1201d534ea5886b710ca534c4384edf9b2e34fc42f83d108a652c4360887921021adc43293b5081647f49758f1ca15f42bc42f51fda762369aa58cd971a7e217c1e8844b08a6355c794904b210221c442b92c510c652c442d91fd220a3b7c4328d6f1f0611c423488792aee36dca3081170232407c81d824501d23d2c43687591cc53d2e43292e710be3d1c8da8efd050e3d2a731c7532862398c39e90651c8643cc97b82872069398e78d92eb1e6e40d414390f29b6f4bac78e4f8390ca4b146cb8d3f220a218c42f83d10896114c6ab908110e2125c7c1942f014e3c7408c80b91fb2500481d82391e7e36dc07491ee9e3b4b9c4388759282535be962910525ce218c43888572ae64fc43a98d6f08d221e49759413206a51841438f1d21e63cda6b7c87127e24b1488292e720964e7c6b795770176405276fcd971a7e47f4840885f07a2114c8258edf0d76403c9cfc87908161074962910525ce217c1e888632afe21c41b0835d27e24e7ca1891c906fa4b7c08b80cb1cc64f248e893151e9947f6431904b2102365c69f885f07a24b148fe88650512493c0e68ddd1fa204fc0b291a8a3fb47f469f885f07a23b7c80751fda102365c69f94b110b621c496293f123fa534c43251fd86ba0d84431904b10be0f4476f86bb10f2530471680c5019647248fe88eb273d52c669f885f07a25432840d081258a34fc42f8d9707a252c47b7911310e2201c402943108023cec6d494d310ca36cc74f8e0928f649cca4550819a7e217c6cb83d11ede21c48408df1249f114c6d48ddca1034b146cb8d3f10be0f447b79081249e471c43194b1100e2014438885705123a9c43286311be21194432885f07a253049d891cd2915471e4319113258a201442f8fd10ca2474c8e38daf29264e046d383fb10ca47360e9881b0bfe4732927d0811a7e217c6cb83d12a1a216c9628f6f100e21c442b846908de493c7538ddd07f60fbca59d3b1245d37760e681d11e7e4ec2753c87922264b1414b828910ca205c74f92d5212d493e6cb885f07a24b147b7846910f211bc889880510e23f442d78da710ca3fa46f8924ea10334fc42f83d1296221c46d994d310c934fe43888571a7e42047ae81ef1d4d42068408d3f1bba226c43888571e864acc97f4ddd9bba21c442b92c51a7e3d0c84092b3296616c430f958f0dd2165c88192eb1fe9440e88193d8a967377443888571a7e3d0c84092b329664bfc7a9d2c505120a5c7a98864a9674b146cb8871210242fc6ee88571a7e3d0c95994b31fa216e42d685b71e324fa40e98289052e4efc753917110ca164c2cf861b0bb617642ea863123824c7c9f194451b963dda98fc8650c624c7c42d916f1fb94c7e4328879102e4c7ca074fdd90ca18c48e0885b08d23f741e083c923aa48dc78291b91f123ca42278eff083648546a58d4d1d4600cc015903310f60ad412a4fdd90da21947ee90ef1f1245d46e68dcb251e38843454f8990da1dec7c44ddd9bba21c442b8d3f1e864204959889b25fd))) (q (q (ReplayFast.packedGroup 6 0x21c442b92c51a7e13c443c84fb26e24f3ca3b88070d824d5c46f92cd0c3e509c437924321aa425c432863526aa39243a78e30a84f1d5c43853719a7e13c443c84fb11be13dc966887110ae4b144319371217e509c43780692532217ca86923b245621b48e091052316378c14b845d223a3be40ec922f03424b4a8e0d37110e234fc966886311be4a64a86885b258a217c91d87532232509c43784f110f213dc42b93d32516462c8e088650c761aec40b8f37106e418c70d8e2521fd4a66a13886f26e2218c69f84fb259a21c442b92991d32369c9fb937b1d254a6669f937120722194144942710de01a49628d9710e242fc43184f110f213ec46f92cd10ae4a64a539359267e19bc8c59463029e064c8368f1323ce11bc82590132786029c0558451064e0cbc43d50399a7e13c443c84fb09ee4b344388857258a1aec40b90391e8620dcac58775231655348318e1b0b723d92a13c75710e148ee7e8813f23154dc64318d971a7e13c443c84fb11be4b344388857258a4f1c914937100d2100491d8da710be543488292df10b6509c826935520961aec957948522e252ac08b901f0c2240eca84815908a24ac420681431f36513ca77907aa2e321c4034875921cd52161448863090255cc80a9485017e38b2a13d2c5220a4f1c69f84f110f213ec46f92cd10e2215c43293a70d76205ca1386031e8645c48d091df06c24bac9d593292b12071c062915e9b4f34fc03484fb10e2215c30f93f7274e3bdc432859721cd48ee69f9371080201a446f93c710c64b1491484fb259a21c442b8abb2476217ca8693d3160a369c84b9179209a4d548fe904b08de3bea8bcc85f1b2e34fc278920909ee337c9628ccf1a2e237c9e39229100e2014438887925b213ec5bf8c6f10ae32c44328b47274e1aec40b8e9f207218ec31c9171234216742c9859f22f23cdc9288a1106c2418c70d8ec72aa6379ca7a8d2a9b4f34fc46f950d10b64b1440293c709e221e427d887110ae3f4432885af1a6648ac88c8da703a63d2443688650d76205c81c940f247a4a3c8708f9b281a1de43bb86f322ed48ee55d8d3f1b2e4dc4200806911be4f1c43192c52452201c278887909f64b344388857248648ec5ff9217234211bca138865051241349aa9455274a074499f904b10b6064c789814f1b42425c88394611152045c08c916510f642b47c98d131a12514c7c385290e8a4bac2bb902d1baa49628b2c32723b9441e69f84f110f24b1443884fb11be4f1c431922926e24b348d0942710ca01a43ac90e6a42f34fc03488df278e218c962922909f64b34438885709020d8490b886505124134ab993552096405488380bb016e45946c08110a6ab01a47a1917121cd485e6cb8d3f11be4f1c43192c524520d84aa9921706c62f44436806909e2482427b8cdf199e345c4038805268a2c84438887925b213ec5bf8c6f259a215c65886bb102e40e47a191710b3a51dc50890e713ba2c1484b93552af22d1c73690c90c7649447688fb31e6e3b1c735914520c6386ca928e3529ea2c5c7148ab11f722fa489691371eee2c4c9a093e524222f249098bdf1db948ee3ab8870a487100403492c5100a4f1c4388fd10ca216dc94c81d310b6219492186bb24754dc6438875710dd509e40388570d763a7ca139038a3fb47f41449370a9d701a4a184d3f90e234fc034875710dd34a601780bf1a5246dc07094ea9a7f34fc42f81eb10e242fc7a788651a7e217c1e8908129623ea46ee887110ae3d0c9758f1c9e9f4b1469f885f07a24204a588fa91bba441443886311e9e19bc971885b0aaa158c9738e73272d4b9e6cb8d3f10be0f4484094b11f52377496291051e9e4b8c42d887110ae3d0c318866f0ac615542af92e70896114c9da840b083e445c9758f1d230a3fd478695391c62205c79b880d109154e642f83d123a6102c96291051e9e4b8c42d887110ae3d0c318866f2a7250c496f85550abe4b9c14382251c1248cc84294451eed42168428e4d258548ce42f83d123a6102c6ab8469245e3a4c1209233285247241878e2f230a038c06e8d509bbb365c229885f10e2215c962950d10b63d4c4328289039a37747e8813f276a10648c590f30ac655727a9d2c50c623d4c0e68fd1027e3d527a9d2c51ea60a5c7d04fa990e2215ca588f432102218c7d492e7215e219470b917125d6504a857d2c51b2e34fc7d4910521024b9c431885f07a2114c2258d5710e2215ca588f43215e205c3ab886f2a7a1d4c80c91c325d63c749cb91131d3e4b54337539790e2215c97592e71e864e5c9628225233d470e3a988172386462c8798e9f0abe3cdc70d92eb2aca3fd4262919ea0334b144388d971a7e217c1e8885721023ea4857875710de52c47a184530896355c43192e7220a4ed426c840b083a13749f89019222e43ac911845d2466125c18780bf1fea086480a501990e2215c9f892c50eae21bc96f92e710c63d0c8e19019285e42b48c280eb257e467aa9ec85f25be0f44962885b2a7a4b8c01b815f231654e42c6904101b235dc97b90ad1a464612857d0811f524b9c69f885f1b2e0f44431957f08a6112c6ab887110ae52c47a18879083a11a4857945f23ce45c42ce8ff5203a50bc6c180d901ae3574a18803f273e4bdc15a941aa15f365c69f885f07a2114c43c886308d2107420593b52102) (ReplayFast.packedGroup 6 0x2f6c5fb958906c62f447a08865258a386c8318e4d1c4a329c87f8ec7206e49029d7d2c51a7e1a6443b8d9710be0f44a86885b275a5554432954b10de01a49e9887110ae205c41b8f410eb21d4c97586bb211a1a3443191eb201e4ebc72695899e6e429481b9589018a34ca726c35d10ca217c1e88e1b20c610642088e2d2762031491781d3230a393494793eea11b4b1469f869910be07ac9628d3f0d1a218c84682af1b2e21dc278869910be0f44827957308d20d744389093275a55fc8f5940109b6031405f91b7202a082c9f8943126423812846d2c51a7e1a6442f81eb10e2215caaa93ad258a21943ac92eb2a9621bc69f88770d32217c6cb83d10d1a218c2789093102e4234827835d08d24ebc8f5940109ba136c06280bf1a52457402c8e1928e54eb66cb92c51a7e1a6442f868d10ee21e427883d110c6413c84993ad098211540f584f110be0f44431845308163e649178f4d20a2350405f94baa75b4b1469f869910be1a3443188771b2e21e427883d1209e21c484993ad019607aca00c4f110be0f448f5840b28014eb64388d3f10f24b1434c885f0d1a218c34d8d9710ee13c423493ad07a24ebc88690950eae21bc96f8bff199e337ca728a8b24f2544c4ee93451d96413c1ae95531cda3b5453d8a93156654848938bd118de2c8485f81eb29823cb490e84532afe4ed471693b116fe4fc420e80c5245e284487391cb22fa21945a38b0525da3ecc58b91451f7244dc9a09211216a2f9c7e3830d2b1142569628d3f0d322a2c42f868d10c649e4a89869b13ba4d1476588771b2e21e427883d1209e0d7423493af2aa639b476a8a7b15262acca909127275a2f444368c6f10e242545908ccf157642fc0f594c1225a114c225957f276a38b49d88b1927e2106c01f80cb1d5a48bc7dc8a11243a443466f8e4d239644fc8be8b7f1a2e53945828fab228a2c4caa78fb7161e44ec8ab9341227a54cc90895592a862f2c9ad8bc71d0e2f6c5fb935f17ae2f045dc93491d66558c737928b066e489aaaac835258a365c69f869910be21dc34688632aaa48246678cdf1a2e55f434d83d1278e31bc438887925b2197458290c92452193432c8657100e201454592792a2627749a28ecb164232c40f594032a1a21b45e8885b286253ac9c2926d25420a24736945d15623b5458b8a7b1f721d648538a93227e284408d88a9155a45f45bf8ee7218a45145898ee51f6e2c3c89d9157268244f49089559281e2d248a8954325d640d4847957317fe14e483794531fb1423e43b83d124520a2485388a9080207ac81a957320a6423c72382e124fa3c4c09a9388a81f4b1469f8871100a201c32b86590c9a1a6442f88770d1a218caaa957d07a207aca8693c7280621b49c294eb245250c443c87590512429c08d946110ae205c35d91e50c061ad497580ef20694e1643c885710ca205c35d9385281e386c304911b1e6d55f669f92c510ee1a6442f83d110e21a3443181eb2afa4b1469f869b1b2e21c434c885f278e21dc1e8940310da443c9d1811b16fe1a3443195552412333c66f8d1703d62f44637887925b2197458292290c9a201c40289dd268a3b2c93c8b21151632c4432947326a61aecac28a7b1be2503c4fa8a931cda5494929875710dd5496a898abb2a4a2c5c8648fb9227e45145a3913726824844559912d16263edc89a955926b63a1c5e58865113603fc93a8a111d8e45f47d5954f161e455c8a890712ac5443e0f593c710ee0f4427b829b07fe443c927919ea7474b1469f868d0d32217c431887707a207ac438957d2745494e9628d3f0d32217c43b868d10c6555443c881703d6193440283d100d2494c9b49358aafb4f1c887957ca7474e8c9e38d3f258a21dc34c885f07a21a34431955510f248a4326880710e22194a3986bb2b0a3c2a9d1d2c51b2e34fc34c885f10ee1a3443195552412333c66f8d170cba2c1454592792a262aeca928b1721922c847dc913f278e0f44a018bd110da1a6c0f58c6f10e221e496c92290c9a201c40289dd268a3b2c65882910512226c5bf8865168e51cc8a293530d7644dc53d8df1281e4d045499211156644b45898fb7226a55645e5935b1d0e56144fa8e6d2746040c508917d1f56553c58791572a66550c5e38bdb17ee49d4763956329ee4d249885275a4ea49440a19370a7471d649d1558590ee507c2be83612b094dc62fc81d2aaab13c4aaa4d3f9a7e21da7d7cfaf10bd34fe4388857258a34fc46f84fb09e221e49b88f5d250607ac9d38ef726ae217c432859710c60a249e792b325fd4f3e43293c72452439c3ab886ea1cf01a487353719a7e13c443c84fb11be4b344388857258a4dc49ab86c1279e3d0c42f923b2a1a457c7a4903927ce0a249aa94a71c9244143088ddb1eed4f9e69f903900d23d0c46f885f2a1a216c43893cf217e13c443c93710d8213dc42b886527ce3d4a81cc8710eae21ba7a1c8711a7e4f3c42b84f110f24dc43608f43256640e4432828925fd4f3e4388857258a34fc278887926e21b047a184fb279e237c966880528ee509ca86885b1e6243849219105212e18d498d5243a58a21c469f92cd11be13c49b8885710f213ec9e78805284e217ca3b950d10b63cc487093c70d82490c9aa8fcd06ba46ea921c8710eae21ba870c8790d82215c4328631102e503c3ba90e0a84f)) (q (ReplayFast.packedGroup 6 0x44dc9a09127227e4514508917d218a3b9458a8fb7226a55645e5920d259a555443b8d9707a24f249458faf28c621c485f955319be4eb496c92eb258a21dc42f83d125163ebc144950d10b601a49668119022e218c658903501d248240a191d3279a542481d91811ab21142904c28900d2218c43b885f07a255fc08d8b7f16424824aa1915122ae2c3c582813f22324b92904cccf10ee13c49048d1700d22ffc6378119022e218c42f908f1d8e4b5c7f582ab21114a2e144806910c6217c945937308de059471680b91f7951869e98289279201a44389555217e552c08d9461275a215c40b86bb25d620dc8f28759206a184c1389358a7a7337c9628d3f199e365c43b904f09e2482468b86990d36217c1e8950d10b64f2403488712aaa42fcaa992252a960464454811b28c24eb43468b2110c6277442b8865102e1aec975883723ca1d3c3a987590c264f4c83c91a1206e21b480391b4a06f518408d91e50c26217c1e8950d10b64b6493c9345196240dc7fc8f371e52367281bc8651516217c81b93531fa23d1c5e84f3790be0f4479b8ff920c63ca42288419082252ca9a9cb051d9621949a98a7b1526046c5bf8c6f258a4e2c81b8dd9214a39b4709952520693fe679b8ff91e35413eaa992c51a7e1a64346886310ee365c42f83d10d3655fc9e492252a9622a443893ad2aaa413c80791d923d64d4442d92eb22264bfc9628d3f10ee1a344318d970d32217c1e89225201e11c48ec954b0232045c43890bf00d23cb414490351aae414c6dc9482a22711bc889885f07a2219483c8fe908ba1044911535190be0f449a855538eae21c29e4c8710eae21ba912d2c51a7e552c08b9461275a21dc6cb869910be1a34431887110ae48941b1836106ba032c9e4886d2aa607ac43783fd071213dc42f83d12afe3f648af93d708963cec0af8f1b0ea6355ca84876b1e6e4b74721555390e21d6466f887110ae4b1469f869b10ee552ca3093c917fe21bc1ae83612aa60d8c5e8886d0196489408d8b7f18de22a49d692d92aaa1a6442f868d10c649e49a28d9707a22c846678a8b13ba32c45088d9b09e207aca868e2d22be216c92392f51b263f4409f87532a6e2c1440b86bb206e20dc8f292671eee184c5a393e5157648e26cdd2c51a7e1a6442f81eb10e2215c9628d3f10ee552ca3093c910de032c1ae8361244a045c9d68d970d32217c1e8868d10c655fc8f58fd922be057c6cd8f2911a2355ca848f1b25ba4bac3b587651eee390e7218e2f01d645aca0e8da11e99552e97f92c51a7e21dc34688631b2e1a6442f83d12a9613dc846900f08e21a6c4389555275a43e442d91d908b2130422a90ff204a130c262845725263a1481a8e7b28a2439c437545190be07ac43b885f07a251448378fd1220a399a87fc85f10ca1d5c43781eb1e7b21dc42f83d1201e444c8278fe910ae3cec79e87e721fe1d4c81b9546a52721dc431900f08e24a4c8c38d2710ca4dfc3a99408a11b21c43ac887706ba423487388710eae21ba846d2c51a7e1a6442f81eb211a21bc9d688650d76205c9628d3f10ee365caa584f72aaa1a6442f83d10d1a218c43888571e76421c7d791851d0a024c06280b7231a3f648af863b0c7a1d4c69e8f371d3e467c80a845509ba495a8c2d2c51a7e1a6443b885f07a2552c27b908d10de21c41c293ad10ca1aec40b835d06c21d4c034886510ee4b148c28ff5283e13147ca8e9f233d421e84390431e7e40b2846c75710e140b60628e2caa974b1469f869910be07acaa54d9d9b3a40b2aa5d2c51a7e1a6434d88771b2e217c1e8950d10b621c4aaa954b0eae21bc034908d051242fc96f8faf0d1a218c97f90e71c920d7491480ad08e23ddc0698fbd0aaa05e40b2946327124c940cf8f13055a542481d8d9d23b94bfe3ac8870aa9721c484682892a96025497f554ba11a0a249628d3f10ee1a6442f83d10d1a218caa5928b00d2364423781651c5a3ef405a80ad01464c9aaa5c8710eae21ba846d08d275a55549628d3f0d3221c442b8865102e1aec41b87532a964fe43e187cf249a53fc70d554ba58a34fc34c885f0d364eb4aaa88652a9621bc96f887125d6423443b83d10d1a218c9e980692a1a216c83c8f4110da0d8c8039464a0f3215c43287530d76205c8898e9f20f23fcca958f11231a1dc43b98fd121fe3d1c70a8e1c9e834b1469f86990d3621dc6cb885f07a2543442d93ad2aaa2194aa5886f00d24f4c96f887110ae205c41b8f410eb21d4c3a792eb0d7642343468b2110c632c49d792cd2a420d8404a91a11eb246146b890a5205a3cdc7fc8dceaa432d1c545885f24f2544c4ee93451d9621949a98a7b15262acca908abb225a2c647dc913710de4f4c5828b131f6e44d472e91271f6644e443b84fb16fe55645e5920d26b63a1c96683d12a1a216c0348c6f258a1d6450892df102e20dc7a087530e9e4bac66f8ccf2412345c96c94df1cda45f47d5954f161e455c8a89543178e56248d08f5925e63b1cab0913322523fbc8a98e49219e3ed47bb4ec7a412345c42f83d11d8e364c6548ca7086a106481693b11b3a48ba979d18525e642946c48f371ff2373c8c14f59a5d620dc3bd87750efa386c8318f591c4a43fc81b918d1eee18e46fe8e351c22383c38c93ff2006401e0539006ab13217c1e8950d10b62194962836317a2) (ReplayFast.packedGroup 3 0x8710eb2217443b92c510ce0a4408d9316a58b4b1469f869910be07ac9e49225258a34fc43b8d970d32217c1e884f723b2130c25a84550982131422c868d10c6403c238869b2a96046408b88a9275a5554438957f08a64d44225885b1aae43fc81295531e7a4bfc6bf9575055655a2aa9c8710eae21ba9e4d2c51a7e1a6442f81eb279248949628d3f0d36552c08c88a90d321a3443188712aa601a48da886d25fe49e28dac85f236a50bc8035279a58a34fc34d954b02362dfc3468b210d322a2c42f886324f2544c82793d32542517455889dd268a3b2c9368e6d1daa29ec5498aad1dce2c647dc94611692))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000020000000100000000000000000020001000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000020000000100000000000000000020001000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000020000000100000000000000000020001000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 96, 113, 188, 221, 248, 253] 0x2100000020000000100000000000000000020001000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ false
    have hv : Q7.OrbitH7.ext p d 110 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
