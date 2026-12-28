import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12789e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd5da4346)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1111a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1328b4)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeddd4254)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11fe38270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x420740c815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac728e3)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x117e2844e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdcdb224a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f45682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10d613424)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4f01e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf55e3258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x126e46274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe45c124e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11562326a)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd9dac248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba16c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf15db256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbbd702de)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a844)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe9dcc252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x6b056)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12e82c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x13c848)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438861) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfe5f525e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c151) (leaf 0xe35bf24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd7da8248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb8d6a236)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x121e3c272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d638c6586b)) (.fork (leaf 0x19626c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd0d9a244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1035ff3fc)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1378be)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12681c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615428)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf7de825a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1d239c64869)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121892)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x10a16f) (leaf 0x116e2626c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10c611266)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x85)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12c8a8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xbdd742e6)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643484)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11de34270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b448831) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12f82e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124818)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1398c2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738e3)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x118e2a26c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdd5b324a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10de14426)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d8aa)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x3a43c86d0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe615429813) (leaf 0x128820)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10716f) (leaf 0x13683c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12589a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf25dd256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbcd722e2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x124e42274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1422741081d)) (.fork (leaf 0x1171a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeadce252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x138840)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x110e1a268)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x79072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xc4581300)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12be50278)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 31 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xc9d8c240)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe3dc024e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e2226a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2444788b) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x105169) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122e3e272)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd1d9c244)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdedb624c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x101dfc260)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe65c5388)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11762744c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11518f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdc5b124a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10ce12422)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf45e1258)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d88a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x125e44486)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10760740c)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xecdd2254)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c4e89b)) (.fork (leaf 0x10e1b1) (leaf 0x63e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf03de)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12de54278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfcdf23e2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe25bd24e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2d4568a5)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd65a5348)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1622b41882d)) (.fork (leaf 0x15229c52889) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x108e0a264)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee5d5254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139842)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x102dfe260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdcdb2362)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b44682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10de14266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf5de4258)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xffdf825e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c1380)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac668cb)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x115623444)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12581a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a8c4)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e26c0f81b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105e04262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea5cd252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb355f2bc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11c63126e)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023c4768d1)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110619430)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x73066)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13c8c8)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x1822844f89d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfedf625e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe35bf37c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x114621440)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x109e0c416)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb956b236)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12263d272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd159b244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb155b2b4)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11a62d26e)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12689c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf85e925a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e88c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12964b276)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c54869)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcd593242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1308b0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe65c5250)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11218f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdbdb035e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x7)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf3de0258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x11d80a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x125e44274)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x107607262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12a8a4)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x12d653278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e899) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x10615f) (leaf 0x12f8ae)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x106151) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124898)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10960b414)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12163b272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1035ff260)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x111197) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x13783e)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5a034)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x128649276)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x1111d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1368bc)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181ed)) (.fork (leaf 0x10d18f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c2884f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1338b6)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12c828)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbd5732e4)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x125643274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeb5cf252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456891) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4d897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef25c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4d82302)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x109147) (leaf 0xca58d240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe3dc037e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e22442)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 7 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1318b2)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe95cb252)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11b62f26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6a054)) (.fork (leaf 0x1be2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf95eb25a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728e3)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b1360)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45282d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10d613266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf4de2258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126645274)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd5da4246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x620bc1682b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x132834)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xed5d3254)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12781e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfc5f13e0)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13d84a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c158446b89d2237a234c0930379119e086810f04f5119645288970795118e45988f088c31bd437c827888bf0c0c47887530e990876477872d043a1cc2147c45505170a3c145826c88ab08a41f74293852a0a4c136444784de09d413d44459ada35f21f4c3e9179d110e1f48bcc88830fa45e5443f87d22f2221dc3e9178d0c4e1898ae288730c4c570443786262b7a219c31315b910c61898ada864f0c9c56a4429864e2b4a213c32715a110961938ace88470c9c566433b86762ada210c33b1569107e19d8ab2883b0cec558441b86762aba20cc00b154d105e1c98a4e882b0e4c52644138726292a208c3931491103e1968a2c86ab0d5450e440d86aa286a1c2c385141d0e761c28a0c864b27fc1ce832513e1102e1ce89ec88132364320440791b214ca202c8dd0949100e46e845487ff236422243fb91b2110a106c8db0419025e46d809687ef23cc45983f58ca61fda1f8c6f711e10fbe17082d087db0b0424086ff08ed0fae08288e087d32f0c0008bc487bb2ae42988aba879f062447243b3810a02021d6c7d50fae09e21d1c8e30ade090c21e805111bd05ce0b9856e805723b4122802b04990e86471856d12d615aa1cdca25144e0e2e24688e6867b1284478433b95560b24556432795922b2c0a3c8e5028e23a429e88f286472ae449d8aba86272b5c1768ad88617131c47540f9952e2a54534893514d503be53f80ef1501002e0058a9114fe2a04183800b071a0e4c54880f9147e293c530800b07260cb454880f9152629dc53c8a6914d6297452683a114790c1e529893314a903e65408a7f146a24a451b400b874603e41c98a51071a290c1c58a3306aa288c189830b06460c9c19d8307001635ec6bc89b28017002c4e04307860e273a19dc33b13b10c9e19389e686470c8c4fb430b8616281a189c33d142903e61c9838d065a0d541c28a6514ce294c52a8a4f147e290451a8a37145e287450780f9064a0c4c4f789f113d6277c0a489dc81f327fc4fc89fb01f20e6a1d1c393071a0cb453d8a7d14d229ac1cf8a61149e29041d0ca2d144a2494513439f94d629a4529892f14a90e761ce89db056e27721cec31313bd0e6e27a88e08727291416f8a46871b0cb41c58a30865b0e341c9832d064a0c4c5008a0313f627bc4f889eb13be04c44ee4393870a28421c6c355143d0e2e1c58385067a284a1c5c35514410e16504800314150d5650b82c114310cf6185832d14090c2e191830b13e90c8e193832313c90c9e19d832713ad0cee19d833d1af235dc4d8433d801626fa19dc30713990cb6185832513e50c2e191830b13c50c8e193832313a90c9e193832d1aee35d44d7432d801626f2193c30713950c96185831313c10c2e191830b13a50c8e19183251aea35cc4d64325801626ea191c30713910c4e18589d106260c8c6b88d6f13510c8e00589b686270c1c4e2430b86160c4c6b98d7113550c4e00589b88617271c183c8db1385002e46b89b4801300244b4800a860b00244b3800a85f700244b2800a85ef00244b1800a85eb00244af800a800f00244a4800a800b0014488800685db0014487800685bf00144868006800700144858006800300044848002859300044838002858300044828002856f000448180028563237446c88fc84f7236c46b88fa84f3236446e88f884db235c46d88f684d323440054267918e002a132c8730015098e438800a84bf21bc00542558cca001a129c663000d08e633080068467197c003421d8cba001a10dc65b000d086632c8006842f195c00342158c4e000a109c6250005084630d800a8413186400542058c2e002a0fec615001507ee2aa800683e3154c00341ef8aa2001a0f6c54f000d07ae2a6800683cb152400341df8a8e001a0e9c545000d072e2a180068377147400141b98a36000a0dbc4b9000d06d625a8006836712c400341b1895a001a0d7c4ab000d06ae2548006835311d4001419588e6000a0b7c471000505b6237800682c711b4003415b88d6001a0acc469000d055e233800682ab1194003415388c6001a0a8c461000d053e22f8006829b10a4001414b884e000a0a4c425000504c62118002825f001c2108004825b001c20f80048257001c20e80048253001c20d8004824b001c20c800481ff001c20b800481fb000c20a800081f7000c209800081bb000c208800081b7000c207800081b3000c206800081a7000c205800081a3101400440cf88060022066c3ff0011032e1f68008818f0fa400440af87420022056c39d001102ae1cd800881530c2c00440a7843a0012052c21b0009028e10c80048143085c002409d842a001204dc211000902660f6800880ff07ac004407d82b6001203dc159000901e60ab800480ef0554002407582a60012039c151000901c60a7800480df0534002406d82620002035c12d000101a6095800080cf02bc002405b815a0012027c0ab000900fe05480048077029c00240398146001201ac0a1000900ce03d8000806301dc002402f80ea0012016c073000900ae0388004805301ac002402780d20012012c0330001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12ac4784477858211da20fc50111c1104e2f288ea870b177c47543078bb623aa028c05111d902de20f80b7153e2a8454b8a9501f20c1c05b8a9f01f22a5454b8aa10a1a2a045428a6f070a294c1858a54860f237c08a8a7f150a29bc1c28a53017a295205bc66108262a0453f8307082629fc3398661016e0e145388a570822186c1cd840d073a18bc20589e9122e27aa339c41314fe198446f8a6b14de02dc1c2430794d229bc1838384816f294c05b8a548ce332142a48c868cdf1774475466d91ce122c44b85310b1505de0bb88e2817f030405f826c8cd7237c2f7848b08f119a64728143032e064a083c10711c11996017827a8c5f18bc4fe441388262a221edc3db1a81198e1ed8d3e8cc3104c545439b873628a230dc61b1471197e42c88328cbb23b40258031048d196e47384890cb3239c2e0858e8caf346c4318d1c8c8330dc13b8c388c7f2dac2e28b6c8c7b239c2df852b0b2518e66428759190d02764768245013a091a31bc00504f518ce5d481e7174d18c65bc8b7b16d62db45af894716ad16c62d888e88c1b0b3c49682d88493092447644ed91be038449580de89af17b42ee44a390d623ca229c8ed0857093448a82488833080c477406580ca114c47044159086174a19dc8f5081e128c19d419183222392207c897113623bc1018330873f0b544a882ce87271d543a88900871b080c1ec83308677222437b88ee865b0e240b0836c83cf23ac19681e711c90cb630688e085ff0bf417f88e1064f127c28042b5856a1d644774323861a0dbc1984313856e10aa077c8e70b2626142c740ed8a52162a061c8e90a7216fc2d9400b864618c4189832706aa2b1c19d8415081e002c196838d07262a9c54a8aa914a60e7c0768a5514a62a5c54a8a25144e030c26b88de81db28b452080ef14aa294c54b8a95146a28dc07684ed11c103be5278a3d149a298c53b80ef1519103e2078a5d083203e45394415883203e420a8a77151e002c554463195ca2bba191cb03160218c4578832315e518c61aa8ac3085210e4210cae515d90d56210863108262a3c1aa841514f118c65528413151229fc5408aa3152e24dc54a441386aa29d4539839f070b0c9452c4355864a103c52f4325882618c43198355070a18bc1924633873628aa318c61b147518be31788e113f2114c4fd462f93f201944fd462b976a001c5db462797e200145f944c791da2ffc1168c008607131c4708cb1060632ca263ccb1098e32ca25ecd1106fe344a1edc4bd1a7a0f6c69d44bd897a23d2312cd5d060a357a20bcd650012359a20ac40f14c6105c30d838d147d103e20a86250736103a312c61b14790e6e51288e7144e0e6c04488de8c4723c45f1865517c906f60de88e88c43239c44a861f8a5e162a30dca35012a28da30cca95152e145428982b0831b30c46228c47186e30e461589571845062621784e080e323940c480710319185e158861585be09ea21ac4350add18261ed8879079917ae00082270bd517f637289008bf31b0c366844f0b920ac436e89008b931b6c2e445eb83f207ca2e9c833132e20b22cac4850b2917362c888e68b972064400433f99ea0cfc67b45c98dc20ac22e3c843106116be0a380950b5e06f2140c28111d916ee33e868305a116e639588ee8b13162447345a1850609f413d41c7838e23a21e4c3c911e9161e47a88b30f92220a2bfc7c30f8a09e22aac2e711d9140e47085030aaa142628482b08aeb23b4126802b06720cc405285748aef119c02480e28aeb01e413d456b8bde17b42f988df11c6013407145698ca61d32273c4e711bd159633d868104f1155e05a88e080cb0194472431986360c64136455591c2140c0d58500888f111c12345538e5a23ba12ac8f10e9a09543a14551909a080c122454f99ea203467b437f86fe23b2204c8ed11de08743968207081107465b581d116d9153623f84e0844b1c4c11244bd9a7634f425e889911dd152e2fa85dc8a931da43b182b08a8f24f40c74545901e204c48045438966220a2a0c74711e114fe3e687cb04f114f658f8b328a671944293c74d12f21d1a084c10911c1148639a88ee8a3b1d344bd874a8a37237c0da81b309bd14463fd898d0ffd143e69282f71a4d09560d882548a1733d467b881910360ac2279c8e103c2042a277c10b11c113ae2fa88ea89d323c43d084aa820b23844938104867b0b4c4ac82ce812b025419e88e089cb316c63742f5997a0bd465f44d59a8e135201ec03d11d9138e4ad83ca89bb16e447444d9861a0f1225cc4b91aa1135625c8d4e854f0a9c47744c78f5e23c210ac7fd11e506ee10a81ba854f0a9c4a682a8897b34ec1ef8d3c8973352c17d8d4c896f257416b44b38e1a12ca0d4c1a904f10fde47987c907ed12d6478879d0e9512ce38582788327064c47244b1836a07ac15841bb837609e2251c335129a0cda12ac2550561123e5b581c916d911be23788ee844b1c4413c4095812a23a425188f0812f23a447884a3012d087e112821f04d90226044848f11dd12be4748143038d12b616485250a3d12ae3a5898f0e9112a60d388e8894b23c43aa88a90e8912860c688e489231b1c4c686ca891b225c44d82a289071f443e9827888f71a0c43086c288f3139446f447587ca230c474446d8ea611b2239c2e705a211c614b829904d911be10e873108db)) (q (ReplayFast.packedGroup 6 0x237c07489230cfd104630786d316ee186c1f48b890822188c36c8b63084e306431486e516f21894621862b09ca2e3462b8c69083a10cc60d8c2f188a316463586ef18fe1c4c6478723193a1cac18186b119a212e466e842919da105c67e84d50886198a355c08701c91aa666b8ce8887f3334654843e8d4f322464c467998c631ea317cc6318ed18ae61e8c528c53304c6134625982630b2213c62b084d188e31586228c372dc45c2461796e22e2a309c50f16b5183e5a28b5a8bfb2d145b044d789ae2cca20dc41b1621176657b8b10898f106c585443b95ee2c2a212c40d0d5630fa206c40d0d5230a2206c4c7081a109421d8bd8898f131c60a440d8afa10343538b9c8afb15dc33c8b868aef14d43178b728a6b143c3148b5c8a1f143c3128b468a1f135c30d8b3489af10c43078b208863106c2188b0c87670b0400982930765106e211841b15f1017e475816109ae238a01bc01d0036237c05a8576801f003c00682b700be087c01b44bd85061b7c374827d0c2d129e309853488bb1ed422e4459918a1c5a1f3c8c5094d0e5e46685d88613233422c41e9919615f20edc1e903b5083e184820e813f0c2404f4395872e0e521a6c3e706990c9619286b4873b0c94542839d0bfa2a72211c3250846143c54343db897a0f6a358c6b107b51cc66798d028e5f33c4681472d99e63402395ccf11a011ca66698ce28e47334c670471399421102388cc8319291bc66408c948ddf320c64946ed9902324a375cc5b18e11b966198c488dc330d462446db986a312a36cc437183d0fa65c883e88daf2e4c1f446d596d22df2369cb6716f91b465b48b7e8d9f2cec5a846cb967a2d4a005c00b16591b060058b2a8d6b2a1421143258d6a0c9452d46b594ae29c220bcd55082d10e66a98416885335546ac44219aa6356205bc0b71629102e05b8b12801702dc0058b1686ab102c57d40b78d6a108421c8429016e0d5456246b588162bfa359c40b15f9105e6ab84168973352425c43db9a6e0f6a331cd330cc512f668784bc8d63343425e45f99a1617e2221cd090bf111066578442860732b422042f599560bd41818cb685eb0bd466146ab984a1aa62638c10886f2f8421b443397be10ca213cbdd084d189e5ed84268c472f5c21244c78876131c3138bd50c462f9a313c62717e9131e2638c0287d32e941f4441d97461072208cba1082118ce5cf84108c572e6c206443b8d4e10ec3158b990c662eaa315c62b17711a9e5c1867996de18be5ac862996861896598861b963a183e584843188362bd2211ca9b0739106e2fe860f0862108c55e8a990835183e5728ae68bfb2a0c287ca5714d90e6e4f5839a888b27a41cd4417888a105c3128d62882f105c6b54445888a143c3128d608a1f105c6b444bd8a1e348c25e8d188a1f143c69645f98bf2348425e8d168bf3143c695444388860c0c65d444385ea331a220c441060632e2220c2f5198910fe21f8303196910fe17a8cc0886f10dc21f862317dd10fe3138bfc886f131c6054433886610dc3118bec886f189c5fd4433898e3022213c4270866188c5f544338c4e2fe2213c4c7180d109621284270c462fa2213c62717ed10962638c0487d30fa42128633176510963158bc0883b110c20e8633176110763158bbe882311042088633175d10463158bbc881b10fc2068633175910363158bba8817102c21b80b71582109a205cae515d50e761ce8433084a107455f439d95ca2ba21cdc4110c360e6c206839d081618ba21ec43d00a2237a2b4cca705d23292121c7ab11e1038e2de85c10b8616fc2fc86490562113c36385c90bf9038647688df009a038c0708243124216821f2c3e50ad223ca099c2c902ce051409945cb91e619242e5459b800219e432786288b2723cc2cd85970fed106644a889b112e106419c4081858202c40498080881f225420745918f3a1eac3d4855705ad153646f84c10a9912a61fe882e87db079c30743c3916623d446088bf09520f0a085c4d107d900b6470802d004e042a1e5c8e70b2625dc2c843c791ea0f2c4ae83c6820b041408446a5879623d2351c3c311e90f361e688f48b6f16dc47445b38b6623a22c7c58f11cd16362c688e68d43164c47345b58b6a23a230ec0070c3915be2b788e285470a8c477469f800218a217bc2f710ed1a763fc88f28d37200447942fb85f62322333c0050ccd1a663fb88f288031ffc4794305860a1002072c0e511bd138627088de89bf137c46f45e18bc223aa2eec5dd11d512ee16f84ba8d2f1ccc47746958e9623c2349c74511e11a463a688f08d1f1cbc4774405812a10120f9c00103e51a3639888ee8d170b2409942a1854223ba152c2a511dd0aae15588ee85530aa447746898582020206fc0df11bd03a607488de8d07038446f467f81c6237a073c0e711bd091612288ec8cef0adc01b418f831e239233ac24311d9062e0c588e482ff05fc471417982f2238a0bac17511c505ee0bd88e282fb05f4471451f8592147a0e0c1c111d1070e0e188e8837f06fc47441c5838a23a2126c24d11d9092e12588ec848f091c476456d8ada238a2b3c56711c519ce3a188f08cc3221c47a45e5911623d2004c00911a9178e44188f48bbf178c475458b8b16239a2edc88911e9141644288f48207040c4704101820223821e2c3c511e9140628288e08957) (q (ReplayFast.packedGroup 6 0x127423b48ab80860912318cb7b0c622d545af442f885e0c4a2e8cb6b0ba22db2437c48310dd14c61b788ec827f04fc29888e2816302c4059826c88570d1c479827b103210aa453c897110d197604e865d04f522966478cfd193a33b4181889f909e337244dc7e30b150a9626984d104f1080647782010549040e080892b0205226604a8672912311b4478488f8f3a19ca445c8b711190a9647782ab12460a92443c8ef0406221a444c54b11d5221e47782ef0555221644288ea8b6318142d8405980b204121c5c5ef09161382044c089071522162f685dc9107225c4464881916a2232223c8ed0446111a215c0030561028605080a3085521fe47682030ae921f6328869e90ef2254446487591d2071449381c0831f23940c7891b032121ce325854090e31eec437c8b3111921b63dd886c8be7238c09f817a842717b42f9817880730fac01c810083530ff422a414d829a084c0d4486d916612cc44646839846310c60786288a131a0c01d867e8a0f141c284486b84061232433c8ed04060dbc12248658222044c47f4863814e09ea3fac8e30a5e210c2b344d991ea0f6426c477d81f2108c0b78a7e8e270bb415846b3816a237c18584128d1f23bc290868e888b23ac262866e87bb11143fa435587ba2c1c47288e315e6067c1aa8b0f1645195e222877c8ad315a4389443f8cae15a421f42f58ad20bd2313c3dd0d65188e3d986228aef1ecc313439b87ba0e6c2bb8b8a88671ecc21946d98f661b62205c3dd081521761ee835488370e6c1ee841a816f0f7405b440d87ba1ecc1cd840c8c270f741cd86128a6b0f741cd8534884b0e6c1ee87b3084a314a263c39b07ba131a2bec3dd073615f2429c39b07ba15dc5c244d787ba0e6c26b443187ba0e6c218442387ba0e6c21140f987ba0e6c07c44118cae1ecc22285690821143e1ee839b0a1e2d82367c00b0d9d1b2e00586ca8d63111435843db888a0f6a2fcc4450bf1110e22284428e53195c39447238cae1c8a181c569060511062b48ca30881214632b8cce909f195c668484d8982130c13c484b8982130c1d648498c622cfc5a445d5907220fc48045d18baa1744158484591e60ac43a6864904291c0e073891301c91c06380870304f11e6644987989083238405a81069077062c4a08192906b30dc25e8c38811302244734827844e08ac136482591ea22dc2f1481d892e1502286ca970a1a2a5240bc39b07ba2c1c26b48138f3a1dda407c44519de1fcc39883db0886203625c866309aa203a360c5ed11cd002e1ee86c110262c14408880d0015204e205800a9023067c578465799921d7466543dd95722aec32b83dd11cd195e09f88e2888b195c479439b90220e6c21e84449023238c476844500a60e6a2b4c56911d9203e6ad8416901b0d5405b44cb8996126423b4741832e1d02405c8b50f9222320b7ca97022a2a520a4c16f029209e2400c2790a7e14ec256476b8ed623a23ffc8b711860f32020c0410ced107e0a48131083d14062808151083d1ff647a88b70bb514864ba85208ff708e410d868e8a071e4c4b9875880ab2384158844f0a0500f601e80550ced1d6647385bf0eb11e4e47385bf0a5a17320f5c58b03d6163a3b6c8e70bee1db2178c79305e223b23c9c79311dd1fe6022867682c7029c15c827a82b7058c0ad84de8fef193c13c47998f761982047c08f0f3106c633987950d2206c415847f599de1cc43be87f399fe3394675462d8c5a1a7a0d1cb1903462c6a3f8cb25073b2c1c21d432591ce16344c1858e81f30c9407c839c8fc3305c61547d1963215cc58d419f9632067c58d452791e211b429384ab0c96125415845278a4e23c23e7ccd919d51f1e21084388f6f2d045a447b5835e0ac2118c237046209b2363c6c713161b223d9cbd1040e2f4a3d8c691036219ca3d7cb6b0ba22db23d1c497056109962de87a2824f23a42df826482472a5c54a8123024e09ea3d5c2b108da191c3a747a38b8624023cfcc7d191d1e6604186888f2f0bf4470406180c21d0a3cac8f10c8e1a4411c86cc8f2302ac47f478f85c60b423c6c56702b215b23c5c83d108e24023c3cced19f91e1617e860c8f07194c43086cc856b0ad413d477d8d62110c25c86630842135421c477b8b820ac23b9c2d512a60b423b7cb4916bd1db6295858a8ed7170424b85b48ecf23c423682b10c8e1a4223ec47d08ed1d964708507092a1402249c37106590f7e45283df11dd06ce2c581b30b9902ee24988e8817302e405d826c8947128c1c486c28ec30c7419583cc8b6f23b41b9804d0489099629c85b684bf097c132882e8e930f643a4417f91c605e449c817e8ebf238c04e819b02f1144628888f28ebb1f3c479475b848e252c12547598a5a16323a9c7bd0f7e09e20dbc8ef0912163c0db868c8927124c2e084dd89ba261c2da41e38f7a078a3a6c80910160ac23a5c1610a96238a1c5c38b11bd151e472854709411d261ef85048e8f210c41b4745845202ec38b41e38c6a166a0eec1dd03c623fa3a1c0410176057c33b4741827a05f239fc1a7034a09b239dc8ed008a1cd239cc1450d151cde0ba893f02ed066e0cb819b04f51cd6476820306fa0912399c8e30096066c0bd4717808605a433b46d3899211da35ac23b047a09b2326c64d0d3d109e3c1878111da237c1b9804d048d081e10388ec81d3) (ReplayFast.packedGroup 6 0x23b41be867493af1a9c61149d591e223cc6a188c11a89274e62689d3189a23c437d8c4e93a723bc1488c4e8d972cbc59c86ca8c632d94318474991ea1f242f245c587b223d41ef8749134e176a19ec0bd097e1e5c19e45838b8a073c47444b18b0619ac2708157096127462c584b10b1d273e0dc858a939b04e439c484991d22d5c5b18848939723d41ec828d0789143647a850d0d45262e645898a93930b9c4da49c7913e33b2455c2ef1155271631489c38c36188a4dfc203137d270621e805311c526fe1ec8338937b014c27049bb840609324dccb6b039a2db24aac2d712aa0b524dbc2fd016a0b4a4dac2fd016a0b5a4d9c9ad11c22a040b78430936309e4382869e935f0a6c16748c38e1e1c1c37b88c305ad108e4d68423091d26b652980bd14a925a65a58b5f12d126ae37988f0935317ec61744d987b20c3426c89450799263e17180b505a914364b083c88847108c07c850d1501100610a898f0801267e0b3816908e123ee16e88fa808f237c0878046933723ac2f7866e932f30dc2d08c38932731140c68c37187225ac60b86df0ba2264620e8b751711263661b87131871262e17a8cd8928f098412d8248924f18943d9425d80ca097436146598cb2249a2bbc139066100fe151803f055510764a3857687d3251c3688b6507d22de436c8b8d0dca107427285fb0dda30bc3918c450e56316449686568c47251c3114989928e107236bc9470dad26164a383e8881b251c2064425928e1092208c947082109de13b82469307163c2c584df02a212c24becce511e610dc67683dd0e62336432b8cd50a9e33f2497c8e7091624ba4bdc8ed051a0b842dd40c18182017433b43d791e211d41fa43d387a60f5c0cc40e987ae0c12023c8df008e03a24bcc8f5112e1bdc33049778a4a17ca4bac8f50e0e178a3e2c7c512091ede5bc86310c7e1eda4b9c7c508291f661bf87d90eba0cc24b7c4750d3925b647888bf093a24d22bccb190af22c6a4b5cc370dd230e24b4cb77167e183a4b3c8f30d32267c34e46a999f233ec2a78cd50d51259667a8cf7103625024b1c89310e1257e198813f827e239a4adc8f108da248424b84aa86470c8c1b7895980f20ce24abc8f111de11bc243892092a7075c2c548d9812223624a8c53b0a3d253647a870f0bc525261ef83d90bc9251e5cb81d7172902de05b8b07161d250667a842b19ed24f643088f29277239c44a858a8f1f239c44b848b027e17bc2c5450187fa0aa6146878e81bf127c280405b810e037c02d82a8899b238c2f687f4899323b41b781f9048911fe4728161079d067626484cd04f106660ce819911fd11de23f8476926f24042e1889d0b1d24d6478867313321a4a499c8ed05c2080c015492f91ce225c2fb89108ac3157c2b0858a925b31ac67e8c7d19da323c485889e92572bcc2ec88e316462c940cf8b05087524a634682e911d9213e110884e917722ec004492783d60ac2492c70f08a9248e6458c8d0c7231d431746558caa23c236ac3130da91c3e38788f0924323c423682b10c961a4248ec1ef074123ee17288fe909f0b8416c47b39882190434146d580a623b2368c6d50da22dac5b68b6316ae251c5aa413b82761ce2394c0bd0bb918ce47d88f48ad315a4394444188821ca22bbc6330aed102e2058b26816f02dc5944729909e1ca221bc84f19bd10ce21987b3086e30822ffc433183917ee2198c1a8607327c1814173887a05ca0ebc5fb11ce17fc0eb88de8bf7238c2fd88e6919f03ec467490381fa1f542b282070d3d02c646f810f0162039a0dbc1b711cd235e07d890291171bdc44543f587ea23ca443c3df110d229e1ef88a68e831d0447145038a06239a41dc36f06fe174a369c4810da51c5e1178716876700341d9430b81fa0c2a020c05d0081028605088ec8e271b7c2d086e90e2510ae1a4842a8ff720ec4724521843623bc11c85210ff51d6e292851e8dfb1d6c47641e38dfa078a045c08911ae022a3f8c7f10bb3189c2ec46ab8d56237a48dc8e10122041a1bcc6870d0a09e21bac37906ea23fa48bc8970bb5245645b85da922314942c5490f8ca623ca28ec51d11e11e6647a86f711661e62486c8b311e5242e64e830292131d743e483c48ffb23d437b88970ff923f637b88fc920f10f412249058a52147a481c0db0dea194446748fd875a222a47dc3c50d1223da445c897111523e6185827891ef0c5418b826c885b10b418948ad890222b246ec2fd05b50c2e06e80d9100102f605e830b11bd0426470810712360422391c5690e450106059815f0081233646688d111fd236e21884d70a7a067c5824123824623c431c88ee91b32384083891d09dd23563dc88610e8d214664582f590a2326c17a44e791be11e44b584e6857302442774123990a0ae464341178042007c54b8a950246045c46f850d11c1234e30288e091a330dc1408c38919f15fc31a869e919b30e461b827f11d91a9e61b8957187110fe353843e9197079c27748c98a9e33ac66a8cd8918f134c268853e918b1f34415447b8ca611ea461c2e111dd22f6475830712fe177a289c1150a26237a1efc3df11cd11f624e847c87eb21841fa47038e06237a116c22d11d922be051827a8efb23a45aa863f0e132d7c5ba448f91be29ac3be41d183a2123c47f463d91ce17dc31e47058e0a1c2413c48ad8e12)))) (q (q (ReplayFast.packedGroup 6 0x14e02988ea815323b447d88ff049a02a416d468f8ca6184a32bc5c10b7e099436e82b08b4b16942cf86988c5717e41ed8663041a07ec3e3461391e21ea42ddc49f117e24d22c9c8f319ca33ac354457d8cc607ea29ec8f507a20f84352453587a20f5447f43f187be228c198405386b20d3c029878f07e214f429a88f08a7b0f7c44983308a6b2784486888c891f26b4247450f93aa25f2272cb2f135a236a1f4c9d313aa0fa21eec9d507b9135e4ea880e89ab2cbc4d68816898f275432b44b993a618aa1cdc9ad165e0e6a258c9d30dd510c64e984e4883726b420d442b935a2cbc3094425935a2cbc29a4411935a274c5978424871f26b4263434d935a2cbc2be434b935a2cbc42942dd935a2cbc26b4289935a10c207cc9ad01f10a1e4ea89d308210a16597853c84672cbc4d6850e841f2cbc367400b965e002c59d8b52841b275425c41fb93aa13520edc9d318ad07665978b3883772cbc59b415793a63162029c0530706239203fc8ed0b76093202ac67d03f5014e1ad834f06b223d402a829b11e201fc47486f50d1e239c2f7848b0df21bcc1ae835f127a23b42db80530bde12fc30285e680a7238429082f105ca0b740ab80bd098621344d7824301a2014c1ef87ff11e6194c0bb405391ce17bc1ac834f06be24f42c5813f037614a40dc852501960cd402988e482af16dc47688e7018e17042df89990cd613840ab89c10562092432386df03b20f7c451871b0672199c40c88f283b31b7c00289c105ba0b842c585b9027e15743f68233019617cc19a807b00620a14143834d069505de29f853b0d3101fe1ad835911ea015414d840907be239c24585ef0b1604fc1a780c711e2164c1e883d509b21bcc4cc86f90dea0d741af893d11da16dc0ed852105e20b742dc87ed066a01fc05e84c3109a26bc0dd82c90372149412180d111f6014c0ec804511e60e3c3f1865308020e640d38347041e09b410685ea80ff23b409f88e709621384002821b1382157412485f300fe05da0edc5ef11c212fc2ee41d98a4a04fc215897680a7162c09f819911e605ec329840100a6206426f898313a2056e0ad86c480ff00c403f828503b2076c144473d8f521144361459386b60d641a7835d065a2392215c07f02ed031e077895e80ab015406388e911e223d41ac834f06ba24f447685b711ce17bc245868f11e622fc39e895f0b8216fc21588f30ca622fc41483f50b26179c29d884c885707ec21588e10f2a239447085ef06ba0d7c4ab8471059221342ee479591e6194c1ae835b127a148417082f10d2e1b341218795073d1e5e16484708f2b02f42ee469782b611b4158821b0d2d1cf647388a31136175a347c359069e0d741ad832d11c9175e47988bf0f72141e329869a881323d41e6894507890e5e4608934857f238417e82ce818f031c4788397057e194c47942bf91ea23b41ae834f06be24f420481a508e201141228249057e1fe412e87a911c20304472440991ea23b4204835d06b20d3c1af893d0a0e23842eb88e48c8707ac23745d7852e273423880bf00ba1fe2283c8ed0f521b0c4728065139a11c402287f9057e0912204c35d06b20d3c1ad8408874f0f7c2c5439791ce17bc47880c711e6194c473848b03f60d6c47a84d906ba16dc1ac834f127a0e9c476826b04b60e5c16c85bb04910e9e1d38945079a0f7c0f5850711c21484178821d13ce11ba1d3c8e709160f141ef81eb0b16163c478850d1182122c32988ed102602f421588e112620e9a290c2d112620b62283c7a90a0e148436645bb85e226f2215c8f10f521e542834409865a23921d3c2d905e208742584397817a12fc2628797073d031e47888e500aa23b447385ef06ba23d41af8387018e177425f884d11c20b244f141c9835e02540ef8331066a0e9c0e185af0b0610ac10a40c791ce122c2f788ed11e6194c41488f506b20d3c1ad893d09b21a3c063895f03be1cf405e884d0b760bc447d800703921f8c4a283cd117a0f7c2c98929081206dc3aa8643072e175a3f1c8f50a1a0f141eb83df139d1cf647385ef0bb91a3e473848b0bde23cc32988a30b1614a43f187ed109a159434d868f0e7a11da3bdc5bf0ef5233e1d783308a0f122c2f788ed097e141c235866b13821a7e178824480ab19ec00080db11ca23cc3e5864f0d3e18b4467834f06b2239c24585ef06ba16dc1af835b11e60e2449e88f103f627ac47888e70bde16dc47688f500aa06940d3826d008a091406082f111c212fc3d484130cd613c4251495f8b1e0f2c1ef895e93d723a445f869913d20f7c39383310a8204fc2cf86a093d3163c32c859f0a821c844f3c15b0d9227960a7898280ab23c447388f51396273402a83df0e4e11941e283e508e21ea44f2405591e2239c24585ef11e60e2447a81cb00aa02fc4f1881293cb011406088e093c711c44abc0450181204e478850d05a20e7c46082f10486255c0ad86cc80ab23c447087a90946113c02a846d09f212aa0e5c8f303be16240f681cb08011d9609f858a83f71e04262881280ab238425f87a90eca01520efc1df03f608523c8c3350f22032e19880cb066916de47682e70b6d031e47a83d1079a031c19c440d965e274c4d6840d0c56275c212480d93aa0f6c40649e18f9223ca4efc61708392776471804d11c604e41be817693b7029c03e827a93b3) (q (ReplayFast.packedGroup 6 0x12d41ea83d1012a04ea02ec05d01661c5a189c19d04f21144189443d8ca61cf41d8853e87b7010423843af91e6194c1eb847511250d7e29185370a3d0c260d289cc82e70c24224414591e614e440d869c82772194279413791d60d7400288df0b6e238c1a780d1087a23b417380a906b20d6c47384cd026e04ec09b88eb06ba001446f85b711c6239c2f6834f015223cc1ad868f11d21ca40d283da8277238405a852107b60ebc251413791e623ac47888e706ba001446f85b711c60d3c2f688e50712194c47682e708a60d6c49e845f11d60d7400288df0b6e238c47385ed11e623944788653015213641ae85b711c60d3c068843d11da0b9c229838906b20d7c1ad893d03c202d41ed82d3028a1ce409d8243026e159c0b988230d9a097427484bc89b32384475835d000a237c2db88e3069e034421e88e70bda23cc472838911e2194c22988ed01520d641af835b127a0ec426c85ed0e5113661ed82c90e7204ec2b281370ace05cc34c84bd1042136222fc8e90616184c45f88e1016a0b4c121845f12da159436686e912b61dec29583ca89d315cc3fd44d983e2074c20044a380d20cc2021c8971015003e021800e893733d41a48cf6892317b447344659142227448043db91da03440218472878b09e41d8c49b0da50e9e3e488b311050a7e31484b884cf1e9413341498ace05242c542678712099c22784910dd2114a133c2b10c92114c12ac6df0d3108461c488f3127a23c43548653117e1e7429c84a30d9a05543b341cb81fe23c4236849509d1040e12a869a81a323b41738244819b18ec3f740a991ea23cc3e4803d11cd014e08188e0807b23d444b8504800f159439e400586b6214c00388f511d623c426084c311ce122c02988e309d60d64479800505361bd423088010a4a23a41e2858a800b0d3c1ac885300a6238c27588e70916031c47584c1098623cc29f88f1127a001418588bf1002170c2de86510b4a150433987510f4e15943c58836800b014c471885306b6001c27588e70916034466a834f06b2031c47584c1098623cc29f8ce515e2217405b86cb03b22cfc5a686d1097e2a0407c87f103762d2431886d7098a23c431c8c73192e34c449e88e916ae2e045c689890866072c611865303be0e9c62f8b070876001407f857912d60a1437289690c1e10c45c486ed083a1c8c133400591d2214c47584bf11c223940f0835b000e014c47180bd06be23d427588e70916033406883a7127a0d3c1ac80c70982130c479853f06ba23c40d281cb0ca6077c3b2829f07be22741f88585081201e423888ed007a017406080a90e8a10f40b98823042200144788789076222e43c543b185e21f8c2ba824305be2482002c51b0d2e0ac43c1800504860ec21e2c3df08110ec601c827a874f23d414684d8853f239c245858b08de04fc46787fe83970e2447240d191ce228c30f40cd86b6214c00388f511d623c426188e70916014c47184eb06b2033414d8461078a14941d340cd91e60d6c1ae8853017a23ac26288f111ca0e2432984c1098614fc473848b00a6238c2758359069e24f406880cd061622fc40086a912be1d942b285cb10fa167c47685410ce61c9c121829f13d103361ac800710a623ac262835b00a6238c05e88f509d60d7425f88e111e223941c480d11396317c66a88f30ca6308c54080f915e22c1c21d84c1098614fc672885d016e1b2c0ec8b3f169a1b443f881bb169218c436b863918e6325c473848b1a620d3c49e88e916ae07840e5895f019a03fc2bc896b050a25a43078b8f131210cc37284310dda1c8c5c08b89083a099a14fc2e705a5099e2ff8c2f188a055c6358c7d191e242c44f8ced0e62303c6728c17185631040ed8c6718f2322c17a8cd90b2633ac3f9843f07b618bc10684b90f8e18a40fd86230cc6186c2fc8b6b19f2160c4a041c996d6160c5b640d191ce122c451852f0b15033647988f10ca6239c245876512be11b4066846508ea172c3da8540819b23c423688e70916257c474858b08de04fc3ff87e30392090c34a40cb91e6192c2c440ab84860f92054c8e30ace239421e80c0800f214c05e805311c60d641a7835d06b624f4473892f091617dc44b88eb1096131426184bf0c42130438088e1076219b44af87650a42220c3ff82cf01960cc405580cd053e099c068868d11e215940548751116220dc003878a8c57239c2fb876d036e0ac21d8c8e7112e17dc282866d07620cc22c9cce519b6164c675862a9127079434d464591e622d40bb462d8c8a18b2315ccff0c551d9619c833507be1d922c4c8190d39086e10d85b8839723cc473848b00a6238c1ac834f06b624f429581cb07be119419c8475103625bc34d81d3104215b20e5c8e711c614ac0e5858910422472429c99b11cd20764788757103920a64548900902f1ee43a348138dda1c8a38dc9870e35203e24580ed914603b2354c6a911e51ffe178878105a11fb63c084e088ef127423b42bf897e131415f47e385e21e04169464d8c6a19323d6c5f910191e562c1827a8f1f1bdc4b140098f5a002202ac6f300a91c6e094812d0d9d086610c86988dd71e843bb442d889a10b413c46cf91e61d3434d85110c9214e415846a9917e0fd234fc2df056111e634f84788d4b054426f417791e605dc13c46998d9225c4366468f8d1e23c216dc6df0561) (ReplayFast.packedGroup 6 0xd540dd8b4f14d2108c28d8b4b0c6224f447888eb11c623940cf8b0708be237c36586d10dae1b6459f85fd031a23a45ab8969171e26242fd860f11e6239c1d38d31091612fc4708055192e25fc26080bd0ca623b467286391a0a08b42b288db05920d7c23885d306fa011447081e1045a237c476891f04d61aec4a3810105d204144e0809509be246434a4045984630bc36d80ed19aa07444bd8045073e317c639824308621bb42c18757036e0f940558691034e23dc30441fb84b6076e11588da83a330bc47088e916ae2a0464b8a6911c6067c6078af3019e0fcc5c08b89132610740ab8c17096230ac27281db18da1bbc3918c73192e303c4768d0518fa323c485889f19da135c3988cd90d620bd41068c8b096e31e40fd8c6718d2198c62f844312661fc467e82f9067e13ac0e88117082103b607688e6831b23cc47383a71a62122c59f84bf1502015464b897f098613043298c0f0c722bcc68288bf0d52233c29c89050c7e05dc2b28b7511ae18b44188b8f19aa18641bf8263131210945c085fb0c2e186c20e8623182e1a9c0c68c3103b6055c36d8c6d09621bbc391891d0b46163c1e588a1027e101c42a84a710ad247664b8b55081a31a463f8c8f1216227c26b8cd905ea322c6398c7892331454236490591e614ec354445f920a24f422f882a922706940d38826921b090c3c1445f91c623b4026837d0b110d3664b863f1846303c4798b550c1e185c20e8c17031a055c258825511c22a040b7834d18e6207431186ed05b61a9c31487230972076c22f42558d32181412a86e90f29241647388eb11be17bc2ee48a991e622fc45444419a6211021a5c15f02ba09b20e3c34b0c45070e0e181c7028e0f5a47dc22105ce27244ae89b691b7057c4ab48cf91e622fc200869b0a76194442648b186860d0413d44eb89d633d2454c47702ed1f8e33e882a896f356c20b425b8532096a174c2e9096e1f8a12dc47111ee0c2203fc8df04b601fc4a3489d96ea277a3f8c28d0f8d143e3f88968808b23b41748245008a11c43ff40ab873e02ac286444198fe323c48584410a1e0bd4645863b98e631e2263c46d0e9a18ec15843af8e56311426381571259040e1d7810287df0a341f7458399ca0b6c622815718d631f4647890b0882143c17a8c8b18f2319c0ed8c411856305c20e861716d62db42c189410e56131c67e8ced113e335445187e90b150e6e1cd841c87170e2c46f489b87b20a4c20448938e9a1a6a3d7c79d0f05001e329800689cb29a446f88ed09ca26e43d7487391da24f4415837d045a091222fcc6d18d2117a429c8bf0ef611b443941f183e21a72133c72b04cd213e14285fc88bf31f40e5cc79191e117a095c12b0395211659f834a9043090c1cf4667851a213a31dc64b0c76199a0bec17d122605ea40bc3550375202e2ef89810bb9202662181da900312fc30285e08f67079c2ef47af98821ecc41a86230f5e186a3f8c61516e9093e173824e8f8f0b8416b47b5815a19d22a9ca97023a2a521eac33912720cca1bdc3df07b2154a175c37b07aa0bac0ea83048d2f0444089869708cd04862f7884d0bb9047e54a811f02411e962f784128f2b02ec09382b088af24dc47341e983d2115a30ac63f16ad142e67a8cf70a160d241a386148f230784472421991e6192410c869a84ab192412a478996d62db43c3c1cd0f291db647988090c921a6a184c15d061104b60f08100825304bc094812d1089153e6118c2a839f2dac5b685d1039e073431b432399da135c3988cd919aa153c19147479216227c26b4573906615cc2d247458cfa169239ec43719d9100e03284028e7330dc3718c388e2f23dc4e5404791da01341be804705de0e344df89d90a1204f4052827a8e030cd44b0832e8da723dc2f544e595e6238c35386d30c4604ac096861b0c32139430746d391da2bcc47186a71882188c61b8c390c361c4c307811709c90b6e61b8c3912d60b6a353cc0f124e23b234bc13d0f21146e57988e311ca2c1c0cf851a8d07076c35386828d1b30ac2c2466d8cda02d4469466d817a0c1a10cc2530431187e5c689888bc317bc2f0461391da013406845f78afe20ca2e5c031115d170e59181ba8b4b20bc4d0882a899712042654589845a03422c2cc4103b515ce116837f01a1148e12d826108a5146e21d828489d7077c67b445f9216322c22f44e9850a2d2a26cc19b0325128e3ec882e88eb1f9c3f2855288bf0bd42874449850a183a21ec07303810f464e284b8870f31e41c1cc4103b6319a1a7cb89083909261428b4b16bd012e476804b04ea0922191ccfd08862032090c12111fd092e476824d1232092a15cc34d0c45099e3c384c684230c5c47b882712ad077e1a3834904f504ee3e08746826f14ec48240a9815223a400288df069e0d7422988ed11ca0e2409b867d11d623cc49e88f10d1e1e743298783117e2384361896d0dd220744ad8713042214e408688210a7e1a74173813103da239c2db80b50ad6159a054c00511be0d3c1ae845311da23941c4813711e21e74479867d0f0609f449e865304ba0e1c1c180a906b216dc4718817027623ac47385ed11e623941c488f10ca604dc33e800511be0d3c1ae893d087a099c0ef852b0795099e0e582668277238405a81e1027604ac176871308ce0ae209dc8e10dd223c425e846d0646))) (q (ReplayFast.packedGroup 6 0x1a0425c403b808a02ac46f803b049e24f447588f10df212c42b285a4819723cc3dc8128808b23a449e803b008a1a0425c88f0808b23b401d88eb0b7e02ac06588e711c6237c24585ef0536088414380448197239c055893d11d623a447685f30b7e00ec47886f90dea266446f829b11e612e445f865301b20c4c20580cb0eba0c5c18a83f50d3602fc29c839f04861e0c34982530f45032e47988bf091617bc3b285a30ef6032c2cb859f0d66183230ac0bf0b4e183641089348c13243447845f380761bcc47845e1897e09822e7c6f90dea1184189c8e10c0a0c4a055c5bf00760a6c47188ed0b9e02ac37988f08b9f238c476804d0b12173c49e88e90b7e239c01d829b11e623c434786f3117e194c30980b505ce0e7c33a824304ba1e0c23d893502aa1b7c04a84970e260ac408688cb024d137626e88e88b9f23a4470868f11e5093e471824e8b47168c47345bf91d2239c3fe88f08b6f237c53589b28b6302cc1bc85a4897323cc37a86f9117e194c0bb43058a6a0c12251cc4502ad02a64e1863f11cd00ee054803a82ff05fc2f9895288bf128c415406980d21f62127c0050972237a055c221009a02ac127441785ce1482145c28b08bd08361068416866b119c277417b91c604f419a807b02f50a1641a828483ab075447345a3891617bc063458387be225c204457f80ba11ca08fc11f152d15ce1b985728737277c30a839a8ae70134127430399160c0a2b5c0b511b9148e646830287d32d241f441eb834e02020eac48b0bde07aa074c1d501d1141e3bd83ca89db1e4c3ac81d7011213b2272c4d309a20a943a984cb8c6a21f225cc8ed045216da21cc8f31166141a1a6c34d087104a6479871b02510a1614284b8888b23ac2f784448973183c1e8441f8efa0d3a189c8e1093e1ea420f8312896f088446e44b191ce17bc40744a78e8611ca12bc7c304ad045608a856a86ef23b41bb87b4891f03e421d4481988a0cf223ecc730c5d11de146845f85c214821edc0b507b60b42219c585101225ac31485d1138510b61ad803a885323cc45f865312cd108663f8c8e883b16942b986810afd03b607681208827130423b441188e20e7a205c4c301a610b2174c78105d1016e46f805b11dd0d7e3e6835e880f1b5c2194401930a10ca1eac6d70db10d564c286d8841b0834214434d841a10820abc15709610d060ab8c6c867b055c63541d98816076205bc0b703b10c265c7898883772c940dd42fb843a18aa175c71711e90afe44d88f4850f02f415f426b8bc223aa130c7a511d5095e37a864c84ab131419e4251915623b2105c0fb120507ce40088ea83a31bfc26541b7862e0c2209bc3f305d502ce3df8136801f02cc007418d880223ca033c06713b5061e0ef8700830b2114311418386820d0c2334175851a263a089c1110226219434b853506820f5202cc8e1021e0162073c3930b9e205417d407f8a7601fa055c25104ae1832052c28d05c61dca041c0b511a6104a03fc8e9093e16c2023c629097231a201ec20b03e500ee47588f311e2238c49e88ed11ca00f43e687cb06fa194c03f804d0a46162401d80bd109a067402388ed11c623840ed837d009a034417387c911ea1d74184891304b6078441382c10102024c29f8107029602ac36180c504862102023cc0f15e6217405b86cb03b2238c01e88ed11e61f2447a8b3f169a1b443e588eb0f9a00ec426848f125606ec472819f00fe29ac0ce89b3050a2d2c31886d70db21ee402688c705ce27644708c97017a0df42918c230b12239c698875d19ca23c431c893d1a0a23a45aa877d0c7e2e3c4c485fb185e1b6c041848f125606ec5a585fd11da0b9c05e88e3009a2bcc42e80b703b22d3466a8c0f0d96075c2848047006e02ac5c08c5f09d630e41434083810614fc0a586c70dd21b7c3bd80c701121224073810d0e25020e47388e911e622fc47688e3009a0b9c4ec819f15e626cc142837d01a2238405e85230ca62cfc66a8639058212040ca88270eca030c0ae8139014a2c1c0bd834d032e060c0c282c308ce0faa01dc8f111d6239401e807f007623b447188f30f720df402680d1044e08ac17389d90b12148c32987c911ea2cfc4738d310f9a1d7449e81750612244c12d882701720b0429f8007105e23840f080810126020c0c388f3117e177418385e90be2181c2d685ab0a821a741318392830f041c2d0813d095e01f419a4175981e2bcc42e80b70d9607645a6848f125606ec5a48a6b11da238c02682e713b2308c1be858911e6194c66a819f19ca18e468288e916aa22fc31f8b5f04aa23844d9866d050a03842848047006e02ac62f84eb18721e0c3ce8c9717020a1a083c6c70f060194121810081c3075c2ee40ab91c62764476827d06fa1424070819b027a05d201dc8ed11c623cc3dc837d009a0344113822b05ce27642c485230ca61f2447a87cb0f9a1d7449e80ab11d20c24489825b104e02e4160853f000e23840f080810126032401d84f304860972055c8e7091621342f788f30ca622fc23e88a9018e1d9421685bf0ef6032c2cf88528077238c476837d020e040401d8065030a061c36386d502f6276409e85a080ff23ac01e88f30f9a1f2c46f884d11ce17bc2ee404584c201fa01ec045007a239a022c8e3008a23b402682e710e5011649e882b181e2bcc42e80b703b2) (q (ReplayFast.packedGroup 6 0x4060f3810080c308dc0304113822623aa187c6f908250ade37c83b0806300c464242b591da0b8439d42a787fa08a423b429d81b603f447a88b30a8508e600e80190341084e011801f0341080647585ef022507de026817b8e6e238a0bcc36f005503ce07988ee824712e447540f7897223aa07ac2ed0ce103c60fb80b881d7118c34840e5897223aa06ac6b50a01029e11a87a281370c342494027804e23b203cc2430f52155c4aa4031990e048c15a402d8c8e1b1436f824c804f1bdc3878707133a009c470802d0062237c47586c70225016e0b088e280631f04473889511d6341403c83fd0bc900b647586f711de080c682836f004e2384383822905c21c344ce870f005a009c47088e70bde044a016c8df11ce00b403c83690626044c47181d7009a15cc4ee805b042605ec2e580310f2609ec0788949013608e203cc8ef04060b84473836f0452115405e87290626075c47288e300be1d04026857302f227844a48792805b34141b18311061e16ea013c7071a0a08a437b88ef05c22674387870b0a420ff41b1835306b60da4475802d11be239c2f788bd0bba079c425884d0bca0f7c20c840f027e01e4101851f055600fc0a380a7004e09ea01bc8950bc900b63838d0504521c3c37b899d016a230c682822911de0b8429083fd005a341411488ef05c21aec47780d504060a8c1ef874911e500b668280b5045223bc170852111d60da41ad835307fa00dc01688eb0bde239a016c5dd109603dc2f2802d110e039406b820081cb03ac12240379a0a23bc11480b505c214841b4835b06a60d8c1fe803701ca239405a8d05045223bc170852111d60da41a980f481cb2394477850f01ee00b407286ab0c4209ec473806f00f60cea100c86b11cd03ae14e80ea81ef0284443874911e503d628785ed11cd03ce0fb82a281e323bc1538085010e09b413d82b704020eb44a4403991c20bf40318038805b043407980f701ea03c401645e191de0b8c04282a2800f218400344a18bc223aa1e7c8eb0bde044a0c8c7c90941009e0c88027079d1ed643088c70fc51c5e38b882e831716fc49f818a8f6723c445f849712691e9605e84c505ad1e8e17189b48f2700fc2e582aa8c1b23d4383860d13462092330c8950cc107ae04281ea8c430224310478590c212a22f5c8ed06de26ea11cc75d0bd5085e10b82390d891e0663f87110e461cac358820d0afa110c67e8ced113e242c3bec63b19211286430867d105501c61ef8895081100b603884a1005a09ea3b9c89909dd1b0604486c10b151d7e44488de8b370194361422589a613442418279044a166a3acc0870e051d4e1b885768aeb00fc2ba471b912a1c1c4384717934a20b21ccc62711ca2c1c58783988e132d244248b650f6d1bfe3ce867d0ca61b0a167c0bd059d1bae12187a105a90ab610182ac8a1f238c46f88ed009a14243af42338846189c58785c3169608cc28788e68db333f436bc44310191b56171856a8d970b24426439b884a0e6a0e3cb57038d04b64708093025905f60be88e289f70c0417c8198818309b435a80c083472384540816f071d068658c8b1b11ca068c0d04101812a13ec080418f80fa01cc0df406f80de01d40c746c78bde239a35dc8ed05c2219a359c8f50e0e161a353c8f5116625d21cbc8f10ca60e5a34bc6530f521b0a298c28d1299144643c887b0a21095611a8254849f08d429888f511ce23cc127811e8cdb15e4285462385e214822cbc6f30dd514c62cb853111be17d426285dc866325641984531861a0e241fe866d0a6223841fe862311d919b61b6836f11d914c62cb84cf061a0e241fe88e700be14c22cbc30d07120ff42cb836d06de23b2331c8e100c61ecc1f5459787fa165c2f688e68b2f165c08988e08c9b13143a545bf83ce16fa2cbc99f0c9a165c46f464d933e0a1c3a5453186da14c231ac6050bcd18c621886ec8c570b9c238856a8c470b9c4cf856a8c3722e400445bb81720b42265c7bd099515b62dd88f083df239c295856d03de0f2a283c52b0a0d047e47a8897023d185e2fa85f28c1b245447a45f3909a17720d0c1a104f511a60f084688bb7245c47a438785ea0e1c64545cf907a20da1e2c4d1115905a623083c482cf05a40b3407b80e601ec0c745bf828e0f3a2d1c5ed0bbd0e661cc859f9022170a2cbc2350f0914ee1bc87768a7319f446a44b98bda1772216cb49073b1c241a7432d86e60cb21ccc5d9073a06ea193c605064d0dde470810d11b1059e0b3826c862717b4089424f8dee23c208fc5db134e141208ec8e1021a246a089c5dd1302177a067c5ef098a177204fcb750611011629d89510fba200a01dc8e9127a093c01d804511e100ee01d88e6812f2a5c54a811d023d00ee49e88eb11ca00ec1c488f3118a093c47188ed04420df430988df11e21bd4090403b807624f41ad85a5127a23ac12788e9012e237c47886f511ce048406c84b8812f238c476837d11d60c4c127803b06b6239402688e70c260b9c1618377127a20ac3ae88e911e219b41f986f5019e23cc1c888c50d1e0e6409085cf013e044c0848703006a00cc04b440b8eba20aa0f9c0f908462a040f98a6a823f045c458811e842b1a6c4c382148627093c47a86f711e1093e216803b8076093a03fc8e9117e01fa127c8e306fa23b20b9c173080502ae0598278808b) (ReplayFast.packedGroup 6 0x79c022848311e21bdc44188e6808b23bc17083df0f26011447188e511d2076c4b38147037206f4049826d01e6022449d413b83be150a06ec8e503ce051c0c540d5836e08c2020c2210fe10006430828f00020dbc476400191da0004478828f061a10f4173822905260f7c19d88e680030a3c1fe875902760002006c2e704520b4a000c0d5051e23c4006828f11c60ff447880dd0002090c3d488e102ea23bc19d88e6801b1c1c38586f7033a23bc47082a711d9000606a88f10ca610f433981950aca23c4329843d0ce60a3c18688e310c203541fe800d09ee0a4c4728001046a124a000c19509ea1b0c470814b008209e4000820b0ea609b206ec28f01aa0c34478800d087a133c26884d3054a089447084830002081c0e3886f0fd61d4c472804104d903563e982c9051e0034478843d017a037406a88ef0dee220c47340dd91ca0b24147800d01ba0364478865307fa10f426787070f3a1dd4470886f0a2211e443081b1897606c223cc6b5061a2004249847911dd144629b87d30a3e07b428844f791da1dcc27b88ee8ee70a3c1fe88f1087a02f4473871b124a1b823acc8f1017a25ec3c788ee89ef23c419d88e6851f218447887c9087a02f427b8191082a20ac419822d0aaa0dfc149828f07be0cec47344f790c21f24478882b11c608b41ff88ef0676239a1efc8ed11de080c146857487830fac121877285271f240e3c3df12921f0447740a98152071a128c8ed04060942147c3bb07820b42006c00d11de23c419d88e680272384031812c801b003400984f7017a1d64276829311c2133c14788ec852707ac0068013010a0a4c473880511d21f24478870711020b8c43588ec900b1d64276800d002613dc05e828f11d91d663e48085001a004c14984f711e210f405e822d05521c1c47682ef111a21ac473465f907a197a27bc8f111ce0cec1d583bd11de178410188ec89eb13dc27a86c28c6f045c2a986370c311a2e09c817c8d0719e4491455b80ae13ca21ec8b311e1019e00d813d0e02019c21e45098a1204f40bd41f783ae04fc2ad81f68a6723c437a853288fb318433c847c88531a2c0a3842889771d643614105891217043ab84ba817723a430280ba805f1a0c2c24029805200bc08246298b0a20244eb86288ad70b9c2b545c78f72171a17bc80505ed198645986608923238c09f84910add0ace2a488f0855f0acc157819886db08a41fe836c83ef07dc471429580f622cc14a4513952e2a5408b851313191dc6116877105ad176e47a86f70bb50e8647188430741186e0ff827a8c1721a4305861a8d77227c35d481585ce08844db47bf91da01341b982e704520272195c8df098a1efa194c329065603423d1c7a311e512d604a84b480a723843ee859b00a506be0d78404901f19444d840f581ea00c2401c8f10ca6223a370c7bb10ed1b6e36d86e113ae30ba400c23108c51fe659f87088877108c21d47ed87e60fe447f441183b610423eec06305fa014a135c4c504d510b65ab8b3f170210b233fcb0f0b85099630382648a1319fc04e85088fb3096412347c191661bdc44647bf8fda237a264c8ed05ce13220bcc17911d91ef61ec88f50f921b623dbcb6316f10bce18c82f28c8f15e432341418282064a3d1c74d04290de60e880b306f11e4e4218832808b22d4022476d827e05ea272c4e511e91d660aa86cc8e9f12543a645718a5e15c21adcb3f06b5002645c860b10be0022209c41311e91d0663384310f011cee2b285028e6f21843f14715827a0cba2e8c9b90c6e174236cc3df07b208da1ffc8ed05de013439a438986de0e241b6423387fe08ca0fac36f000a0db201ec1f500791b5648888e68d8f194c45c88690d35193632688ea8a97152c47546a78d4e23ca28dcc2b086716142198c3883e72cfc4738b5f0bfa2d5c0f9851a8007072400146bb99da1cb436c46ab91c21ea4193422f91d617bc2ee416582ca08bc3fc46a380f622cc286469f839a0f2a001c63f0ba223a400189b904f51a7624b87570e9d199647988bf0ca61a72323c7d10d3e0682315c30110c915b616982430ad9085610a88f28c4321842b288308a13142433286fc8307060c43244138f82104a30bc8f310c21db22f9c671000600c22f2c5f311d5104e44a8236847b0b8c2094041847a01022e5c31b08e106060cb813d030116ee4768373009a02722b9c3df07561792038c28d07fa01c22abc37f06de1c5a2a1c8f310c210e2287c24f05e6238a282c2131069140e3e4886110551406110847a89db1f24430882a89cb22cc2f144338b0a10cc36f8c3689c70bd423ec47d191912e60f3830684af19ec12b4479849e238a231c28d0da9104e46f84670eb209ea207c8ed045224ca1ffc46b07f7270447643b191da08bc39d43a791c604f40cb817c80f723cc46088f080df01ec037832e83b3076458c80b710ba2bcc578894316350e6e47a88ef051a1c521c8c8ed13820fea028c8df00a20ffa022c7bf00890da6302830686b70e6c4734353844218aa196c50309d90b7637984e4846711e446f416785ba08ca060c167018107be0f788e281a7185c4754083817a020a03cc79d00f1001e069800686270c4c4754327864e2382067c0cf11d50bce111832c81d30bcc074433b8dee0e9a188c93d07210a5647a84e30d4508de47a85e5133a14120f5c29503d5))))) (q (q (q (ReplayFast.packedGroup 6 0x30aa02cc8e105fa01620e2c8ed04de0eea0e0c5b50b7e16ca0ddc5651055066e1c481bb160e10ea0c3c2430b222574169417f805223ca08acb3f02fe239a082c8e70cb60454082417f93220d3c31f8b570891041e471837d02fd0316157819a815f00a44794081808e31e2039c1d70ed9014e473825704f214a41e5402991d6209c11584710cde08841148913044e0b9c6078029076e238c57880af00a602bc1148221104e0b0406c873b1a622184116802911c6171c66a8af110ba303c1db822b08e219bc48982270172023c6828c2305ce090c16282c3192e14344788c7307c20f8c1cb86530c72001c23d8ce5012a12ec4708a8100ca1a241d9816f05f203e447288e7167e317c29b8709169213cc06480c5021e044453584eb039e0dd426a809f0a8e26a421886ed0e46099c44f890b191e31f424088d1060a2332029c8f10582036439d8d3110c208b42e38cd510ba303c05c84711a0a308c3298639000e01cc4708a8103d605bc040809301f2317c4738b3f011214dc38485ed0d8e325c16a84a904be2e04423861f0a8e10c402987a70f36239408480c914d6041c265860108ad041e07c8b4909aa217429b87090c3e26a45ab84f719ca0d3c60b8c2b08660cf463386ef18fe1c8c6398c8f18f2242c0834053800e194c430822d00a62392083cc8b0c4d02be114882710c20b04116853f105500a601488f080e71a643648065025a2392014c37d009a0b9c10786750d4a04dc413822b08e219bc11088611226089c05c808f058208b4329807306fa0134173820f0cea04dc110822910c2209c1608227017208ac2388913045a0364003873b11c2024c014800711c2194c430822d04860b0c366825d0a1a0a041f0832111c900a6014827d0f22041a014c2290442001c1be804d05ce083c33a86a5026e209c11584710cde218448982270172023c116802904f60bb409e8701015e0d0c41588270442001c47080930ca6218411380b9045611c4116875d030e23841fc8865021223920c3c3c3073e26ac11f40738a7e01cc329837d0d321684141827f0502239409e81430e02077c03e834303de08540ee81c480e701cc12182c311ce1b3419d85a10506143409e818703dd01ce329837d10c22384014809307d2168409e870103be01f403981ef042a07021f4c8e110c2041c0f088e4864318ac279423f8f3a06c2107c6a519aa303c413822b08e219bc11082291226089c05c808f0582341417381ff040608fc0d08c5f186e1ad43e4853f041e0b0c1668b81192e23c462f8c23076e1b94218808f0c72001c470808101262cfc540843d016e239c4708d31034223945838109161e032408785c314d61e243848b490346187c42789a91322120460b86ef18561c8c2c28c6718fe323c485889f09ae336417a8c8b18e631e2107c7c91a620b0429f886108e208b448488f118e60c8467288e7167e194c31c800719ea2384049820f058a1b1a107c007150210f405b88e1041e194c4308c23045a325c16a824308f612ec03288e5160e13cc5878b81021e170c0e783e88d6b08b435a46c78f3a014c47246b590c220aa352c22910c208b43dc882a8cdf23bc10183d90bc107be03d869a836707bc0d980cd85621d34066404980921bf2313c2f5064517ce63e87110e461df463c8781121633d467b832310360bd42f98c8a886f170c40880f8864710dc19144b3896613922fac449102213da0c4c84d0bea0622307c53710910cde47887a912690cce19b894b066517fe4df833110c517f6275872d0d6208342be844319fa339467645fb96be027a2ecc22d0aaa19f4290439d981e23b4240833d106a30ac10989b9182e13a41ce40f981f206ec583848e8ba300341538243126a23ba20dc5110a6e1b44424841a867b311c19e4341988e0d020abcc4702ad168e62283408aff17fc36d456b8bfe30c22a3c5fb0db50c265bb8308869f2ddc1a741d983b22d322a1c1d9169d002e0ec800a816f02dc5a64537816e2d3a288c0b70015135626a85fc89ef1354307442389aa2d2a1c4c4230bb10d6e211862681f303e42ec416782ce0d6a111c2230711132e2d188ea8927124c475418b8f96062a248c13d09211326110856a847708ec26444a18fba2382135c26b11d500de01b88f4835306a44754105892e0412200c6c711e5001e06c800687571bd42654399894229ac2118399094229ac2118627016e2d3c5c083ab0802187c59f870889a3081c0fa44a1894212fc54080f90c4e02dc5c0839907562d3c268840089eb08a41fe857e89a31fe430f44a18bde19ba249c4c3110911e60cd85468837187c20043b788360eda21ec0f90c4d0ede5c083b706a9106e58381d8877f23a45aa863f0f6d0ef60e482390af217421ddc1ff08a50ede00586d1167e2d321d5c00b169e1b42149c8e1150205bc20d428f8c0a1282118c8610a7e20aa075c8f10ca603aa02dc24f00b5089637b88f08417075c08941c7816a02f43af40a9884a02a20d4c5ed0bb9014e47081e100a5065611a89b6808b238417e8012800310f400088df0982130c02288ef090623c437b888311cd062e33d887c81e7053c352404590c2000446f84c10986120c05e843d098a12fc4bf804512f620ac14681a911d9011643088f10ca6120c47083fd077e0ef41dd83b70756140c2e9873b045a0dfc16488ed0bbe) (ReplayFast.packedGroup 6 0xa1c1b6852085a323844c085dc8393317c6728cd518e623c44d4848118fa323c0e5890b0b0a227c6158267182e13ac0e4889c8423017c47988f1067623a400288ed0bde0154108875d08ce06b408988e0842323c402a800511da17bc1c5811311c106b618a875d11d206dc0f3806509fe076c10880bf04b61cfc096809305a214340e182e507c206b427d81928717122c2f781db04b6160c2c586d50ac2157438b822d0bb2159429082f10a99017e00288e300be1d74479838b11e20c2c18781bb90c206ea206c2d10ffe0b9c273438b8bde0e2c471805f0eba001447988ed11e20154233886110561af46118b0700161a2421e8b0f086e150c3688c0f0c1e0f543578c390dca325c19d8af1091e18e466a8d0518e611dc62f84310dda1c8c5ab88e91a622e0430f83668717044c470405f87160a6c471805f0c02181c302800500ca23cc0e3c8f111c20c3c4308653061622fc2b2842b0e2e20ac42387cb072621340e3851d0a82090c29443bb986e30e439c896b0dbe1b9c20686588717238c02f800506d717bc476860511c223c402a836b061e181c300848b11e6194c185856508561c5c42381c7073e18f422b82430f6617243c1436b84420bf4281436798be303c63988f1167e2d245af85cd182e193c63e81cb046308c428d87d1089108c660788ed1856146c2c285050891017e47488f100be0a341ec8409067623ca02fc8e300be152a10ac45102d10596057847280bf317c47180cf181e23c40028d0511da17bc03280bd097e130c2608165192e31cc4788639160e1a245c084bf11c2130405e88e3091617bc0a8815502a6053c4b585790ade14942b2805f042a088440a82e909bd085666a8af1091e2d5c21e8b0f086e13a45af81150c1e187c60b864f18fa323c485889f0016150c36883d50a8e10c43768723184630ac2c28c6718f2322c17a8cd907ba12dc47941658806117430881650536085411686b70d721594164852508e219dc4e085670ade207c10284ad07da074c35a42158982130c11888f282cb130447488e3091617bc2c181650daa15920b2c4c1098608c4479405f84860bf43c188f2800b0ff4476800502c20dac1b3864d042a017c471849311c202f44cf82a70a420e7c178824311e223bc14384c111c6059447988610ca60c2c47c88bf0f6611842b283bb03161a443b3872703a90596477848b098217bc474858311e6218436a884d08c215941dd8642800b23b42f7800511de033c15388e113021772002c00511e2095c0b285ef0bb90596258884c800b0dec00288e311da0c3447885ef00ca08a40fa88f3040e062c0b286bb0bb9059647888ed000a01940b285ef0bb90dee18688ed06de1a921b6c2f1071505964718055045223cc18681f5040e062c19d81f9091602f425f84c309820b3c426816505a2238429f82c9120a0b94120826d11d2069c2c1853d09f6041a002c8ed061a0dbc47880650d4e08a41b68343000a23cc103818b06f61b1c35d854a8d8f23b4186822304520dbc1b6800511e60dec14c829b11e2081c0c581f9127a152c4788653045217bc05e84bf0986130442688e111f20b241af8525018210d44e08241080615bc2b382d308ba081441182430c220fb413481b08d7702f442681650f2d1ad623682690d210dee47882070316152c103833b091617bc05e84c309821ffc47c88e90812160c35a837a83171bd40c546b58daa1182353c30d11da0dbc02a86a584520d0a062c8ef04060f641c8803f018911a627484688b53169c2d486728d331c64335468d91e61ec4449458d82a21632344ca8109fe29fa341c25702d1000600085dc8cb7308c3464503859e1772112c1610a05010e112804282f704c40bd464f8ad6083a0cbcb3f0ede17320a0c197028118ae5ab8b5f11d2027c18483bd0c4f2cfc22445cd822a0ef44c8443582a610d4471442b90b620f4417427d981e23b454088e115e2238c2c28433186e30e4289842b04fa1b7c32345bf90c2231223ec72b090211f20bdc14f02f516ce18b85768b1b053c235403791ea1eec01b439191de080c1ec82aa82f705cc1c840e181c205ea2adc15113a10a8e477820307b20a8a2a7c6a10b9a0224435452991c2040413044b79a6200046974467845a2184415440d8c0e1804232405991c202d460b856b041e31f4647890b113e0c8c67682f50e62322c36b8c7919fa319c285858500b2153a192c8c70bb903be4708091021a13ba039c8e7114603bc19280730b19007600e801b11c2119c05a855a86a31d741a8837f0ba5062627b89c3181e23b414f85050819036e06c80db031112d614682e1096d0f4600183d0839723bc62f863918ce072a254c891096911f663e88a50dad11a65af811487d331f43778c8f0e46242c35d43df8e460abe66a82af0cf20bd46488cd90e8d0f0e3ae86a68777193c25d41f397022394471819f102e13a40f98114876f11a447443b391c60dc41d3438990c21bfa1bac3d90811088e1868222869f10ec22489c318460a7c289840c868723b447783d905c20f7a190c8f1047e061c0d843059832189211fc23f11e10b56153822903ea23ba157c68308f9037e30280de8507093c03088e2850308a420b427f86e60db2137c99711d9097e476822907fd097625181dd02ad085625f874b11c901261738048841f120419e81dd93ae)) (q (ReplayFast.packedGroup 6 0x135c66c82f5191631e463385851856011c60b40db92ba23b4477834307360b841dc83b5072216bc1598694811720d41e8406d843a319a012c8f300da23bc00280250f72228c24585ef0ba61fa42c5406d91e60014012808b11da17bc3dc806c8193303c60b8c7311e231843278c7d0e22318414688ed05c20f641be808d081209bc18f85850e66319c0188440817f2d5c5af86270611023610183d9007d022e26285ef0bb900962f788ed004a23bc0458005011a130c26088f30a7e01b2046c5ef0bb9022e2f784c50bb901b623384770226238202fc8ef05de0214151405593220ef408a404f847219b2023cb57032e23a2012cc0f160e002c344843d161e10dc2a186d100be013c5c083550bde23c4245802500aa057c0ea83bf0c3e151c476860511c2057423882111a622d540cf863f192e18e466a80051a0a31cc59f83bb1692107c60b856b04ba1bb4391806d18fa323c485889f07ba336417a8c8b18f2011c00285ef004a23cc18580d2808f2bcc0bd848f035a112461189c30a36011a036c4810b46317c2c2847718560884611404f91c6009430286070c020014032804f0536071c479404f91c60094002836a804b23c402f800511d2036c3ae806d062a25844798653004a057c1a58b8104b61cfc351823111d223c4479833b00aa096c39f850d07ae019406e83e3160e002c344843d161e10dc2a186d1181e183c1ea861f0a8e34c45ab8c970c7223b40f384ff017e024c02284ef038618cc02780c9167e2d245af808b08ce11da045cc2311e633546828c7318be022c218808d0dda0e54391831111a20722012c0db00be00142f788e315e200941468b8104ce23c402a8639160e1a2421e8b0f086e23cc19d8d311a0a072a133c11311c1009647188f111e6194c18a88e900aa122c4768025160e1a2447888f3067610f4587843700aa18e45c088ed00da0c5405f839f05fa308c578848f11c634c4479875d0016150c3688c0f087a183c1ea8b5711d2325c66a8d0518e62cfc5a48b5f0c56151c4d485cd182e0974376872306ce119c23b402591c2260427884f9066e1a8c489873f004a1032118c8e109f20cda0e5cc9719aa31cc62f800b0a861b44607843d0c1e0f5430f854708621bb4391848f11e62d5c47488ed06ce308c4eb881514d20b4206dc5ef01b6044c47040db960e002c344843d161e10dc2a186d1181e183c1ea8b5711d223c402a8c9700be18e42458cd5000a34144768c730bde13fc479833b1a62036c0cf815d02be2e0415f825b0c3e317c2c18b3f0a8e2d242188b5f0dda1c8c67281cb11da23c402a88e911e6036c002838a83972bcc0bd848f0892045460b864f18fa323c0e5890b0a36227c6118267102a08841438cf519ee11ac40c855a81b723c4479833b1a62015464b8639000a341460788ed0d122c1c21e8b0f086e238c57880db051a2e041188c2313ae205453482d081b72c1c3448af1091e238c47888f3067634c4005843d161e10dc2a186d1181e183c1ea8b5711d2015464b8639091633540028d0511da31cc2f7858308120f6459f8c5f169218ac2a384310dda1c8c06d822118462e041b342d199ca33546398c5f0016150c368843d0c1e0f5430f854708621bb4391848f16ae23a44788b3f16922d7c2e68c170c9e31f464781cb1216161444f862504ce33d467b881b10320d1c30c8647015108c664b8cd518e623c431c8c5f0016150c3688c0f087a183c1ea861f0a8e10c4376872315e2123c4718d3116ae0d9c47440d38bba034c26087cb03750876607823081b71b5420b852105e2036c23082fb043a2792107cc170c9d07b65ab88e9181e26a41ce820f0fa2045460b41ad91c2122c2f7822109920a1c195862309c1017e0d6860511c223c402f848b000a34144768b070d1210f458784370a8617bc032805503b607545aa83bf11e60cec45f88610ca634c4168829b051a0b9461186bf05fa205449a85a90b32040433283cb017a07b42c6895a85cb317c583800b0d1210f458784370a861b4460783d5192e18fc478863919aa31cc59f83bb16921b945af8431013e1bb43918b8103910b4647888f30ca606b445f80550c0a238447682d10eba0c5418b86150d510b4647888f30ca606b445f833b160e1a2421e8b0f086e150c2f7848b00be015430288e111da076c0ea83bf16aa0c3c0028d0505ca308c35f8221102a0a1c49a85210b4e0bc435482d109c10b9669888f1160e002c344843d161e10dc2a186d1181e0f5464b860511c218fc476837d0c7233546398b3f07762d243728b5f013e26a425186ed0e460b9410183d908ee031c1e68577044e16641cb80bf10410b966078c9711e218e45c081c885a304c429f421191e217bc44587d70faa17920eac5ab0b3a096c354875d0b06163a0e4cce518be335463988f11352120463e8c8f0396242c2c2889f1856099c60b8cf519ee26441a38819000506b6479805f000a23c42f78055039207543ae88f1067623b423381ac83ab23844c085dc839317bc16880650bde079c47888ed0916017c4798055192e0cec6988b57033e1a24583843d161e10dc1088af3091e13a45af800b0a861b44607860f07aa23a40db866906fa18e466a80051a0a31cc27f81db02f6096c15f858318be2cfc2c581d5089204fc41a83090e66151c21886ed0e4607246118221102a) (q (ReplayFast.packedGroup 6 0x37e06f88e081fb03240aa88f311de237c22788e111e219f40d787ae81e3210c0f440c991e6032447180fd11de03c406488ed054e238418988e281fb1ee420a40f1819223cc29c88e2819323c446f810302f62e0464b88f3033e318447788ed0732303c535835b0192237c476804d11e623bc430845104be03f444a88b30dc21c3443684ed05921074078897a81fb23b407e88df11de0a3411581fc81fb237c47688ef05de013439a40c991c22a04149816f054e23ec0f5847702ea170c59f8d051846209c11682f9060214dc3848b4910c20df430f85c70a8e2bcc21885b709aa045460b8c2b09da23bc074815d051a03f4064813502f90826476866704420df43ec417b91de040c14688f311be23b40bd88f111e602ec3a681f311d105ee47082a708ee076c11684ed03f9040e47888df11da040c47088ef041223cc3dc837d02f61cda0d7c13111d905ee0f581e10f7223b402682ef00ca058402e8319052a185c0bd83f50562051c0d782df08fe19a41ae865c84230174179410391e223cc108886108a219f446287050f721e84477828d0e36040a118c8ed009a0bbc10183ff129e2762108c8df041223cc38d88ed11de0bbc108421582c20d941ac85bb08f1084618681b707620afa104c8f111e61ee446f80650e6e070647488bf0f7223b447782ef02c2218435486cf028e0b7c0e0876b06ba079c2dd84d882e708244744131851a1322028c13102e60142104c4cf06d107f647789cb07b20bac18e85e0808717e440680431a6107ce47988610bad070647484970b8207020f8c5e90c0216f430e414b8296179a0f4c5ed0ae1079612b821483ab058413f41d391ea22cc4bc41cb99ca23cc16d8965075d06ae0d584de838f23a445f8126835f01940a387fa835b074c0f8419983b604b20cbcb5708d1064e47884ab07ca16ba081c8f311e2194c430850d0d46040a0bdc8f30ca6218434d81e507e905c6211881109d104ce09c813282d723b411082750091016e02d8222825b06dc096826c822f000445e40fd87a606641f083c881bb13a405f409b846a0ff404d4003981e23b467288f316ae2cfc0238c170c9e087463e8c67191e31e44858c8b113e0bd46768cd90e621fcc67585930f5a10fc67c862f19ea33dc40c881b068e0d2400186470509036e134882881b32d7c02a40d591de0b840624017802e0054413828a815b1e0424d85f28103011406a4075817a1772000c8f10bde000447a807511de225c11b884b0bb901d62f781130102000447888ed11ea0b8420982030bde23cc430858711661f2419d874908720fdc387870d10761b640f2848d055600fc044809903be1d941978363027e1cec23388330a9e0364122824d04c607f44e080a304f601d409e8491086a15ec0f484028133103c2338932810323b447880010bde033c04082e100ce23ca040c11311c1019e47a85870f921c3c29080418452119a000c00111e5001617e8040800323c40008653117e00142f7803390c2177426184c10a7e20ac33d817680030004479402589620482000c001010200040338005004a00042f7895d00650206477806791e2095c2588120806723b417082a301121ee42e987e50fd2162a015c933115e092a000c8f3004a00143448b07087a2c3c21b85ef000200ac477808101a600cc3e684668067122c01288e9036e23b41be88f10ca600140f385ef00ca034c2a5872910161f342df84ad11c2174c35c814701ba076c2b1803300ce0bc415d82e709be0fac08082090a32129449a82690f15019e470895d11d223b43d282f9048e091405681f904da1cfc1db809307c213bc03381c281031a24583843d161e10dc00280cf192e335463988f1005623bc31c800b0a861b44607860f07aa2e0430f854718be10c43768723067634c44308d0515e6123c0f98c170c9e31f4647890b113e135c66c82f5191631e463380990986130429f882b0d5e1af404040998bde1772040cc390cb5019e04c87ec806705c406d402b91d21a24583843d161e10dc0028025000206dc4768065006600ac16582c30052209c096898109e213f427c806680571a24583843d161e10dc00280250002033c64b8cd518e623c401986390016150c3688c0f0c1e0f545c0861f0a8e01940f3802b11da0b842f780d301fa1f340b884670e6900ae579848f16ae067c0f98c170ad609743768723067634c447682e1040625741be88611a0a17bc1ff824b005629a42ee84c309821e9429f82591056308c3578c2b187216142d18c7d191e242c44f84d70bfa336408b82f5030a020464540678d3219ac39284aa806723a43448b07087a2c3c21b8005004a000447681b70bde019401982cb0586209c089812c806723b4170895d07220a8c046820306fa0d0c15a824b00560ee41da88f7014600cc033827a81fb0b842f780d30a4a1f3428f85d308ce051c2a880db82d6064a000c8f10ca63354583800b0a861b446078689087a183c1ea88e91a0a23b463981e70bde238c578848f0002218419287e28003325c00085dd10162e0406984931a62130430f80fd0a4a1f342df835f0a3e151c21a883b08ce1abc35e86b90ce2100c61c8c2308b611744d483e708b2184425186ed0e46036c236817b11c6080c17089070ade08141f682690d261a440d784050e3a16520bdcc5f090231f4647890b113e) (ReplayFast.packedGroup 6 0x93c0d188e280f30a0c287831b06a501ce47888e900a201e403981c111e501e647a88b70bb501ce02888e911e601cc00788f10ca622fc47682e704521ee402683730366091c43086f30f3a054c374868c80e723cc47488e300a223b429c81b280a323a447888ef00a201e44708605034a1e8426781af04c201ca03cc23505c60654231860c80a323bc17188e911e223cc028800f051a01e40e888e1035e1aac05e817b11d9074647688f311d223c44778051051a003c1c4828083831a3c47041b391e2194c3cc800f016a0b9c114805d08e6061c164896d10c2159436141a591e2104c1718605046a23c414682a905b202f4147807305fd003e08b800e8313308c607818911d904ce0d2813283130d3c3e88188835f23842678326806f0ff401b41a391e2026c209414f98e6053a0c9c2210f8d05f64748b550c7e17ea0bdc2e1051a0fbc375850082e7308c54088e10b0a10cc289842482e3308c54088e11856146c2c2851309ed057e47a828d06e9057636282170435054e36289950d9105463c681b2829f33541ea8547135210c44098cd504de13ac23e4141822e01ca005c00b0da22cfc0ec41398156142a09ac8e102de2a040d185f4826304bc2c240d986b62c3c00b838f02e20362097c513030904ae4858c67113e04a663c898b09ad049614485f48043168c0ee83408033008400f801911be02d411e41158036142a085ca970a2a2a52083c15d028104163dc841481ff17b42ee40d38bda0c2c06940fd932203c62bf808308620fa2074c8470e2d039611380cc81bf17b4092812f0a0d0336026837d03f20342065c7130d89032611683fe818b212c3eb83ad0aca10ba017cc19185600ba061c0ab053d00a60db80288177238c46f88ed05ce013405785088047008c010826e815703fc09282da8037006400d826e814b23d43dd86608107303c1074073801e104c478405191ea22d401b40178b3e066a009c1c70202030a007c00f11c60c4c065400f802e237c007823111dd003e00b88ed11be23cc009800f034a069c10f806108e223c44a2833b11da0df43b08612801f23b446f82e7002e23a4007860511e60144477828d026201cc0b9800e80e7029433388f1017a090c45f849f01be1e5432586930ec60e42028c8e901060b9c11088e90c0a02ec026805111e20452007c8e9002e23cc46f88e111f6003c2648131053223bc17980e4802f23b4009801711be06944798029018a004c00b88f311be01cc0d28065019202e4055802911e21e3c46f804d062a0ca420440c587fe23ba039c8ed11e6004c00b81a511be019401487430e7e01cc026823a80e721843a2401791da237c03988ef01d20b8c14688f311d2005c22789710c0a23c432988bf093e071c0788390802f237c477828d019a21843dc88e103b60a9c0ba85d9002e20c41808843009a23bc171828d054619bc06287e501120d2c08340f18a921a4a074c07311e6019446f88610cfa23c43ce8653097607043dc873680e723b447488f30d1e237c47482e700e623cc45180b310c21ee447080b511e2194c45f8257020a175c367880702a2054c22681f104f212744b685d10f361ae43d380fc80e723cc46f88ed11d202cc43087b900e623a4028845101e101ce47488610cfa0df402682e711c201cc0aa87af11e103361c080e88193069448984a681570a6423888270e85003e0af800e80270324451801311e61ee408588e30bda14bc421878d12e223c40f2865306be11b406684950d2a1a4c37d86a2810723c445f849f0c0a02cc00488ed0442013417380bb09ba16f408a815502a6112c05581690ca214cc2b683930be2020a08ac1c711da131c1be8276821723cc3dc801311be23b40648065089e25c4430810b11d2045447881e5059200a43a184710a1a23c432983970e9e07ba08ac0c911e60cec478410b91e6004c34780c881e304a43bd8605017613743d184990fed004e46f88ed0026238406588f301e223a40db810385ce00a41ed40f191be23b4064801311c2032c479886101e202cc47887b9020623c4329896d0d721692081c6210fbe07ca07ec5d5106103c60ed88f1016a0a0427a81610b9604e421440cb91c617b429788430f1a032a055c85910720bda028c44b01560de41d588f080270144227805102a6053c00980f111c5004e46f88f300a2032407e88e1020623a40f0815511da019433e88f10f5e02d4108850f00260ddc15e821481fb237c02888f3019203f402888f3019202cc22681e304f20f1447840fd91c223a40f08155089a19f40f185bf04f223c408580fd0f5d040e059844d03c609e41e288f081fb025425040e591e20f1443085b080a3014406488df01fa23cc07288f302060322072c8e111d2078447680650cfa21841be88f10de61e7405a80ef0e8a058433480e505ba0d7c08a87c481cb1e74379867d11da013417387770452111c21385a10f5d014647185ed0fea014426780e4822b11b40c941038f72218447886f3117e194c3ce869d0f4503f607e88f08157074405540fd819223cc26783070c0613e400487b90f421bcc15b84cf114612ac09587510eaa11b43a685d50a5a0d7c3f787210a75032e028856680e7228c19680cb0ef60ac42448072819323bc07e828d0192053c0a9815511e6237c47682ef01e2238c026844f11c208240ba85d90c11)))) (q (q (ReplayFast.packedGroup 6 0x1bbc3918ce500da25741fe88ed06fa013417383d904061cd400c80c9004a16cc1138085055a02c42ff875d1055010e47688e1018a2e04540843d167e02dc1df861f008e23c4479833b1a6223a447d8399181e18e464b80090086014403888f111e622fc476830d02c217bc06783fd06f60b54187893d121e081c0c5817709861772038cd0501d22d240698816808723844768c73181e23ec61180c517022a0421e80b7077e187c4d483990a8e011c47888f3067634c447488bf0ca6218405a8639192e002466a8a6b052610dc5a4841f182e09743768723019a008463e8c8f1216227c021865311da0df402682e7040601c400c80c90cea1e0c3d987128087317c6338c7919160bd466c83dd19de1fcc68287310086003427a828119ca090c16486fb19d605040d88cf9028a33d2066ca81087a0a4c21b8b49083e305c6158b5508662c1c09a40c591d2238c06688f30252303c47088ed11f6308c540843d15e203e429b83bf167e2d240be89a90732151c474804711c6037c47888f3016a0c2c0a088bf0ca6218406680c51a6218e464b800919aa014408b80d518be1b0c6398d050862090c376839f0e461bec40e82db090231f4647890b113e135c66c82f5191631e463385851856305c5c0841e82530ff406940c591e20c3c2f6888b11fa0314000814a819b2a0421e8af101f214dc1df88e311d218fc5aa88e111da23ec6118399181e05bc47880470c72325c0048cd514d6108c0be8547135223cc19d8d31019a0ff45c0841f160e305c12e8c2b04fa0084377872302522cfc0c441299a0a23c431c8c97001233546348c7f191e242c44f8c730251033647988e111c62a0421e8af101f214dc1df816f14d6108c0be8b5516be16dc06640e999ca3354639854718be10c4376872316aa2d7c611841f01c70724078801b0271033647088ed18e623c44748047016a23ec1858141067634c445f865310c2303c61189a90732151c31f8b5502de2a0431c8c970012335459f80df0bea227460b825d18561bb439180b318be020c63e8c8f1216227c06a8d0509ae336417a8c8b18f2033463340d585ce23ec05a822905021bec19040cd970210ca059c0df016a23ec1858141117e194c43085ed051a115403880e90f0606c43d984bb0b921c7438f82b10b1e1b7413288bb0cad01ce05a81db02c901b662f8c6718fe323c485832305ea322c6398c78802723a445f8012808f002402388ef051a23b4337802500a6238a023c8f30166238447688f1001223bc171828d07b20dec10182a3011219bc01288e311f6011c32988610bda177445f830b0bbe16742d686a1027e117c116814d0b2219ca023cc610732303c59f8a81087a02dc57880f90e122e0430f85470862308c2f68d050bba12dc6728047160e123a023cb3f16922d5c5af8a81087a02dc384861f181e011c0f68c1700da01ca059c8f318c223b41cc8c0f00122cfc54088ef051a19bc0128af101f22d2421e80b70e1205f42a3843111d218fc5aa88e111f6308c0b788e30bda0dec6828c9719aa2e0406985dd083e31cc53585b7160e12dc0418c17031231f410e8c690e220f7a012c8ed04060f641ff837d004902b666a80ac80e7325c66a878119ea33dc1a48c730be5014614682e311e201c408b847b0a4100962d98826801f23b40db80cd04d9002600788f104ae0094004400f801e01cc4778230801f23bc03980c900a223cc3dc841500e623c4430841301661a5c00783f307f20352059c05111e623c4209807311c21ee420a88ef02660fe41f980d480a717b40894009816608b4478841300e6002405c805111e602cc340886111e2104c00487b9082a038c02982b70d0617dc164820b06fe02ea029c0e300a223cc476807311c2076c00481e111e20cec3dc8415009a02cc34085550cf6194c430822d082606dc41d80cd065202ec2c4809d0e7e09b40eb831d078e0b04049805300f605dc00e87870385038e476807311de02cc116804d0aaa1cd205cc8ed036e033405c40b380a223cc43085a4801323cc47888e90166002407182b70aca23a447888f30c0a02cc1d5819d060d038e00488f311d202cc478841311c202d40a0805101c623ca0a0c22d0ca615542b2815312d9038e43085a4801301cc47780c900e623c4479814100a223bc474849f0c0a137411880090f7221843d48831107e038a0a0c8ef00e6050411683fe828301cc477823100e623bc470805111e61ee4478841310c220c4421813307e60fe406a413391e223cc32988610826003c03886c2820710c437740d591da23bc14683ff06fa017c06a8227104e0d2c3454079833a18d2039c05111c617b44b984150f861774421852f0fb60522038c2430f3a05d2028c8f100a20ff4209405180a223c4186841280a301cc47088f111da0b9c11480510a1e1ea40388161009a0dcc12388f30282001c43086530d061b141af84bd04160602038c8e30bda01cc08988e080a323bc12f88f1082623b4471852f00a223bc03888ef051a0b9c36082a280e723c4209807302a202d402888f111da0b9c114807911e60504329886102a61b0c18681330cfa040a0a9c79d030d054647988e3108601cc29785ed11461ee40a8407391e223bc479814111da01cc47680b5096a0e24153407391ea0294387871b05010146478805107fa104a028c05100e6) (q (ReplayFast.packedGroup 6 0x21e0f385de810b1a1c34283c511f101fe00188f311c61ed40d44079800623c43ce88e30bda00a4379800d0f6208fc38982ed0a5606b413d81ff074500c62f685dc805300c400188f1001223cc38388ef0b8a23b410182ef0f3a0644014836f06720cc4114817910fe021c150816301d501a6292856680bf204433f403191e623d4004837b000623bc14682e300120f6447682030062017c034807880fb1dd407b407991da218433e8557081621fa034c22d059a0104413871700d22422039cce50e5d01ae66c806a80e3303c2a3406d913e1cb2035c89f19dd019e63f8c9080b331f437840578a221b4202acd2f0d61014e697857c80a334c435840499a6215f2023c377008d010e4078278806302344774029861a0f0a013c04911d90066261842e802f037c473400391e2000c47a88f30676161c477870d002e1f2401340178032080400b402791da008404c4017800623d447888f3067629ac00b88ef0462006402988e2802f0d6c478800311ea23cc2c3870d0f920a74013833b11de002445980191a5e308c00387a910c2194c259835f19ca1914583800b161e005c29b88490086238c579819f019210ec27480bf09da089401483b3181e0b7c018404380a60062018cc61192e00c40a74019800623d447888e1016a23cc19d88b30f92161c477894d05c6006417e80a70ee221844154019800623c447a88f3067623bc0048a810086238400c8051019213b412f405196ae308c47a87c90b0e1c3419d88ef05c6009c459894d0db21d24630843d02de34bc64b8cd515e203e44768c0f0c1e0e64010820310d6229c04c803f0bc22cfc275813b169210641978b5f00d6209c06880a101ae1e240d08b0714d6027c67281670572151c041802f0e81011e08e80ef0486166a021c00311ea23c447488b70086181424f85b511e61d243e4829d00fe160403c404391d223844798019800623c43fe88ef05c6002447a87c90b0e1c3445b894d11de1ef44768067040620ec01f809902760ce41978363027e254439d4003800600644798024805312ec10c82b0804b014c011c8ed11c600a41be80b9036e0f3c10580ba803b23a445f807f0c0a0adc00387a910c2194c2b2853f08c205a425d862d0f290066474800311e61a3c0234003808e002447888e1016a23b4173801903c2000c0db804d06fa076c0fd8073015e02740078153034e024c047801d04f6050c09e88f30ca6008c47888bf126a16b426585df117a075c05d4023895e06f403e83a5076a0cca010c83b0aae1a0429f400d91c2043c02b83c08007006447088ed004a317c0f58003062e23dc1a8817f04a1000e479801911c223b44788009008e303c4718af1000600346398b5719ca0e64540843d01f214dc59f87091702187c2a383fd1a0a0cec69888fb0ca6218417380b502de18e464b83d90406008408b80ff0982130c29f8467107606ec0a9833108a60d7c0114021950203e45a48b5f184610f429b87090c3e26a466a88f114d616dc0928055182e09740b886ed00421c8c63e80ad191e31a4485889f19da1cc436b8cfd19ea33dc1a483471032206c045402591e6006447088ed11e200240238c0f11c62bc4001800d18e62a0407c8b3f16922d5c5af8ce5073210f429b87091702187c2a383fd1a0a0cec69888fb0ca621842f682e7016a18e464b8cd508621bb4391802514d6045c07f84db0982130c29f84670376054c29286c50ade2c1c0b6848f00aa03c408a8058804712f4362400d91c223ec6118a81087a03e429b8b3f0e122e0430f89a90732151c1fe8d0516920cec69885ed016a05bc31c8c9719aa037c2658129061616742d58a6b0b6e050458383cb0d52135402a87850aae04fc2ac875d182e0e3458d825d1856317c0b980a9067a319c3778c7f0e460abc14f83bb09120b6a001ca8115e203e459f8b4900da2d5c5af88e1003223b421e85370e12011c47888f3067634c447d865310c2238c1cc8c0f016a18e464b80091702187c001811700a2008c682800d09ea090c16486c30cf62134091400391c200644768b3f008e23c4479833b1a622bc447188fb0732303c0b78639192e0024001830d062e05fc68284770085000e0048cd5192e238400c88ed18e623c402386390732303c540843d15e203e429b8b3f0e12187c2a388fb184626a44718b4900da2d5c5af85b700aa305c12e86ed0e4623cc19d8d3102be317c001402399aa31cc2a38c5f08621bb43918ce518460724011801b01561e2428580fc80db23844768b3f11e223cc471804701be02cc5c088f1008e238447688fb11e6218432988bf016a238c185814101aa341462f801918e62a0421e8af101f214dc384833b1a6207846118399181e05bc31c8c970012335430f8547135210c437687230086045c3618243023a0e7c0e586fb1039010e66a8c7318be2a0421e80f90a6e1c2430f854708621bb43918ce51692308c53585b709aa01540714033895602540df4025950210f407c85370e12187c4d98a8101f22d245ab8b5f1846303c4768cd503da015463e8c17191e05c4095401991e223cc4748043003217bc1fe88bf0ca600ca00cc04307fa341460788e111da23ec61180c517022a0421e8b3f016e0efc30f89a90732151c02388f111e60cec69888610c72325c0048cd514d60a4c06684371692107c60b825d0042) (ReplayFast.packedGroup 6 0x1c44288c7900461f84607407991d623c4477803308c212c446f405f845e237a00bca69001e1e7c00b4033970229a41ad8b07001e183c30f805511ca23cc61188f111d623bc19d863918be325c46f8079097e1304540853f00be335403d88ef00f2017c66a88eb11e6237c260853f011631cc47588f310c220cc2df835f170229a41ad8b07001e183c30f8c23181e26a44728055033e237c25f8a810016019447481e116ae23c4477833b0c72317c64b85ef0c621c8c0358af30abe1d6c0a380850f3e242c02c885118f2021c236808d11d223cc4768c39106a1ab434f83e5006502361c187e101b2154c0e7842c811723ac47988df098214fc0dd407b91c62bc40dd843b181e0d7c02d80830fc231cc0058a6906b6003c307861f00ca040c39188ed00d61e7c109890b106a01ea043cb5711d229a446f80ab02160202042ca6906b6003c307861f16ae23a447680830902144c06c406b801629a41ad800f0c1e187c03286310e46308c60789a916ae23a421d8197073a1f84035405f91d6237c02f88f080f323ac46f85ef0bb901ae011806a809b238c578804c80bb03cc0ad404d981e33540058a6906b6003c307861f00ca23c4477863918be18c4391843b184623cc19d88ed00b6017410787e104261f443cf883500f1005e4858cd511e629a446f8071138e21440398c7900a20d34024806719ee142c00b823900360e3c026405591be0f3c470402b845a24cc015813b0e29014e49a86930ed20e42006cce50e7a1cbc02a820d00a6019c464800c80b72d5c4748a69001e237c0cb805b01b102061c180d90fc101360268382809f23cc5348cd500e2271c428807318f201441c1834d060a01240c2804f00cd008e4768a69004604bc1c1407f94d210ec64b88df041e1e7c485807110a231e41c18305030a154c08581cf13862cfc224405d981e3354534835b0a6e015c307861f00ca18c43918c2316ae23b421d8197049207b43f0879f12160174038407d8a5e0e8203cc90b070601e203dc38700b101ae3cf8c791216214402cc06b00e6014402c820c80f331e442880708047308c011407199aa01c203bc64902b901c6035807300a20d3402cc049001a33943e7401598e60162008c011002a1b4a007c35b001e2392006ccff0019019e67e800c80a3341402840559a0a015202cc15700b100be01788f480cb101c0384061842618da02fc48b0bde095c076405d90a231e463381310c51016e10987d10c6d01360cb87e0808f19e427140438c76019a01dc8ef0eae00ea004c3030012148a01dc4870b7100d642385d280630edc47b402f8e1a178a012ccf519ee0cfc275834502320092014c2fd0325009e05b8056802f2a5c54a86190a2e005a012c11b11fd008e0178c668013002407a401d84520fba00bc5190a89004e47a87070f921392007c05f0335003668284428013030c3174003805223c400186f30026003c1fe88ed001e002401488f3002e00340048022802f016c00e88f08027047c479400d8012000c47888f30c16003c33e8029049e0adc3d084cf0de60e2400388610a7e165c22785cf0ef21dfc183860301b600c42934009801e004c478802911e6002400186b311c202d40f086f30cfa194c4308047002e238405a80030cfa004c0f088f311e2194c4308047001e00a437988bf001a009447988f1117e238405a80030cfa004c0f0865310c2011c359800f00521bcc12787af07120194476804d06de0b9c03c402591c605841b883a704f61efa00bc02511c202d433e81e10ca62184023879d0de6093c3d784bb11da0dbc02e822905ce005c2d080270c36114a012c8e301361ebc1c480650099005e0f082ed02860c84254807b037a06fc0c7873f00ee07e4380401391da003c478800311e61acc186801311c619f404d87af07120554032879d06e205841d388e1016a23a445f80290de607544ad88030076049c04a81ff03ce0cd2009c8f311e223a445f800f000600a4379824f010a1ebc1c4879d02aa005c4ad400f800623c4007801311e61acc012403188ca039c48040138006003c267836911d1003e00988e1001e043400180b500720bf40f3810904d600d401888e30e060b9c47640318bda021a009c8e1000623c405a800f021a004c04884f300ca0e24479401380622384001867d11e200a4379879d016a003c086801f11d223cc1c4865310c216fc3d788bf00ca12ec1e0801311da079c0e384bc8063000c47188f30f6a00c2007c003005223c400786f3023e23ca007c04311e2000c014807f11e601f447080b501020114030800e80fb238437983890cfa019405a87af009b23b4026837d0ca61e740db88e1015e076c0fd80e505ce04b439f8247058e1c4c35187b08087238403f88f3011a000c476816b06fa013411081c504f604f4021877500fa0382021c07f11e6238404688ed001205ac1be8221038a09ec173804d048e09cc13880d1040e23a4021813d11c20bf403080b5026e018c1f5810702220d4c1fc81830a6a023c19940438052000c47883c5011614fc0218951105a07dc043408f90c2102a046c8f111d222fc00180290de60e243ce867d0ca621842df80650f5e1a7425d88ed0e26004e4788003005223b4026837d0de623a445f879d0ca61a7405a82e70dfa19d416282070026062c3d582a502020c1a045c4d30971))) (q (ReplayFast.packedGroup 6 0x23c447982cf05a6267c14b829903ea081c120818b0d960302008c2c911be17bc007800111da0a5c14c81fb0182238c1fd8068801f237c00588e1097e23aa006c8ed001e000447988f1001a23d445988df001602f411488eb0982130c24181d3002615cc2f1894d1186090c472811700222184479401191da004410182e1007e00041b7822911e223cc00386530d8a15d42f5836106ae01bc2d040138016003447988ed0012000405e88f108aa0a442c3401191e623c400688f51166002c05e8009000223b405280371249003e46f800b11c212fc475400d801602f4004800111da0ff400e400b91d6237c2f785dc8013111446f400791d6000400383fd11da239400488e511da000400388df07fa09543a58222801323bc186850e800f23ac46f800704022382003c00711ea237c2f788f311e222cc47687c90026253403a8028800f23d447988f1067623ba002c8f511e223cc3e481d28003239c475800111be13142f785dc800323c446f88eb0bde23cc476800511ea0cec3e488b311de14c403a800100520804470400194d20d6c0038af1033614dc02b88df11d6001447a88f311e21f24459802f181e238c476833b11de0b8420989490a62080c15585ef00ea010416b8c73048608dc4358089007e318466a8c971846218432980210e7624cc126830b0a4a028c4748b570c1e239458381a10f1210ec12480dd167e1a8403289a9089222743f0820f002a1c8c00084bf11c22a045c089c3069e008c023867900860024006400191be17bc47685e7046600040da80ca800f001447a88f111e60cec47788ed0f9222cc29882e108262524101803f05560df43e4802b09d9001647988f111be001447580070ca6218426184c10a7e22fc0bb867b1055001e46f88eb0bde1772002c8eb000e237c00784bf11c223b405e8005098223cc261853f10c2002c01088f10ca6239447481e107b2080c14682e10bde004447688df11d6003c0058007097e238405e800511ca23b447588df097e23840ed84c111e6130c29f8861004223c432983d9040623a414682e10bde177c02085d3105600043d2824d0aca090c1af802d0d8a12f4374801f02860ac42428017076a0ee4018401790fe1fa43f2858a8023238c32f81bb020a00d43ad85250bbe01041af80010f4a093448382430ade00b4362816d040a1b8c25e82b101b60cc402983b5077216ba007c8eb11be17bc2ee400b91d2001c14688f311da21840058477045a244c1ec89091055002e47083cf11bd001e47588df000e130c2f785dc800f23cc43088eb11e2001c46f88ef061e14fc41589050ac9001e00388e911e223ac47988ef067618e462f8b81192e237c2f78a6906b6002c17e8017003212fc05e8a81001e25741fc83f30bbe079c4728663007231cc01280111332009c4718af10336303c583860f083610ec30f805b0a8e083c318879f121615a400d84b111dd006e66a806d00a20834024806719ca271a008c00f07f2002c1f988eb003202f400388df0bde12fc00b82fd192e2e0447682210bbe079c47286630072009463988ef05d22a04479835f0f9a23c419d863918be29a41ad801b11d20114031895d11d6237c17e88ef11da0884174848b0bde23cc1be81db10c2066447b8833007a00440fc84750caa012c3b281df04f6031c0f78143039a0cc41d488748037238c578801b0336303c66a8b070c1e106c21d861f00b6151c10786310f3e1c8c485806d00a20834024806719ca271a013c04500c6237c17e88ef11da088417488eb11e61f3424588f10bde0df40ed8861033223dc419803d03f2012c13d813d07e216e43f387650b16077c0dc818c801f237c003800b05fa23bc476822111d6006405e82e9097e2a0400b88f306be0b243208b5711d223c419d863918be2e0464b8a6906b626bc63988e50822238c578819b181e2c1c307841b0876187c02d8547041e18c43cf890b0ad2006c007806100fd006e47188ef0916228c03e84cd02b211ba00cc22f11bd005e47988eb002e1f2c07d81ba802f048446f400f91e223bc31c8c5f14d20d6c00b8355001e183c30f85470c62325c66a8723087623b43208b5711e60cec02d820f0f3e242c672804e802f2cfc013400b91d6237c2f7811311c1001e5ab88f111d623cc477833b0c72317c5c08c9711be17bc534835b1846218402a88e5160e003c005860f0c3e019400b84c3000e1a046078a81070a16940008cd50032238c579819f0876065c04187e10206008c3918421121601644288c7318f1005e03c8cd5192e317c47888ef0c722c1c0058a6906b6003c3078b810c3e019402a88e511d6237c02f84bf1502308c4798033002e303c4d4833b08c20d7c1fc83f3009a0214081872316ae23a4639879f121601644288c79010e33944e3807300a20834024806719ea0cfc285809700360202026c8df097e2a0464b88e315e6067c639806a802f01e466a88eb11be017c25f8a81017a23cc47888ef006611841af86f90a7e1bec583800b14d20d6c007860f1702187c03288e500aa194c4308c23067618e42458c5f192e17bc476839f18e6090c318804d0e46067c0388af3006a303c672811713521b1428080850ffe017400b88b9080220cc49a82530ac606ac158407199aa002c534835b001e183c30f80650c621c8c6118b570876065c041879f1216) (q (ReplayFast.packedGroup 2 0x23c400088f307fa23d445985da800b0034477800511ca23ac004824311e6001c000830d11da218446f800b0982130c114853f022e17bc00688ef091602f447886530d86208c2b2890506be23a400887ff0b0601dc02e86d50562238c01d816109a10026000830d001223b4007800d11de237c00580bd0452) (ReplayFast.packedGroup 0 0x11ce2394000800311d50006002800d11de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000009000000444000000000000000060084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000009000000444000000000000000060084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000009000000444000000000000000060084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 101, 102, 170, 174, 178, 204, 207, 235, 250] 0x400080000009000000444000000000000000060084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
