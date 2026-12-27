import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbcd722e2)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4708c1)) (.fork (leaf 0x16e2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe95cb252)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444887) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ae34c2b853)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf625e)) (leaf 0x1b23244c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fa3b45686d)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf4de2258)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x2023f46e87d)) (.fork (leaf 0x1422444788d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdedb624c)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb1d5c2b6)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x10ae0e41a)) (leaf 0x1c237c6e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc2d7e23c)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x7f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xefdd8256)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12581a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x202384608a1)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x105603404)) (leaf 0x1fa3846e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12621441803) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4b88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf8dea3d2)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2744a893) (leaf 0x14785e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe3dc024e)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb7567236)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10fe18268)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 1 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbfd7823a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x43)) (.fork (leaf 0x1ae2644b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15226448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x15229444885)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1025fd260)) (leaf 0x1fa3846e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x114a27)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12964b494))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xcd593242)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1322540c815)) (.fork (leaf 0x13a26c4a88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf6de625a)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1a625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe0dba24c)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb45612c0)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x10d613266)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 4 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 1 2 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc6585308)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10a20c02803)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf1ddc3b6)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15a2344280d) (leaf 0x142854))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b1360)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c237c6e8db)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x108e0a264)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3e47b877)) (.fork (leaf 0x12e23c44887) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1822844e899) (leaf 0x2b7))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xfbdf03de)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x13225442815) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe6dc6250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11c808)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x11361f43c)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 18 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d239c648a9)) (.fork (leaf 0xf21dc34859) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d88a)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5a034)) (.fork (leaf 0x1ae2644b887) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19226444885) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c33863)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x130830)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3c47786f)) (.fork (leaf 0xfe1dc3785f) (leaf 0x128649276))) (.fork (.fork (leaf 0x18210418821) (leaf 0xcbd90240)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15e23c1780f)) (.fork (leaf 0x17626c4581b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf5de4258)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1a625c4a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x10c611266)) (leaf 0x1c23746c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xc458123c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b22644a819) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf0dda3b2)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a24446885) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af35c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1a2334648c5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x107607262)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3105209411821441004) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xca13422805) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e27c4b88f) (leaf 0x158880))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfadee25c)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1aa2744c895) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe55c3250)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8d6a2d2)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x111e1c268)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 18 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 15 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 27 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e80c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x70060)) (.fork (leaf 0x13225c4a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xee5d5254)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15226444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3345688d)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x131832)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcf597242)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x14226410819)) (.fork (leaf 0x13a2544681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf7de83ce)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a62cc49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe1dbc24e)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb65652c8)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10e615266)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 14 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 1 6 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xc8589310)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x9a11406805)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf3de0258)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x10e18d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdd5b3364)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x119882)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x109e0c416)) (leaf 0x1c237c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e23c43883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19216424845) (leaf 0xd4da2246)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xf21a42c849)) (.fork (leaf 0x1822844e821) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f82e)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023f4788c1)) (.fork (leaf 0x1aa2d44a885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xe7dc838e)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbbd70238)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x114621440)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc3a859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbdd742e6)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4c018)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xea5cd252)) (leaf 0x1d2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13224444885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd65a5246)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23643c859)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xffdf825e)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3785f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x12223c0880f)) (.fork (leaf 0x17627c4d81b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf55e3258)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1a22844888f) (leaf 0x144858))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1338b6)) (leaf 0x1c237c6c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xc3d8023c)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1422644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xf05d93b0)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdadae24a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4588a9)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x106605262)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18a25446885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x15229c14827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12e82c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x13a2644a885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x128820)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8569236)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x110e1a268)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 5 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xc0d7a2f2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x64048)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x15a29446885)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1035ff260)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a468871)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xce595242)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744681d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf75e73cc)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12781e)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb55632c4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10de14266)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 20 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc758730c)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x9211404805)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x151872))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12c828)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb2362)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023e4788e9)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x10960b264)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18e23c44887) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce12423807) (leaf 0xd3da0246)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19231c24847)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2744a885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe75c738c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbad6e238)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x113e2043e)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 3 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1f21e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbed7623a)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12a8a4)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1f23d46c879)) (.fork (leaf 0x1922a444885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd75a7248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1f23a43c869)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1015fb260)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x121892)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a624c29813)) (.fork (leaf 0x1422744d895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12d82a)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1a62cc4a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe05b924c)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb3d60234)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x10ce12266)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 4 2 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4d82302)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x14226444819) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf15db3b4)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15a27446885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdbdb035e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c2374688cd)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1328b4)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd2d9e244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x820fc1e83b)) (.fork (leaf 0x1c22844f899) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfb5ef25c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2644a885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xe5dc4386)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb9d6c2d6)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1358ba)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 18 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 15 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23a464869)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc1d7c23c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf3)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12b826)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13623c4688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd9dac248)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c236450899)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x104e02262)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14622c42883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x122894)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf85e93d0)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13225449885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe2dbe24e)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11b806)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1348b8)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x120890)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb21240c809)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf45e1258)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x11718d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214424811) (leaf 0x12689c)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb0d5a2b2)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x10a60d418)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13222443885) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd55a3246)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe21b42884d)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xfddf425e)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023e4788c1)) (.fork (leaf 0x114195) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1298a2)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc571238)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x114e22442)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10c177) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbd5732e4)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x42004)) (.fork (leaf 0x13225c49817) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe9dcc252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1922a444887) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c2d853)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xff5f725e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xca58d240)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf4de23c2)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1a22444788d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdedb636a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x133836)) (leaf 0x1c237c6e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 19 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xc357f2fc)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1b22644b819) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf05d9256)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a23445885) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12589a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1622b4548a5)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x105e04262)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1f23d45a875)) (.fork (leaf 0x12a23444885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd159b244)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1c628c31823)) (.fork (leaf 0x17e2844f88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf95eb3d4)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16a25449885) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe45c124e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x110619268)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1d2394648a9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xc057923a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc3)) (.fork (leaf 0x16e25c49817) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xecdd23a2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19226448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9350)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x19231444885)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x102dfe260)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1e23bc74871)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xcdd94242)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf75e725a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe0dba372)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb4d622c2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10d613424)) (leaf 0x400708de1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 4 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 1 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 26 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc6d8630a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x5209404805)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf25dd3b8)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdcdb224a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023f4708dd)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x108e0a412)) (leaf 0x1c237c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14e23c44887) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x123896)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xa213424845)) (.fork (leaf 0x1c22844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfc5f125c)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215424819) (leaf 0xe75c7250)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11c888)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x113e2026a)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 18 7 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1f21e43b859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xbe57523a)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x13225c43817) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12a824)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1f23d474879)) (.fork (leaf 0x13222442809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c35863)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x1308b0)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc3783f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x121812)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x19e23c2780f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf5de43c6)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1a626c4a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xdfdb836e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11a884)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x10c611420)) (leaf 0x1c23746c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 4 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 19 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f63ac718ab)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x139842))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1b22844c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf15db256)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15a2744888d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c2364688c9)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x132834)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3105209411021441004) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xfadee3da)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13a2644a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe5dc4250)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb956b2d4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x108175) (leaf 0x13583a)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 2 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x73)) (.fork (leaf 0x1b22644b895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xeedd63aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1922a444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd95ab354)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1422744c895)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1318b2)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x14621c42883) (leaf 0x13c848))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x122814)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf85e925a)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe25bd24e)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb6d662ca)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10e615428)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 1 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1da394668ad)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x120810)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11e21c07807)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x152874))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf3de03be)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x11318d) (leaf 0x143856))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12681c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb0559232)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x10a60d264)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14e25c47887) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd4da2342)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c22844c891) (leaf 0x63e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12f8ae)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f4708c1)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x129822)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x114e2226a)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 19 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1f21e43b875) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11d80a)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x4e01c)) (.fork (leaf 0x16e2644b887) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xeadce252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc74879)) (.fork (leaf 0x15226444885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c32863)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x1005f925e)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfe1ec3783f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17626c4981b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf55e33c4)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1a22c44888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x10be10266)) (leaf 0x1c237c688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 22 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xc3d802fe)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1b22644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf0dda256)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc5f8b7)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x106e06262)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3105209411822042804) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd1d9c336)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xe21a418829)) (.fork (leaf 0x17e27c4d88f) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xfa5ed25c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1288a0)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb85692d0)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11161b268)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 2 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x6604c)) (.fork (leaf 0x1422644b895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1922a44c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd8daa352)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d232454889)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x103e00260)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xced96242)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x13225c0c817)) (.fork (leaf 0x1ba2744a88d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12789e)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5d642c6)) (leaf 0x15229444829)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x10de14426)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 1 5 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1d43685d) (leaf 0x13a844))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc7d8830e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11221404805)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf35df258)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x119802)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x109e0c264)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23dc5b877)) (.fork (leaf 0x12e23c43883) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd45a1246)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe21a428849)) (.fork (leaf 0x1c23045089d) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xfcdf225c)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023f4788e1)) (.fork (leaf 0x13a25442815) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe7dc8250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xbb56f238)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11462126a)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1f21e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x60040)) (.fork (leaf 0x16e2644b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xec5d1254)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23a46c879)) (.fork (leaf 0x15222442809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x13225444885)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x101dfc260)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xccd92242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x420740c815)) (.fork (leaf 0x1422744d88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d8aa)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1a626c4b893) (leaf 0x14585a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe05b9370)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb4561234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x10ce12422)) (leaf 0x1c2374688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc5d84306)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1201c02803)) (.fork (leaf 0x1b226444819) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf1ddc256)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b446885) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xdc5b124a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c4708d1)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x108609264)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13d84a))) (.fork (.fork (leaf 0x107145) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1c23045089f) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf025c)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023fc708c1)) (.fork (leaf 0x1aa2644a885) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe65c5250)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba56d2d8)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11361f26a)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 2 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23a454869)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xc257d23c)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x7c078)) (.fork (leaf 0x1422644b819) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12b8a6)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15623c4688b) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd9dac356)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23745089d)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x105603262)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x14624c42883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xd0599244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x820f41081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf8dea25a)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x11b886)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x10f617268)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 5 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 27 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fa3b46686d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xc958b240)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf45e13c0)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xde5b524c)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x10ae0e264)) (leaf 0x1c237c6e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15226444887) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd55a3344)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1aa34c2a853)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e4708c1)) (.fork (leaf 0x13225c49887) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe8dca252)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbc5712e0)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11562326a)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 19 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 16 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cb67968f01141d3cb67968eff1e5227e44fd89f113e6278c4e789c9126e272a79dcf3b1e623cd479c8f2b1b0e2ae46c18a99156e2a8c5508a23146a291452a8a6b150629945338a5b14ba294c5218a331442286450d80eb0aa2241a6c1cf391e5a3c047988f351b0e3cac7978d831e6629a44fc8a81141e2a6c5118a7d146a29945228a549e733ce47958a569e733ce46c38a469e733cd479c8a369e6b3cc479a8a269e633cc47808a109e633cb479889fe9e5b3bfc79689e49dff277477f89de9e672a2c7998a889e773cec7958d871e723cd47808f31153a2a7c5448a8b1e5e2a046c18a6914ae291c51b8a27142227f4799c9f1127e27ca6c1ca8b1512296c4a88a5c9e5f2a2c5448a7112ae29ca79dcf3b1e6a3ce47958d871e023cb45428a8714e229cc7978a11144e28dc5238a5714d229ac52d8a5d14aa291451a8a23141e360c4f289f913e227cc05985191209360e4ee8d8313bd3cbe7988f2d13fa27fc4f989e51c82277a79dcf3b1e56361c79c8f351e023cc47968f2914da29bc52d8a57148e28dc5128a27143228444fe89ff13e2279c00c89c9139d3cd67808f3514253c065038f0114113cee7958f3b14b13cae5258f0b14993cee6c38f3b1491361e51d8f0314793cee79c8f3b14713ce679c8f35145228ac50c8a13140e361c5044f3b9e763ce45164f3b9e763cac50b4f3b9e763cbc5024f3b9e763ccc4f74f3b9e763cdc4ed4f3b9af235dc4e34f399e563cd450a4f2b9e5e3cac5014f2f9e663cbc4f64f339e6e3ccc4ec4f379aee35d44e24f359e563cc45004f2b9e5e3cac4f54f2f9e663cbc4eb4f339aea35cc4e14f319e563cb44f44f2b9e5e3cac4ea4f2f9ae635c44e04f2d9e563ca44e94f2b9ae235bc4df4f299ade35b44de4f259e4a34e2793cd371e4b246c69a4f1b9e3630d2791cf1b18653c8678d8c309e3f3c6c6174f1d985a3c6e4888c2a9e3300244c5800a9e2f00244c4800a9e2b00244c3800a9e2700144c180069e2300144c080069e1f00144bf80069e1b00244b1800a9e1700144a680069e1300044a580029e0f00044a480029e0b00044a380029e0700044a280029e0300044a080029dff000449d80029dfb2474489892c9df7246c488892a9df3244c48e89289def244448d89269deb20ac0054ef39052002a778c82700153bbe412800a9ddb208c0054eeb9042002a774c7fd00153b9e3fd800a9dcb1fe40054ee38fee002a770c7f500153b7e3f9800a9dbb1fc40054edb8fde002a76cc7ed00153b5e3f5800a9dab1f9c0054ed38fca002a768c7e300153b3e3f0800a9d9b1f7c0054ecb80161f740044ec980161f6c0044ec780161f640044ec580161f5c0044ec380161f540044ec18f1a001a75fc78b000d3af63c480069d771e1c0034eb98f0a001a75bc783000d3ad63aa80069d671d4c0034eb18ea2001a757c74f000d3ab63a680069d571d2c0034ea98e92001a753c747000d3a963a280069d471d0c0034ea18e82001a74fc73f000d3a7639e80069d37001c39d80049d33001c39c80049d2f001c39b80049d2b1c740014e938e36000a748c71900053a3e31380029d1b18940014e8b8c46000a744c62100053a1e30f80029d0b18740014e838b1e002a740c58d001539fe2c5800a9cfb16240054e7b8b0e002a73cc585001539de2b480029ceb159c0014e738aca000a738c563000539be2b080029cdb13640034e6b89ae001a734c4d5000d399e26980069ccb13440034e63899e001a730c4cd000d397e26580069cbb13240034e5b898e000a72cc4c50005395e26180029cab13040014e53897e000a728c4a10005393e24f80029c9b12740014e4b88f6000a724c4790005391e23b80029c8b11d40014e4388e6000a720c471000538fe1bd80089c7b0de40044e3b86ee002271cc375001138de1b980089c6b0dc40044e3386de0022718c36d001138be1b580089c5b0da40044e2b86920022714c3470011389e1a280089c4b0d0c0044e2386820022710c33f0011387e19e80089c3b0cec0044e1b866e002270cc3350011385e19980089c2b0cc40044e13865e0022708c32d0011383e004832b0015383600483290015382e00483270015382618680049c0f0c2c0024e0586120012701c3070009380618280049bff0c0c0024dfd860200126fdc2ff000937e617480049bef0b9c0024df585ca00126f9c2e3000937c617080049bdf0b7c0024ded85ba00126f5c2db000937a616c80049bcf0b540024de585a600126f1c2d10009378616780049bbf0b340024ddd800a0b2c0034ddb800a0b240034dd9800a0b1c0034dd7800a0b140034dd5800a0b0c0034dd3800a0b040034dd1856200026e7c2af0001373615680009b970aac0004dc9830a00026e3c183000137160c080009b8705fc0004dc1825e00226dfc12d001136f609580089b7704a40044db9824e00226dbc125001136d609180089b6704840044db1823e00226d7c11d001136b608480009b57041c0004da9820a00026d3c0750009369603980049b4701c40024da180de00126cfc06d0009367603580049b3701a40024d9980ce00126cbc0630001365603080009b27000402f80029b23000402e80029b1f014c0004d8d80a200026c5c04f0001362602680009b0f012c0004d85809200026c1c02d0001360601580009aff00a40004d7d804e) (ReplayFast.packedGroup 6 0x3c3c1e982d6a117183c30c8eef2085422648483d50385421e1418914a09f2484227904f072e3bea842c79f120d41ee40d881f20f62452841c8911126216476f8efca1030f344b383c8a0ff243c2bb88ff0da541f648a836320f70adc83cc281122941de2a58ef8a0eb183c30c8eef10763bf2839c81b103e41c613f8914a0df0bcc1768ef6a0db1aac36d4fd39fa6224476c880b1df941ae48788eb20d31ae436d5067924237a46f684529ecf247c47a8f66a0cb17040a9890aa0c71e443cc8ef8a0c324240cb8f8aa0bf333c7898cd0a0bb121c82dc5950bd941662be86d2a0af0f7c82ac8691211414e1ac8338a0a3088c12a504f889e38d4229504d912e247a825c9190e4e1e3c3e990498f5e3be2745c92111b2235c7458e951249411e75a850d1d5e242c111904591ae2482821c5f51df94106484863d0cd540fe31e866aa07b23a43bb8896a04f24844698ebd11b140c610f8219044240c481350259c4e3bea753c76d0ebe3be2816c039091e240a80cc75b203140c648c892111be2174485886f2062204444e503192422174485886f0eb64064320868d0b4a40c2813c2210432087c49088df121621bc813902d1d4e263440b9025113e236442683cb078e24644be879d122d3a9e490890b10de3f7446f885d113a3a9c77e889f11ae1efc48c4ea79242237c42e890b10de22742df8ea70d1e190448c90199242237c3b49018a07720fc1c589169d4f24844858ea91d4e1a2477188d2a07304642ba8906a06f25f41c290359ea20f1a819c3cb12fa0f1a818ce5d0cdd40be72e8ef8a05b063c49088df121621bc7ee902d204a3bf42df902b832a166c2f5502d9242227c81688d8a04f248446f885d121621bc44b9027205540b67758ef3032a166c30b502b9242237c485886f11ae1efc48c50298f523be2813c90b10de217446f8899113e40967ee88071df9408e7ee90218b7e3bf280fc085120d4076289868ca03724843df88d6a0333be43d490179142235a80ac80710223bf2809c21904623e12808c5f70c023bf2807c793123140363968918a01721dc438890b07fe2482804c723122d401e04281c2a00b0d7c1b09003892e178a800c4b3122d3ffe2d485971df93ff642e88ca9ff7022c0614ff987aa0f7c4654ff78fa624627fac59f0b223bf27f9c5e50bc639e42cf8efc9fe315f42bb8905120e016404180f69fdf109445689209fdb2434454854b0d493fae3bc87770ee2030c02189149fd3241428084df0a6d3f9e22a89209fcb3c5c77d4fe3839224227f0c4ed0a613f7e22989209fbb242c2da863f0d1d3f6e3948f5705d624527ecc9090b4613b43324fd7921605340f34f87921e3e1c3694fd58da6243a7e9c91f112e26d444a4fd1850a24527e7c86307ca24227e6c90f031e094a7e5cd6b1af53d267a48c9c9f933d2464d4fc79e9232627e2cf49192d360e6c18b869f87360c5c24fc19b062e0a7dfcd8317013ef66c18b7e9f77360c5be4f3b9e762c6a79fcf3f160d3ee679f8b049f6f3cfc5814fb59e7e2c027d9cf3f15fd3cde79b8ae09f633cdc56f4faf9e6e2b727d6cf3715b53eae79b8ad89e733ce45674fa99e722b3279acf3515613e9e79a8aae9e633cc453d4fa59e6229e27a6cf4d14c13e8e7a68a5e9e573cac5284fa19e56293a6c3cd8714813e7e6c38a3e9e5b3cb45184f479e8e287a7cecf4714393c067808a0c9f373c045054eff9dfe278a7ccceff13c13ca679489d09f2f3ca44e74f959ada26ea7c9c9130dd93e4648d84009f1f24441364f8d92321f4c75089b11df13e2e0e689089f13240c00e892f003d3e1e2bf811512093e1636d890e9f0719f40f34f81804a240a7bfc63d1ef63df61f8890a9ef718f43248f7983ce242a7bbc9091eeb166c3324f738432079a7b8c85d11313dbe2d985bb1df93db648d891f10be0fa27b5cf4b012214c424489029ed3247c7b3c85d11213d9648f8f6390de224a7b0c90f042209427afc9050146021417780c89ebb20e41b08f5b8bd23d662db85c51df93d5e48a87250e62245c7aac25b04f53d4e42e885f03913d461ca839d1df53d3e484808503913d266498f091929360e5bc8f0716f53ce679a8ab51e72360a79acf311e6a3d2279ccf351e722a0a798cf4d1e62298a79acf311e6a299a7a6ca5b14ba3d2e7a5890709d613dc482808d12053d2e04a8089120613c44824f4994fe2a5454b8f2f14f13cc67988f2b14a53cc67988d8714853cc67968f3114653cb67a38f2d14413d1e50c8a1b1e833d0425a89069e83016c25889029e773cfc79d8b089e7f2bec7868afc9e773cec79c8f3515ee2b945738f451e7e2a645408a8314e229cc5328a5b14ba02c428b89049e7f3cdc79d8f2d1e62361c79a8f2b15ee3d1457c8ae11e862b345598f3f144228cc7a08a4314a6299a7a2cae715ca2a244ac8a8a9e872b9c5728abb12c22af27a0cf2d1e62361c7958ae715ca2acc55a8aa115462a5453f8f3f144228cc5218a5314c6296c52e80e70a9a241a79fcaa315422b9c5728a19143603a42a789069e773cdc79d8ae29e6f2b547828ad69e773cec79a8f3915a22b4c55d8abd1e6e29945418d8315663cf6550895d1545360e6c18a989e6f2af455d8a5b12aa297279ccf351e7229aa79acf351e56295279acf351b0e291279acf311e6a28d279dcf2d1e753cc67968f311445)) (q (ReplayFast.packedGroup 6 0x3cb47a38f011dfe27dc4f989f11e6e12644824f379e863cc47a68f2b1b0e3cb47a38f011dfe27dc4f88f3715e62b947d280b714e13d0e7a18f351e6e2bcc7a28a909e873cdc57a8fb115e63d0c5644f339e663cbc7d28a929e673ccc77f89f71e023d1c7968d871e563d347978a769dff3bfc7948f95137226dc7cb89c91262272a79bcf371e723e9c5518aa11f522aec4ae8abca41b2e2c3198b88a417482c486920d121e30441108c0ea417482c4908c110d8e303a906cc1122b6303a905cc1122b2303a904ccb11e1e32ca903d207122e1e7448c5207a40e241c18c8cd8a40f1e9c66c520599fa3c5467f52039a1e46bc68652019a2a3c6468b51fd9aa635548fe91ff915624328fecd552266354a8fdcd3b23f6247c82b8d3ca3f734ec42f8d3ca387350c6a291c3239b44b449051c3a386473448f51f9832e07228fbc81b22fd47d677d9095069e0f1a8f9c19f038947c626e8ef89c9342547f34e519ca2392449251efa01621bc7ef51ed8c5a45aa8f5cc370dc630e28f4cc45188e1c0437a8924a3cf008c009800d124547962418924a333027c0508922a1b7436c8cc51e38b36178a758c87520994666316890ea38b08348e24ddb920e37746ed8dd7041a4662753c91f122a3be475388931d621c2a8f0c59b2009477e346890aa3bb24342a386472121476e2cd860f0c5a18cc8ecc24f121d475e4838f41095e44140418902a3ab18b488d51d39e263be28e8c41907e2468a8e7c643034e242a8e6cd4307e635128e5c66d121147266b18d64a38f08248e2c5fd1219470e6a1900b1a89459631e9164a38321a421c88caa37f080c48651bd9b4a3bda8ddc535120946ae482808523554646481846f0a6a39948c851b984ea248a8d2d1a5124146de538850f14e546d604c82d6a3672c742e08b1ea36316f449251af86c20d9448f881d122946b649285bd08fe17b28d5c04321f946a62338902a34f087c10c82211242242c8d2c86f233d468e490912d233d3f4613e89351fa146867808f46a33f2364490519d986e1bac61c519b832e3e2a8ccc90722d23bdc04080fca32f37bc88f5195920e441407d809722d1464e28091918a1a3be28c7c059012244128c6c8db1241462e48486db0d2a19b28c4c92111aa269c46d518791aa24828c2d105230702444815181920e020406c80fca2af14cc482515ba2b6455a8bfc59d091a178a70ec3c9078a38d470e8efaa2fb245c1518939055145ee40f8817079545e635886b9121a065c48551779212217489d5001870e0e24800860ea2eb18e431a8252a2e71a3c485517183962422866c5a3219945be36d86dd023209528b6c90900fa3f8a8b5c4971036178a802c35d200a24528b4c0d701c23bda8b3c91f0eee402c44b516592161aac3475163829a051c77d5161922e0ecc84a8e17053d457e0cb81a70cd9457648481970395456e11886b3121945661158235121e455e35d890aa2ab241404d807b0199454e3b0876f1df13db63c0877d08253e3e48a89030dce379c7c78f6d04de0eb41f551518d821ae44858147034a423a8a7c1490296248a8a6c90b223e079c05081491245452e27186470ccd452648380f9129e03ea8a3c90308de264c234512da25a21fc485514582b6058c19c5143920e016407c51419216069c0f3513f8e4a1cc489ec29f122d44ee7ba8908a273055477d51378abe241a89ac905092e1df4298505387a209848295133914a10bc49051318542245a897c899123d44b680583f9123d44ae0808906a25314ec48251278afa2462892cddf222d448e485911f0c92069c48651219122247a88fc1e512153dc648f886b1ee14476209891e9b37242c6cd8d9903c9446e2cd860ea23308044865117922e099c14f51159e8201648648916a227121c2f151118c6a1b727e7c3d71f9e247a887c25b053d4436490822307e23f7a885c7670eb23be2884c91f102a2242883c7a10f3e441607b8906a207021c03c8ef6a2033b2c76183a321d6248287fc90b0c7a1b1434750fd8186241287dc22304320894490890d114623627b8cf71123d43e649088a30d62239446c50f7921e063412950f585ee0bf448c89150e521c2a879c27b122943c642388431df943be48c87d30f361eb477c50ed83c6242a875c84d109e3bf2810c5b5204143a625284ab1249439e25990e5907a183a871c7290e5a0f12870c90f1202437e31a86d2a1bb3d2c045866ca1b70654316824aa1b3082c86bc21f04a1435615b83c4a1a7242c11a90bea057063c81550d19216243431e9023219f17f435350cd89ea1992865d0950795432641b86350c1d408e48590230d1d431e0df88630cc9431648f885d11e62242861c77f21830bec48a50bf83c2242a7b2c91f11ce3d927b1c91f11d23d8a85ec811100e176c77e860f1dde186285dc9031272008448150b3a16632fa858d0b11a1142e68598cc0a16f42cc66150b5a162342a859ccbb1e2232f2858cd051e2e341a857c90b04460782821c5fd2085428e4858223214542b6111890b0446087c115890d0c7a1a3282fd05f19a542ae82f8cd4a153417c66b50a79a4a0e8c69350a58d561ac4359890b1242428e1f881e0a143247c47a8891213f217442f909d8386242284dcf651241426678a8338a12f382477b5095872e0e3c77d50938d621b6a848c6a51219423e0f4890aa11b) (ReplayFast.packedGroup 6 0x48269048cc8a53b4a7485b529fa53e42e2904d20921654a76657929ca53f32b494f520999564822952d2a5251d4a9e95392a0a5534aa495152b7a56e4ad295cd2b924154aee5e392ba9b07360c9484fc39f864ac27e0cfc125653efe7df92c09f7b3ef4961520da41a2d9c7dd4fb395d23eca7d5cabf1f553cb67968f4c9f3f3e7c7d14f2d9e5a3caa7cfcf9f1f413cb67968d869f3f3e7c5178f9d13ea3e6a7cccf991f2a27328ffd13323fd4df69328914a6f70bd448592d305de3bdc0cd8409223d46d624b849b1e9643f2877cd671ad23f2a8c8d191120945be8b79326a3a3474448f4f5d905a3d728b0c3b722c1462e8c5890ea107420c48f505b8086416a93cc5ad24f1403e80790eea17b175485e4fd39fa6247a7b5c0851ed54b5624b92d4a3af12cc8eb4f0f9e1e46d28c2c4b32309492e103924aa6f347e44845247843e491a8f9d1f31211498624b9260a297452c48450539e2a414a8a2cf15228943368668908a237065488d506da0da243a82cd059121d40fe81f8908a07b40f448f4f578e523d5a9bbcf4b09f54dd67a084b69fe3160c7f84e519d0e39429b9c411123d3e5e7cb89069e733ce4483512d914a44b27c7c1c91211385e70b8f8ea1b3436448750bba1763e029b8cf0b00ed4dbe102890ca6db07fc486536b83f624329b4c44f12414d9e354890ca6cb1b6448753638dae243a9b0c6d5121d3c16782856aa6bf1a84486535d8d4624329adc2a5122d4d6613e8914a6af104448f535591a624829a9c01f12054d46344890aa69f224c48f534d9136247a9a5c6a712194d26348890aa68f1a3c48553458d16242a9a1c66b12114d0633489089f23402c7c8533f9e16136a99ecf110ead4cee3868914a6733c14085533788a2248299ac1fd12194cce22b8920a6631c4c48a532f9e2a1fa2996c0c912094cae0e389089e073c0c0325329849a243a993c253121d4c9620d891ea647105448f53218832247a98fc24b121d4c76128890ea63711bc481531988da240a98bc0fb120d4c560628904a627032c4825311818e2412987c0cd12094c362988904a61714e448253098cce2422983c66512114c1607e8906a60703fc48353018546245a97fcf0f05ad4bf61548916a5f70a9c48b52f981f2241a97bc53712094bd60118902a5e7007448152f18e222452977c70b12294bb63878914a5d71c2448a52c99de64b22974c19d0c9e242a973c90d1cfa39fc35352e58bda417424790fca5c71e7c48c52e1920e0c5c8a452df808a122c48252dd920a022c96dc03701854b6639488569fdf44cc7f7890ca5af204c4048efca5ab2414816848d22aa240a969c09b01463bda7aac91505ee0adc01b8f54a5a3086411192cf921a228c49052cd923e24841f88fe7076a1062965c91f07e249a2964cee32485473681085eaa017402c8e64f779212139c7bb4f079e0e061a963c63d22454b167a084af053d3bfe77f89f6a41b48345c652c3a41a2e3a960d20d17214afe5ee8be0a57b2f745f152bb97ba2f7a95ccc0318094ade6018c06a417482c60952b5a4163052904d2091969481e9038cdaa40b48146805203a4063442900d2011a3147ee8fd8d3ea387470c6a351fda3fa355a959d20d17254ac69068b94a55f2f745f252ad97ba2f9a955cbdd17d14aa66018c08a54f300c60552a598063032951d20b182d4a869058c18a53f482465b529da41232e294dd20719b94a669038cdea52f48146815295a406344a949d2011a354a469068b96a51f482c60d528da3fa356279fcf3f16314a2e8fd8d40a513470c6a44f3b9e762cca943c6350c6e0f12942c6030bf23bf2941c13102723bea940c3c507960ad46e48922a4ff24146fc8ded0191402e1f9900b123d416e01b804720b6240a93ec91f0eee225a93dc3a907563bea93cc6e510661fa293bc45d08b6249293ac043008a1c22939d16904013f3e7e783d5112149c6483831101c203f2937c909038642247e78890a4db242404b8fe2a4d7168c4815269882e247a933c11312321dcc48252658eea2462931c90512123d3c04281d301914986482848d0936240c92fc08321f949762f28e790bc5496e208891ea4b3205c92bc63b0bc54956484866b1cc219928c2c9071e8212bc8c25253890e240a928c49108fe2492927cee31df949360478ef69ee73dcc485524b8432094a924c817103e0f128f9c13523e5491e10c82211242242c43788d6a48b178c2f68807248739f477e52419112178a91fc9090c82137c336523da04217b291dc8650cc948e631f866ca46f3bcc77e52359242108c4864f759eea2422919c75d20c544b6896844311b548c62208921242e468a917ce61212148b67318e67212148ae485864d0a021a32914c59d095a183a913c113244b02140615223a11236cc7f1522181023bda90fc63d0cd948762208921225a485c46b513f8e4a44fc12d8916a43714fc2a08ef8a43311ac4815217844a1b244855215923e0d9c208521392163bf481086510d1d48462d0859b2139483e48b830f22fa3ea6143828f12453ce66fe8e0901fd3e5e6fd8e0301fd3ca66e689229e5f241429a85331e9640e44cd91049e8b17d430b4f37920a15cc298915709d2464a8c0c907230203f4780c0e51ded3d1e0cb81a3121621bc7a1d0210d1d3cce7998a909e773cec79fcf3f1e863cc47a68f2b1b0e))) (q (q (ReplayFast.packedGroup 6 0x399c9a3542192421ec4425918ca83f30dc12e8c38a83b242431f85932685505e7309416a837022c48151b18b7246c2a0cce072601505e72e91dea51746bc9459248a82b2484485890d11464114814864d245a477a8a0cf7b22822432a09c2312281504648391692609503e2738906a81b242c8c98ef90c9a4d22a05c6b122f224341188f78a813096484c5407831e09526d4cf73223e36046d48922a01f0aec807540584ae4bfaa01c77712313f467e88914a803246481493d2a7af02149eb53ff817e12649864deba0f237ac87953fd924245649b453fb92324f4c39193f99d5e3e329fbcb4f250a2d329fac915056e43ca9f9c4dd09de40a448c53f19212242c215819722ba3e2c1f083e322c6423c7bc8d991bf23bda9f7c137090e240a9f6c2491fa94fae5cc91cf17354fa66938f511a494f4e9e98918a7cf2c7c0a78b1ca37309c48dc50298f5a40a29f2d2f727c702bc0558ef69d2b24643908ff71d2a215a89cd06522714f8678690eaa7bf388c77d539b8c2e3d149cd53dd923e21844089120a7b7247c403934f1dce17aa9ecc4a7202218529ebcf4b0122494c98653d59546038c5504e2ba23e38ac84753d3935a3fda887d10f122d4f466d79138a79f16642d690f0a193461486453cd9cfe4d429e5d163217d4f2643791dea777175c9dd8ff4a78f20bc2fe8612a7871b849e153c583323e2a9e1cf4b012246a29e0cf1123e313bc8f853bfa46a3e129dece811df94eee77292eea73b4e7448f53b9a30a245a9dbc34b06a63bea9dac81920054e66670939919c54ece69390eb1a494ec696b9002a1cb12bc87253af9dfa19142fa934aa75b448476c904ca7573d2c0489306a7531b9c90c53998f7a4e629d3cdf9211d4e962439258a747349c4248d24a743098484c539fa12624329cec86b100a4d3a9cdc5fd1df94e663dd8ef8a72f36240078922a72b380477b53939bca3bda9c8c4ff1df14e3e638871518dd4e3662a8c511e56319c6318c7918ea4a3c8598ca7194a3e849488cf3254548d635586b924694e2e20f842927132484358890ca70f389477d53858076240a96fc03d25be240a9c1c07f01263bda9c0c3f724d14c8e1779322a6ff3fdc7568f8c9e5b0be43bc891ea517438c799c2bf12293ed63ce8916a3f7241424b9156a52b30ec6244f1d987631327cfcf9f1e3942ae8558f1ca57b2ec495e52bb97624aea906d20d173d42d659c8b52a5274a4c5ac50b196722d6294ccb1116453ece5888b289f573eac7d94f9f9f3e4a6485890b5252a48069009293a52647ec7da8f33251549e64069278a3431ddc48c4f339e664682925d24b121d3bfe77f8f2c9f4b3bfc7d24f319dfe3cc2958ceff25613e7e77f8f9ea5333bfc94c50b19dfe42c285aceff21694a5677f9294a4033bfc90052939dfe4a4a8fdceff23f53ed677f8fb4a5173bfc94551a19dfe4682799ceff1e653e5636587349f371b2c3774f9d90a212ea6c3c23708053cd645785c89e633cc479a52b19e622aaa7d2cfa525613cb67968aa6a5633cb45564f339e5a3cca946d28d1abd3c966958f24a56b34ac95a5297a52e348a951d2a31a454a7694e92b09f434a746754f4998fe3d22950cc7f25413cae63e92a09f4731646354f4d98ae31aa952cc5918d93c6e78d8c42a5574aac95250a9a1524a9285cd2ab21713eee85490b8a5872ea45df51c397522f026c1cb631b053cee79d8b4a9f633cec5a44fa79f4e3ec279acf3523853cb67968a8ea58335846b24f9993923e62959c9cb1f314a264e49288a417272c9445205a40a348294fd29f24154ac694f8ceca5234a7c6735209a4123392905d20919d13cb67968a769e633cb4798528d9aa24a328fecd4f23f93c966998f24a56b34c47924f279a5e3c9a94bccf7252d4a8e67a9296a53b32a494e4f4999223d22950cc8f1e913f266468fc8a51f322c7e44fc799123f1a859cc871f8d3f166428fc49e3730a478d4f23984e3c8a790cc251e413c7e6118f1e9e3b308478e52a598024a9285ccbff25494a9e5fe92a6a16f2fec95352a997f24aa282fcbf725514ade5fa92b6a5732fcc95b4f9f9f3e4ae2855cbef25713e7e7cf8bf0a5572f6c95550a997b24aaa956cbd72559481e5ea92aca55f2f4c957529b97a24aba95ecbcf25794afe5e692bca5334a6495f52bb97924afa7cfcf9f25754a665e58f9f9f3e2eba858cbb31f3f3e7c5ce50b59f3e2e826c1cb771b053f0e5ba8fc2a4072dcc7e14fc196e23f027decb6f1f813efe5b68fbea52b4a547de520d96d23ef27cfcf9f24194a565b58f9f9f3e2d42900cb551f3f3e7c59b529396763e7e7cf8b20a3f72c947cfcf9f161d3ed67cf8b129f732bc47dc4fb795de3eda945d28b1f693ece5758fb49f3f3e7c7d9528b9f3e2bb27d8cacb1f61470e5648fb09f5f2b1c7d74fad958a3eba8d0d1a11f593eae5608fac9f3f3e7c7d551a195863e7e7cf8aa49e673e7c5544f319e623cca7d2cfa51e653e7e5468f9f14e93bfe77f91a09f9735a47e54f99936e3e62944c9b91f313c9679292889e4f3c9c8e14f259e4a4a2a793cf2723f54a5e94b9292a40b48149005297a52e4a52902d20524054a5e94b90b4a40b4814858529799f64a5a902ccf924094a7694e9298a53f4a7c94d5209a412481a94ed29d21514a7e94f90aaa413482482f529da53a333294fd29f1995) (ReplayFast.packedGroup 6 0x52fe6258c5ea97b1f048c454bb87ba5012a5cd48f296d485e8b494ae9b8f24140898f4100b2422c48188092952178aa56c90f295a371c0ca89050226485c48b948f010a52dc2ce890300b244143cf8918a96f51b43078f918aba441290bc79d123152d64868f8b266a36c40be8fe59fca4a126e3c90f295a5274a2e883d122e20d46e34d87a20a25740814dc79b8e06540c988b9291e361c3cf89189b0f20e4482808502264c148828f4100b2240c2ce94a90c32361c17782f705ea24548b4890d21162024a5a4d87920a044c04291051e820164481859d0c3252a49828dab107220b481d932d21fa35f46c392171242088c10f8f911215361e41c93c7208639f448685e90432087c8d781eb1b0e52ce6fc911ca42f485ca5994b58bd216fc9648ee721f6242aa59d1af1db23b5c88e844d233d361e4868fe31f160f741ed85a1282245a42f49335020646bc02c8d87223952c689591051b4a3fca7c8c90d22b240842f491af223a112c1e682b7056a2454491947525ae20242fa864b21164d9c2a980df2255361e6d885a11206050c25681450c32361c9428f171f2152be8958943260952b6482890f02264c7aa55c3511df53ff62f685e3101e4082883c5ed134a179a782c7b51e0952a6a548904a9470bdc48a549d920a243c089949d263a24244879031121a2414a51885d220e3ff4968890b0b364102883c909121e40c4486885d0b3620b49a190410c8a242c80a93c725a20894111902b294b3b8c773919ea947243c089931ea93b2414042890f02265174a4e885f29465294a0d8919032a51b488354a9891a40b448a94a785ee43f2a52c905121e044c98f54a3920a02144878f5310b2222c42f811329464c740ca8905010a044c416941b2942178c810902d1216074c98754a3920a243c089931ea93b2414487811328ba527498e4ff3861e0c4c77b549d920a02144878113263e0654a4e88cb291e4b44485949f1fe643f4207891928361e7ca3691049fe70654482902d1fe6204440d90152042416c48a4ff39fe65282a4fc8a7113e50c2a4ec90f120a044c98f883d122e06544828085022620e4416949d12164084a5091af1036201c80a89151eaa3fd4a4f54a1920a3fec2f5840f28355276416890525a20864112949d235e206c4039015122a3d547fa92e7293f0bdc9728902a93b088c490822504324b444168839293a21ac9e38ff525ce17aaa4ec22504324b4444e90fb130a493c7fd5437a5a20894a1b524fa5ce493a7f9c5bf1fe55176a47945ca937349495a526ba05a00dc93585e2a9334b4c987549798e20a546375495a5a64cb2a49d2d3215d524648592d3223e0ff477b548f8f4224628b6c19b22d95236451889f1e8e243280ed01d1215522e2a3854b28f952267ac8f192271521e70392faa90b243c0c79326a90751b4a40c05928ff169c481547d9e223be2a3dcf17250549e609d8137273a183a840c83d1082245c15d90809e2b3c5493c547390e644baa2ed45d12321e7ca39547986c64352a3bc905008641bc87e4f0385720104781547580aa015c4915473920a243c0c7890702264c7aa38c8a3119551be67087b719c5506e2ce941b242138c671892faa8db3d04307546b8bd64b2430b54699fea17aaa27d2d11195517648f890528ba2174484944f282e241c3cf8918a8cf0dfc77d539d895a240aa27d45d289e4e72a32c807269d518e821864b2695513e3cf8918a73b2414487891f10ba242442f89070226021498291051ea648447a081eb121a4e74485931f0c66183ca27883d28c3240c02c8916a73b247c42e8909120a02147a9890d25d2044c42c885f25a20894111926303a64d2c49090c32856410c9ce8914a8bf40a4822545d920a5174a2f890f263a044c483879f1231517e48f859b121e40c4a2c890d26864104322890b25a2088c4658921278e201c7b8545d920a2424a2c9417120e1e7c48c545b923e44bc2f588731fe9505e48781131ec15166a2c879f12314f1e41688391df95166482890f123e241c0898085260a44147a0931f0c6651641119159043e242c486944f1206016448b883d278e232c309860f0d3a167c7fa902110e64d1aa27c59d0c1e186441688390bea491485e944ea8b33d0448280850226247c490921728b2242c437912f209a206c8618915265a43f496e8919205a240c80c859d282e144c98d8e6d23bd516648c8921242e247c9688219119620e4a2c90450f7e4132a2cc90d10da21ac83190430a8e4d72a2bc81b1229515690b8920a8a7474c77b5451913e4112a27d021284d5136638829118dd512e37392eaa87f245ca1a943f289325cc898544788be451a7fdc905284e1794481902d1ff53aa6450889f20424d1c9a88e671d523be2a22c91f1242242c437904d225e40643e288071022411444f9212a883510477c544398a2318c63d928f194e3e849518cf3252232948598c7518ee31c46378c5f0522312c77b8c4704ee3112a20d02910da4112a1fc917260244f412b94349b9744c489e8d8f1b96248aa1ec0dd25a550ee77b92d30336447aa1cc19d032e4d7aa1bc19d032e4242a1ac0a1013e3ea496954339a4e49ec692501d8ca64072a18c921043e2432a17c08324d64c1aa16c39907223beaa15c905265a24f49875429920a028c176932ca84f17ac4c885e4a84b3efc5d15423a6a2)) (q (ReplayFast.packedGroup 6 0x4f1c7fa809b29155166a2c8f60ab7f084448280851186247c98f82552b7e54f489055bf920a0214108952f294156f6916930aab7703942a38ef71e22418aadcc6b10db9372e050809f25a6379c6e555b790de49f2a2dd02128b556d64bc9320ab0f066cac355b3931e4bdaac6cff3227956767a0959d2b1a15542a985590a7a50e49868957211d56361089105232a4f5c367934aab3b0c4c7f9959d2b19552e48b90051c6e53242f68915090e552c48155b1922e0c5cad7c2b72b23564448b5053827e414aad6c1d503361074ad5c2eb1ded460e2ce9183242156a661b82631871566609f9098ab430f6c0c7819504224b44ad095892b2a38dc2ce95989c6f245c80294c90bda245424c8487056e240c1e6805904b64d6cab690791c6e04d49c35595a0425652ad3c9150932121c9fa825b120556962f585e5284e1684acf55a380b2240aad0d1ff07ba084496883f707e2562449088a324e749cc486559f92060164ab6559d861e24642be92d32b374f8c8ab5599a306562aacbc6872b2b52247bc558983665622ac9c0a9015a3bdaac8c059221d563e82e89029b0b44146c29304ab1b066c847548b832e243476585f5211650e47a085531b0e52bca458ff2ab1716842cd8f8aab130f6c0da81b123fe41847c5890d11465462ac3c09b223d56160bb890cab07515422391a4ab031aac36e539d9e824414887939ca947247c8d7880929464d5aabfcdef1ded55f687e930f1bde55ee6d08ef6aaf339f430c4e499c922482a04c13906b65022abbd0b5241955d6048909caae7522485f5571922e3bdc7f9828d260155b624b8915090e55b2ab7cd9d223d55b648180912ad155ae6fb9358aad3126424395679206559612d92f2aac73d642f55561a26225cc980555f920a50fca15555d892e2452aadd4550c5a1b742be8918aab30f244bb83caaaaf1dec3b993572aab0d7448a5553908e467aaa8caa30a8e2a82aa7d0451dae40a4aa6d0431cd74d74735934a9cd339a47369090aa9704fca0455498b3a17baaa3cf0d21295516974863d1f15550e7bc940b032e54fea9f890caa83247c482927f05de4472a9fd043269554f67f58918aa77430c87e53c582624f12a9cc839211616649e35537a506388c7bc5499920a17ac2f19021205a526448554cf856e2454a6488091fe954be41c882d2a5e533aa79c819294653caa9ac19d0cb63f8aa99c59d120554c618b8916aa5f5154416924ea94318b448285eb29423fec2d090c3214151568ac9454aa5b0c4418a92d2aa570fd47bc5529826a549e0cc932aaa4b18444d18612aa47247c439934eaa43185c30985a11e824bcaa8fc4ad0b4e183aa8ecead2159519e1e383c90696519aa8dc19f026a3e2aa64d4c90bd5546649083f103323922a8bc2ef262154567f383b52239544e9f091a29c9b393449255119a9a4a32a1dc90b06460c84a1d550f87da4472a82c8112a0943561ae90d4aa1b349c9f08d249f4331546338c79251e4a846538fa1271a4a8c61e8cf31e3e4a4495c8ca5257e42cc5da8c751746318c7df8c4f16ae311c62286ff27ed493e9688219249d542e2cd94caaa1332848068c9ea8bb5174a7789069eab24541ae8f54a7c34f847a8550790ca532aa82c86f10b22272a81cc4712ea3112a80cc3704d630e2a7fd2bb215553f648794fb84464c72a7cc2192639538ea718908a9ef2a8c2a18aa0a84b4ae45ab9425257d53d658f948916395096a128bb4a9e746bc40b925aa9e3338467190fb86460c8477b54c3a13a4d5c2d094c2a49f493c97390fb1dce3bf2a77c79f123153b653880a514e553ae43d9354a9d331c44bd8c6ea9b340a4a73545da8ba243c0c78905121e044c98f5289a51211847cc5189921e063c98f54a59086468a6e3cc370dce30e2a72c80d0dca4cbaa56d35912e641c2a4ecc7118de0a5c1458922a94f241402194a6a8bb5174a4e94ad121e241408994d129ca4c74484859b0c1e3d0430b89050226371c7a58087010601e4481922921ca245c7ba886710ca529448591cb0c7a190431f890d043e0884a6389211e223be44508eb72312539c91b54a58c1e3d049688219044a088c4868921291e4e6c8a494e723ba40a448c4dc7920a044ca6954e5921e241408994d11212166c41e882d1072245c98e94e505ee246448a94cb12164b4410c822504464ebc4048dc70106240c24694a50bd1539ea739186a75f4ebc48654e5907220b4484859b120a044ca728f4b1eea21a4459935724d246bc8e6890b0432089411194d8a9cf3b7c82254e58b36241408990fd205a48f44858919120a044c9968dc703be24541ae911ca9c747348e5863f29b953863e0918ca9bf0fdc88f54dd9006203c77e54db963e3d6458e54d9920a077c8d19315249e40b42f454d7988e09cc62254d5a2d22432a63cff322d24c5aa56c905121e044c04294ad298e166ca68860f29a73d04a478f90a9a3243c0ca931ea99f408448554cda5ba2452a63d4ad120a0214a4e890f0226517441e89170b3620b441c931d263e0654a6382f712322454a658dc71215532e8e690212993265c2f64dc78b3624140898219121a523c3cf8dc72209531e41c882d0b36241499690fd205a531c8d7911d03be48f448554c78b36178aa62d2e71df952b6482890f022652b498e54c3a35e178aa60d2b9194a3c7c8598c3d18ee) (q (ReplayFast.packedGroup 6 0x4b5c7c581cf1dea4702a33c37f123e44cca338efb212a388c49086b9226d44ce1c283530789581e7a581992c0e40ec1c3862d0dba1ac448696090c2e05dc8df913311963fe43318fe2ac133d2c2d0865f1f15581e7a583c5235e0d7c316917f0dba401448186b10cbe546c48651379216247c81d837f075e3bec9908e271d2356247fc55ed921640344828497261a3d2c7469605123e091c124824307e257b48a990e906960d4c77d909506fe0f228a9c90b03323e2c6d78f78a1d30f1c1e28385212957b64828497261a455c72e8e8d2c0a247c121865f123218b48029321036a447c28890629d1b581448f82490486241424b89090c5a166c36e8e8d22ae4c3472e89190e561c7c80290e32076185c74496010a12418a746c9090b36241424b870524ce1dbc3b085e30bde241c4b28e8d09ce44a48e595ed1cee392c33f8e67228243a4485915320163a4474983f1231a228449055edabda44dab02c62d120a44d43be849722ae397448c8f4b0e3e1cac3be881b048e092424b86dd2c0a16848b585ef02d6392c74690e310825802b02d09f113a3ad48315603a0760f129fcce5d27f1580673b860f0c2e393c49255ff9cba246439493f9a7f23fdaafec9050efa4b8a7dccdb72049360e8d7840d224148068ac822326c946863948918a71b20d447890f110b251c2893d0fd205a49628c4d189224e4e327d0d12723123e82a21d1272312510a94fd127253d371e6e391a124013ec67d88d829dff371c77f4fa59b8e3e92949cdc723424a4a7d9d1a11f653cc67988fb8a563371c958529da24e4a7294bd189252d4a668d09298a54746249515205a3124812948d1272521482689392089f3f371c8d08f9eabf7468458a55f9a3422c5a79fcf3f166157de818931caaeb55d448455f5a6861a7430b55f3807e178a8c1d1830b362422af8cdb525e957bea2a9021249e242aaf6ce631d773aec77c55eba35e515498e82550d9a05bc2f155e985f24df2af3c79d12315796974819722f2242c437919323bd578e42f83df123d57868ac89210d721ac448590131219577e71a93deabbb0d7492d4e2792160fd47138f78abb7065430b55d9a8aa43fc9a490911d6a486aaebc211010a4c12aead45504464b4482388e11241574e484885d260d57462fd85f11249573e02c8317220954c67a084af2a624412ae6d00b10de3f9aae5d30d1cba2414ae59327208e418aae5d455264d572648187a90f5a47c498d91a90a7a571e3748e65205157164089244ab8724844379354a8972454246944aa04b38e481255c1a12a55626d5c4f50b4619baa23c83b265d4b8e48284e5090e4c32aa1d1931df221d485653a187c24e82acec90f02264c7a9d0c35527413f8648284871fc1417633f9156aa8b551431e8908ab1f36c477d4fa786be0f12804c31720122462ad5c91f242a0bc4ad54f3d9e963d042ab92f8a81f084c10a940f12113cee103915ca5d3068c974890c9f633cfc7d88b351e762c744b28b1e9e63371c7988abd15763cf47d354e9990253a46415127998a449c48a8cc71e5a2462893ccc524ca331a8c4cd1f2076347279fcf3f23432c2c2d08b0c9b8f27cc6e38915093627c26e3c9f31b8e241402389f09b8f27cc24c89f09e772cbc79d4fa7a5623e9aa0fd41f1b8e2452a2cc8352b7d3b3675c8ef8ab7f084481d95bf1d9a51648d0882d107a523c8c48255263a063c0ca8e372a96174c76e957920423d64a699127123202147a5857d27ae44a491995570a0606cc8475127911e4f5c2be8918a3135154108903b234220f4a47882d28b256fca9794d11c6e552c8c491270db938de48b859d0b22240c96b95af1229552eaa583db1c6d534631694d0a3430844a2c891f2b7e3b3481d882d107a523c46188b9122e468482693ad20164f1c786958f04aa4c740c7819510363fd448a82b72b22240c243905d248a40847ac95791cfe242c85f92c52b3a550c12c8df3209d563ea2c948f234220f448b82112b7e46bc81d94552b1e063ca3c931f078a245415d891925c615f47b586dd1fee534c882860d1d5a0164831890309ba511aac7c83d122e46bc81d881b2a5e245415b83c52b220654ac7554f921a2484aa7919e9f233d047c8505bab22240aa2cc905010a56fc8d7903b042220f4a4794d3122e516448c879f260a44146c2805700b2240c82d818f294e095448a8dab250200c42ef881b101243f4aa0953905ea535282dd4a90b3a416c0ca85ed1dba55e282dd31f04aa18b4a9785eca8b3084441e89172b7e40ec48f9459031e51e440d8914a8b3247c482808529a6230ca4788c9105a3b34a2c8807103640547fa862d21162454abc890d20b643f417682f328221e7c48c555b85ee4472adfc2112b7e20f448b955b031e0654a45890300b20244a4791050f3e2462a9ec4972619522e2439548aaf320b49e38ff52af1556e10895bf263e556c12a55bfab7e24140428211107a523c48b89190f3e4c148828d8500b2240c02b948b031e0654a5495498b3a178aa45c83d122e20e4416890520764c7c12a8dab29160d7c9408031261e0284485862d204252a4aa4548b8c5a54bca5050c385ea0f7496554a1a95216742f455bf9192247c4828085042220b441c883d291e230c45c89172b7e063c0ca945b1216516412094a11eb2448489790c31d3a402c773932d1ef2) (ReplayFast.packedGroup 6 0x21a4433931d264240e480583f1261a248426f88e32052463273ac905247e16d481093c71cea576c8ab86010ada46c29f1c91f10364312899c90912321ca439189172266166c1c2903b120a1dccae99137201a125c9f1835f2c2e0f1c8e8890b2c26204c432932f260e443c8208ea3121a082410f931f124240e44508eb8ac272414484890b247e5154b099307221e4104a0e84f3293e243477e821f22022484471902929d5584e485890510d2217443393212016112cb0989212326238c9f09026a3a3585ca2a8e870446443c490886910ba219447193e123a14f8e48489190e521c8c48b91330b360e1481d95d3120a44dc806849727c6179c8d7881b10260f1c759890b1d0e585c8879455044621a4490932111c6544a759c9090b3624143b98497247e241473a87cf22ad39d62869062a7c7242448c91330b3640ec38f872b120a1dcc89b84971d0a4f8c92185d11d0e242c91f8e7504121f3c8ab89090b363accb034e87a5a2585a921c5e30c2e204c4048ef524853a167428e870c2d4f8eae98919226640ec887913727c65154b0bd32712be4ca2887c7cd11954f8e48489190e3e1cac4828773226e125c9f1910f0f9e137c8ab8eb3264d4f8e484886512322414104895f1cea242c99482231242238caf787cf238e455c7358eb2a267246439189170e521c7c39589050ee6574c4849137201a125c87183c9235e43141af913327c608244af859b200a585c7428e7512164ca4a2a822325a22484471952f289e1f0443293e1230d39d6484859b121a16fc2da85bd0c7a41049e388652042410c453952526be4d2c73a8e4ca7c724644828773226e125c88787cf22ae242426f93271d672464a2a8eb31216088c968892111c6411c8314eb38a1a418a887c905092e4c3481c931eaba7241424b890912321dccb0a8723122e0e1c2cd9009042a44dc80695d31e9613b426f890300b2445c8be95cf22863cbc703910f1f9a24643918917070e24242cd8215092e3accb0b8e7f0cf2242c9f19327032a54a48b588131012448c48f93c727360fdca6a56178bda179c0ca921da35e438a759c8c72685443e391891720120e1c8068059227a09ac887823f21c646bc99d8eb320c5574e3918917070e24143b98909226e125c98693072ba640e43e887c710d222dc21e931d243a4c7c48f8195200a4c82b0ac90509ce15cc9865613a376195c8ef5529832a063c2f156078bc606549935137920a44dc2be8918abd7140c8e955ff84320952b06c9030b3a183a8edc05923aa52e641e8916a26b243431e8feca26f44dc47d8918a7bf0e0c1be93de9d233d048ea4eb9a326455a89bc905226e242475c91c1923e21747504eb99d722414316913712121b74a2a91c104aa3a4489a885d29713a4689b89092382241431686dd092e3ae4a2a82551d223d2c27394b90c5a1b74a2a88c3120e534c8ed54b99212139c4838f4b0b36125c9a1818f0bc653244048e7f278e52e2748c9090b364c3489d95e920ae3a4275cc62d226e242436e859b1d72583448295ff1212166caf5560f84122432af5d05712122414af591cb09ce241c104890d0d561ac4485892107e2583c99055eba0ae241424b8657261a583caf49372abff5154484859b0c5a125c7bb9343120e082448686b10c8a1a5449086171efe20b441c8f592c234b5c2f7560da8aa2424482849710361df48b585ef22ae259433f885d2686227480591409d73241448f885d1d4144de31691370db9582e1c38916a26f4704482849728aa1b3489b960b1d72247c750881b0efa3a948ab934f1cba3ad477c960d1e9653bc12a9611213d58361088795120d3ae6b0591372382241480684971d72455cb0695ff2bd558460b385e2abd71b34a2a84972bd6584448586ab0cfe243410394ef04aa063c2f655eb9e961b348bc86b1121a081ca7795eb2c0e37b448395bf28da44ac8828ddf22d158467a586cd12420fc4af58211048a584448384e709ca4cac48185a1026a4014a9455eba8aa125ca7782552bd6063c8b59320ac230664490945504220914483952906960d4c77d96112a3154a687487a5122d583689b89052382582c75c849722ae3d2ca2a900d2c1a08441228207120e243427384e50d561ac4481890b124254a41f8841d2bfe0d2c1a98e491df658467178e1cac1f1b34802560d920a125c7a586cd28aa53bc12a95eb1d22107440d916b2016059c84f889c9d2357ac9ab54ef9e9653ba75cc9ab123153be2d0865f2139383635586b11c19582eb05821129de241a8e9c51123a64f8ab05c9052bc6582c750c91f10361df4890560ba26e3d2c36694552382241424b89190ee6455cb058ff90f3e3a8475c948f120e464ca5b8e911215582e39495bf29de241a89bc905092e4c344d58918a3833a344d58918ac0f3d2c2738fe29c1b2484965890aa0cb242c70781991ef241948b185e4abdb2434a33c6ab0d62242cb02c3f112413a364828497261a455c72e8e8d27f6245a746c905092e4c348ab95ff1d193a467a592111d225822746c905092e4c348ab8e8d2c0a247c1238249201a18b436e9467078a46bc1af90050bca582433f91792bda2482a33c9050492091cb02891f1d1a125c986900d0c5a1b748ab824320760dfca338e0d121657b4b0389209c1b38347868f4b0cfe1aac486819f2c12185c2f685ef2506))))) (q (q (q (ReplayFast.packedGroup 6 0x49a46ef96129e1f242c490822307e258ccb20911d26420f7474695950bd9545e41a81951082242c490822307e220b441c883d122e22fca8c8dbb2bfa58ccb208905090e1674adf90392b35430e8278e011c913a3649083f103360664b188ef71bd2413aacdc90b12420fc4b198905044640142f6911d26423d64aca95e907ba42bcb18959aabfb2414243859d12160fc411195fd032a063ca949005248a17b48fb90150c323d6448a8f0d095a3de485782b7253a241c0cd909507b6096420e92c51bde3fcaafec905090e435448a877d2bfa241cadf961720723a3496655fd920a57f481c8571265136ee41a88bf1232586c3cf8906abaf241c08995d6aa33240ca8c8905011620d441e89171eaa21044858921044658ecb2083f1107220b46dd8e49209e3804861951707ba099c17a948f1e1d545e482890b25a642fc88f8f590336588477b849b2a2d430e7aa890b07e2088c8d7881b21864a5a6ddc90312163c340cc813525ae56547bc96211b76126c85d5519906a21044858921044620f448b89032c7659041f88839105a54647b683cd078a42540ca8f0d0332565488f90651eaa421480a911d2bd22464b2193e30a22140c83156439232552cb215085922e0f140ca95a512321e7c48350659e1a125c96b90649edb242c49082232c7659041f882b7122a125c7b68f0d03324b5caca96209edb242c49083f1056e24547b682bb044658ecb208e49209e425470083cb032a421499083dd252d421648a8497103645acb1092ef1dd23fd2a8cc8351082242c4908223107a245cb1d964107e220e441691af06ba0d2c48a84972c423d64aca90af03360664a8c904f1df638ec48c8773210a0aec1df92ef2c323ba44838efd2c2e18b492e50859be620f448b884122fa3fcc84256438f3e241a94bd48f121644746f48ef71232366c0cd879f223e241c6ce821122854a7615b835d07993cae7958c79251e329c63a90b3194a4a746398fc519464a7c94b8cef19e5590648583f1031e0d7cb1fd61d079555de95c92b717da4aecb1595769e4f3c9c902ccf1240a34a2b1ecfb72bf5543e1a5950eac770d4c1ed9598a8c7518c48656399bfa37ec886541f922e533c1d0839f1212166c9a191af2c6a17b448a82b721aa064ca0f82f705d624147bb8fd90932241c481959104b601647f9907925ea55a400b8d9f1afe004c6d1909512463864087822926721124990541fab4e24147aa902d120643f4a0f8113120d58de81690fcac6b4b5c73f94c8ab3309a4acc56098b42167484c82691205489e9138904a7c717549f191bb120e0844b0454cfa35e0f2c1e68195031e533ab19c35307b64c82b18c19912420fc4a8c8e01209d58be484859b22824d0ab16c26b1205556e1ae955aac572d3c2ff8b4ca1af081c86b52a3994e4a7494892a2aa6f54dc6235629890e125cb13cf551205589610f9616ac473b9c7fa56218bca268c2f35463a8c63bf2a9bc6ff188940963ad87691df138e609881391c724094a9b561d92160e3cb0e55ff840e57fab0fc909026e55d2b0ed09522c606647bc561b822656faa0fc9090b4e13d49835501aa02507c48152a399e64a8ab0cc79f1231581e80591deaa272484451945ea4bf00d492f4eb3862e10f2813c79f12314f869328771223953ae10495fe9fff24247ff8efcab9744049d74e4d921a24243238e6b2122182472f9308a59b4c349fcd3f922ad56869868e5d22ad4b9e11194849edf1e7c48c53eb97322e6c9f58649121940262ff817d12193ffe7ff8e858c8a4d0a7d3c18f1f4d398e7318e5f2615443e71a91be9cdf242c9a489a726893966471945525a20864823922d20c5584e8be930125fa3d048d486e712053a8ea739237230d582e391960aa7c724148ab899b23753ae675c819527c6241424b8ea3031e166ca64881910121c14b09930d237640e472c8e6f1c96443c88d95db1d0a2464727871f1249443eadf93c7117639fc33756139d72241424b8ea30e0a20240c7859b032a53249f182110cc6584c2dc85b50b7a4f1c72b911b28da576c9218e4f1232241438f910f124a40242828f2eac272414276890327c6196433184df09e6139c7a58eb9092e3a8c3828809102620640c7859b032a5324b09891f200a084489b900d1216433c7b0903922ae2464391872b0e3e245c02c8f6f032e4b9cad0882d221e40241ea83872286445c9b993211bda45a2ad0c91700b2242c40992d71eb239f484795db23a60e2c1899116a5cf063c0ca94c9092e22e49214f6f922e065448f890d2736410c845882d07164f1c7b792e723fe228cad092cca5cf392c973935f1cee3932867d45525a208649d790cf12193ae69f18905042244dc24b931f2c2e40e4933930d22ae137c75c890b25a2572a75cc9190a1a418aae5c905263e40e48ab89192b96088c4718920ac27584c47989189d47166ca945613a7c6241442e881b0efa22741089137092e24642cd9529263e40e4986915709be3ad483151d186be4d5a73acd2d214e4ad2ae9cc470df63112899c90b0c7a4d2272dd1391639395e72b8e5b0c1d4f8e484890512321dcc9f18497226606540c7859b0bc6532440495d3278e39fc4619342aba72424482877327c6125cae9872b0e3e166c0c781952992178c40988091cea242c802916b226e576c9cd92432592243488782090432) (ReplayFast.packedGroup 6 0x43fc98e56b5831e4c7ab4dcef52d364692b59c5cf26915ac6ab48914ad5f02749e456ada61e59b47ec5457806e515cb55c0352d5340b42f156a7920a1d8c28692f69f4347ac7d04ebb9d762432b00c6cd2c0152dea4794b69e7f3cfc5a355f99e7e2d12798cf312bf15a962d78903028216ac48453fb822a241c2bc811b121d40e62bf9039121d565e8059596a98f531c483524fa8aa493a9f8c42927e14eee2ec93baa2a7454c4844e879d0e243aaddc0d92b7554c6a988906aaaf1ddcaab5483ad2a520aa05c6b92815397672e93faa8ff0214a3f5007a00e2422b19d633123d435e86b890ea6d34da448f50dfa1be243a832d065121154d6af19534a78b4f1448455cfab9e241aa51c8072945569e24b95a6a7430e0c9d0559d842e5672a8dd51b12113c0e0c88f02a9770bc4a5d526b808649aa840c835210152a624394a8a82719dca095047a8aa411ab35c08f2cd558ee1c2963a9b07217c6c152e7a5ce243ab0cd6191211585eb0b890e9e773cec484546dad2a51b2a57d4af120d5a8e9a786850bcd5a86213843cad3f473c8df569d902e21bc44e569b921a087c21191bea983228c848529598be318494a8c5c9eef1ac4b3e55fb87e25a627dbd2b11f5a3edcafd890b178a53b494d8eff20be3eac7908fb31eee30fc5ab8c4f1f7e318c5d18c7b176a4a3c95f94c1254550f648586ab28795a6642e905524d14cce99b896b266550f631e943cad275a4c4874fc9989e312c6318c5f18f63f22824c7ab20915a4e31d8fd4a3d754048f58916acbf597c4835287878a4a1cb495697a0aa10d48ff88caad2b18dcb49c195121d5a4682a91ff2d0e59f4202904ca0ab578c82a568f921e15f4b46c90f0d564d92b45c91f10364482b44c79f26095a1e8059686a3cb17a424a91e4ad0f47fc467967cad0b20b47ff5683921e15f47ea56818afa4c32b0ac905092e5852b3fcf4b261559f649091591fbd59ee48786b926c959e63ce8916acef4a1430a55b7ab6e247ab3ac79d122d59ce31b818f1fa959c65cc92e9173559be09c83e704ca426290bc907041a485ab36d0fd1bde4c3ab35c2f507ba4bfa9e5d3cb121559a687e930f1bc237bc7ec502fa87a40bc9a4547f92123d2c041947f260d599e2be8918accb24cc97a5297a52e241ab31d06722d15986805840b2099542642f885d2c314f0e04893c2a52b316ca8192949f9331dc7e48fc72a11597e1069410acbb47fc724565b921659668c99344acaf4cec4d492eeacab4cf437c86f11249594e4818f8925e64d4c0198d89124555be6d2956eaca30834486869b0c2d4f0e48184892785593e8ca9303227a24346f086ab1dee36946ce911eac9b0dfc1c292831df60664b0c564b9e82183ab24c3851df5542673a9509194a4a8a9e1c091120612bc9e153cd921621bc9e693c8a45f397c9174ebba9ce4114821886d1d75591e2be89189e03036478056459f924a8c6528fc7a1663f1ca748c72a7c74f6c9cd5643900e3fd2842c13702764394481506583364caa7b6c137028217aa94bd30312b64412b09c8a71ffd379e6f38ef6a6d321b43b1904c9e1f12bc481559ba3264d42b0cd17112a64caab20ce7f1df94f269e4890a9d774d747358ebaa32b241c1069194abfb2434451934aa31f463c483539f842208349cf54cf920604dc02c803b04b6024497951d3a78e3bf444f88caa1bf23f486f55e9923e57a49ab51d1a3a2247a7eccd9d1ded556eaad891e9dcb3b84772919e9db73b6c7678efcabbb247c17b95dc9eef2cf459f8b3527ce4a62a1ed3471d6a4d22722d2eb1c8a4cc298ac90525a641bc98a4feb9fd61ddc482502791ca51c2a0fcf4100b2183c2d68902ac6b241481693149b034d5c6f69320a17720d445f95bea487125c92194c8a0af20d4adf50dda01607749a24f75920a24643b9857d2599545e05080a30136027c48b8ff3241e016488b92d2aa33242c49082232a3206543169617120e1e7c48c5519aa32545c41a883d108220e441689051212166c485892107e2088c48b8f75235e0d7c1ae83530bc617ac48a849b091a3d64aca89032c5e42bc8a090dd20ae217493482f525a6430c6e08db321753dd648289090b36242c1f88223122e36ecb1793431eea3d648918f4b1b02063c81585ed2c6a507c7aa901512063a0423186189b032414051809b013e360486a83cb078a24541d0839f057253248cc902702c2241c0898ff328ea43f498182f528795466a8b89090b36242c49083f1044620d441e8917108220e44169519200a36ecb1793431eee3f647ba8f592246241c7a584f323a6533c86a8915092e206c2f754cf922e240c02c859b031e40ac2f69635299e569c24c8915076e37bcac8825b1fe6367c97a51d39eee241c484859b24aa40141f88223122e447499095e90176378c8e995fd031e507c81555fda1aa585c48a8497123215f48ab4dbba0ae21749905519832a18b4b0b890711863ddaa8bc90b1242088ca8b95190c5a585c483879f1231546641a88411216248411183f1105a20e441e8917117e54646dd95fd2c66590448284870b3a586448395bf2072566aa8bc8351082242c490822307e220b441c883d122e22fca8c8dbb2bfa58ccb208905090e16740ca9517120e1394787835d06960ed41df8f5d122a4da47f38f79215e37cc700819b03323bdc77d83dd1c76)) (q (ReplayFast.packedGroup 6 0x15dc48086dca98b3ba4a62575b8f3e2462baccf312ea24fac8f5939316562d045ad8fbd174a2edc94d8fa51f5a58f45938b3d16ae3efc5d18bb5257e4aa47908c3f121a2fb49ea92b91dfe3c7c7d58c3d2532314485a8c63241a31ec95d8f4921563c7462f964598ee5912babc90d03424672baad39b114e3fd28cec90d01ae4462a80cf41095e465448b55f9a116266430b4f439e86242aa56d4ad122959c682186fd2ba13ec679f8b651f613cfe7988f3f165659c448595f927ce2cd2b38cf311e7e46cc59553eba7d659c448451eba3d62454a80919d122d5d4eaf590be9e633cc4ba8cae727f62b92ba7c9090b3640faad4c9051df2464c3ae9156a33b4674ad489029b474bd46d18ef6a0e3245412d835123723f4483882b32e9b00bc4914ec19cea4a32a60c90d0d865302756cead1df13b1e4858ec71d9616d4760902ea47324242c99238ae9733848248ce2ae93152c486520587da2482992c3ef2649540e62a8c6718d2316ca818c4ea5234a449048cf324095d169fd97449f373e6c25e5747a7f6499c8ab5745a4ce4b32a18c8a9114250c2ba1c8190c62166c8014f6b8afa1dcc7b554e590ca16c4a72567fabd659fab16c6e72c595d0681d83810c1e12bc48b573f86fa0e0c77d573d8dca240a73dc60f1cf6184a9c9cca1201a327a6cdcd9b2725585648c89052c2a125c4838eb91eea4b349fd91d8ae7751549689044ae734c7c12a862d28aa1b72b9bd00b10de4472b9ad34f21421a04b5285eaae6718b4ac05643905a20e481096212c8617b2b98c6832099588e2f196232c414e969d28902ae5f40347d3559b8c761b7274bc90b10ea3a6c74b959aae5b3b6477385e8ae571ca448a5729a01646bc4439320ae4f241c104810f01a24c5a718ce3122795016179831328095c9676a899527353b56309860f1daa410ab85c5a309c65c2ab91d37b0db94e962ce93a4ae435a5431a931ea03f3d04256901f22095c7e62590b318ca31d2860d1af11164d5a888c6b1222153e6a7c890ea4cb4994860571d8c6a1b72b8dc40503be4cb2b8bd48f0aba4c0a92fd25f120950964868beb2c565092b80d7011209550e111954312155b064858ec92d813b0648690431d8254fab8cc90f123e492c993890b043e5c6449050bda17a176cb8b5385a70a559aa01c11328062412b8cc8e92b6d5c5e7408618ae2b24644749400ae271ddc890553ba7f614ac482902d2a755c46485908f12d643b29a9c90b1ef2458c89c85ea9f033e0449a93529ddf183c77786189d833b049b35473923e201ca39570fa91e575a7ecce031be63f62b86d12f0d0217aa9f6d3fb2d2a4fb2b85c6470cdd5c2636e93652d2a09529f2d04d20164f92b5ec90b229e3de4876822d015a248ab57d2d32d5e5af2b83c91f10de23ac82651598462456448586c912414f96485911f25a64f92b82d5970d02242ab81c59b28ad5c0601a90fca83f01644818f412a72507c8218612adff044c7c35547a35e4054aa383ccadfb5a942cd8f8aabc30904b4a95e11f095bee3af87650ec646ac48a56f9a7f6090c9b256f79242418c43687ad23195a0648287772d015bd61c289170f3a2462b2bd65712294b3e1f88197259d5bce3168f849e6716748724eafa2ae4c3475791f0a01b403479956f1923e0d9c88e56ef920a010c9884df1a12a39246f89336addb20d446556eb9212065c9bc9221a4da4882b74c77b1231558626e84df299e242271fc9171c6638fcab056e7a1d242544be83caadcb20cc30b56e3a0aa4c1a9cacdf127295b66089931eadb75b6c49056c7920a464c97b56dbaa7e211c8d156e191f63f52747ce8f12495b7e9b78e3d2231578e62e950318b536666cc890ca07318d4b2556cba326242caf59163211d39668c98e5912154dee9bd88c32d96241c81c891727f6217448f86610cb6578c43296df2c965b84487931f2d9e063cb6d96c7235e40141ae8905122a021424694af220a5b1448156c7920e247c99093571b02402c8ca890d2d8e5b6484856dbac96178c2f691af1dba36049cd96daadc319849fd96cb11864decb6f8919120e592c2be8905010a523c88256dfa7f65a54316931eac63241c04282f52cbd4deeb6589070422243c316937aab2b243476496dd914e54fa9bdd6cb120e2194108890f118640e448b93fb10ba1984af18617238a4dec482891913423e14af096dca6f7243c2be8918adbb241c48f96dd235e0d7c1a9835d0bd6178c8e689151eb24984485840926f65654a059630adbb241c042891f26424d5c6c0946705ea485c48656dba32a2432b6cd6d7295e4c5c0408ff2adaf241c06c80e51fe63bdc6f29104adab0bdc48c96d38afa24128cac907232a3fcc1898081242d5b46a7991ccad9f4fec36796cda8aa4c72b65c99f1231391648a8e452d964cc2b58c5e3276a5ac2b65c6f32ba15b2686896c7914e228cb029022a0731e7448c4d9991461ac484856c59bfe2414b5596c51bbe43f2926d4a90bc54606b2f91812982243273ec6191cfa41d2b1ac905205a58d49268d9921f94936482902d2c6a43f46fc924ca7f74fec81c8904ad8b2414b5596acad8749fc1779268ad8321cc8115127a24e242a9c4c42108564e22893c51523bd4e969d29126ad7f3bc482256bd9dee4b4c05393c8ad77084cb5a56b99c0a4c02b5bc489122954c62569530a1ff) (q (ReplayFast.packedGroup 6 0x3fdc8a18eb9122a096cad792fb1c62395c1c28e071b1e3cd4b0b90f72236576c7279375097a3e543998f092e9a248c178802f1b453cd61ae859b1216245c31695b90dba475430b890d0d7a393c8b4937529aa0bc425c83f526ae569c79a8efb2d2e455c2f185ed1e1a36e47258edd0b8d5a469058f4b09be13cc27397a3122e13b44818059121624644d994b712be4fec2cd892107e25a44b0b969522364014990911d29aa5a5ca478f3d221a419c7165691921624841f8862d23c21b74bcd9321223a5f3ca6a88cb20c6523cb488f112fd552de2cd94b7124240a43c88ef9291e4a5c48688a328e22194b9596172d2a576c9cd8879231a4b24815ced720555cae2be862d2b7152de2cd94b72c2e4c747b0969504124014486979b2cc757d446554b78b3615f431691e10dba5f9412294b6afcf5f9cbdc920aafd738b48a157e7a41613b4bd1891709ce13cc26f8f4b2fce246447d857d1216240c02c97eb0c6a20d4b8e835f2cc65f8ca338dbb26424474be788cb0d2e5a44bbb9049270a5cac7fb4e2d9c0655bc77b5663921a0824b3157eb9232242c7d3835f2f3240a482489212a3244341f8969726415f9e48c88fb0afa482c48584ed12065e8c48b805909ce13cc26f8f4b2fce18d4b8e835f2fd6257cb3197e328ce36ec99094d52ee6384c716948f25f1598e48c88fb06be15f4486948f2286598c81487911df23c443ae91691fee4034394891500765fa2b31c92107e25eecbd594d52ee6598abf5d20b09da240cbd1891700b2139c7a597eb048a523c88257eb923223ec81d920b2fce18d41af857d2e3a242c27689032f46245c02c84e71e9653ac48697e328ce4c84a6a948f1c265a5c7169302a9ab4c846f1911cafcf40ec48c88fb0afa242cbd1891709da240c27984df06fe25f41c2818f06be458c1e391d50b3618b436e97e512be044cbf389210f223be4788875d2c2a245401d97e92b72523ca6a8f3cafd3245413382f121e55f9e1af890b07e25eecb0e962eafcb53ac12a890d0422519c6dd92c2ae9b245412d9695200a4fd40c9818d2e995f86bf0890eab5f56bc48b57e38afa56e2bf0c57d21c15f2e64189171c1e525ca1997caadc35b8448757df921e239484957dd837e4d0abedd1692285482e48789190afa23ec3168fd4af33246480682b71fee1dcc48a4fbf9f624ac47d697511e622d04bc992032f1e2eec85c8f1b18aa4a9477f8fab1f662cf494c90b11f7e5e645da92bf25723c7cbcb8c51254631a46388c6f2f8e0a2c855920b2576371c90657d99f022452afcd0432bf156e647795b8afaf4be41f8910d1fb2447abe9d7d3121538967129078afab0fdc175911cafa75ba428d973723bd5dfe48a82eb2efe4472be8c92111c6544abe7d6e90eee44726ded36d1b7a4462be6d79916ca3efabe1c90d22d25f0abe5d2a325695f2675a8ef8a5670e0c490973f07f63922905c90324164acc008801512455f1e78e8c6523d65f1663d8f492c895f0e9398dbd26d95d2655097b52e9251f2793ccf31e4d5f06ba48ef8a84b50944854db99b6e36e48df53b1a7622452760cec123915efe82f8fa12f7b3c84bc65761922a316c8f49760adc315f4b7057bb90ba247c1f88dbaaf73063cb0b57b78c5a5ec2bdacaa31e022a82bb0cc632ec15ece458869b1f095ec648788f52cce3f52a1ec90b287a16a4820543d921650f4355863d2b295e960bd97a4ac7b3efcbcc55119cea544273cceff1f553a162c98e84a87b242ca1e90410c7a39e477e890b0d5658f2bd7ca710a2229cabd6ce031c1259f2bd5c3f122395ea672483ed1df55e9e78f9796af4b05d449151e18c5a4782bd1c79d12315e8643286572f3636ec485900b0b7e48f428c9344af3f097c97f579da04240babcdc3f11b753e067c08902a587185c34a93429f6f478c2cd880f10064e6ab1ec90b232622048ef5553924254fc43c9552a52b40842f754259df2464ca12551d8446242c77c91932a39509643e91dea267179c28c9132a7d74faca1251eba3d64a52ba8d7512c794e4e9f5975123d64e4c7db4f2ba7263caaabbd3eb2aed3e869f593931f41510e9c994429b8f5d446e35293aea24a4a7d5d7511f553c768f58f1c9f3f4facba88f9e9e3747ac78d520da7d648327d8cfb127d64b0a8e1d3eb1f62470abccd3eb17455e5e8f58c3caf2b4e4c6514f3f9e7e2d7a798cf3116595e4e79f8b60af234fac5d2578fa7d62e9abc6d1eb187d5e2e8f58c40af134e4c6525787a726329abc2cf3116555e0e623870318895e069cb8f809d5b04cc09e8efaa11b0bc484654bfaba652fa992c2eb264956d6ada9268ae932a8c9ea97489d7b3af4756508d84be4232716c92112160fc47f38fdf1c5a3f649e5577f9bea3f42bbed695296d5dee6d88db3237d5de618b9142aeef5a9409b9342aeeb2434727854926bd5dce8ff883511953d5e4818261027a4bcaa00c919120640a4a008ff7122e3d5c7ed825b2e3f0bc46d153bfa77e243a8c4c5ad0b323bf2951d39318aa31446348c79251e3d249519189194a578cb8f52fda5fa44c4bb8c2b528e95dbe8b193a6aedb065c48480851f155dae09c9006aed35a2c3b8891ea44348847f15767a2b64d82bb2c1971e9d4e9e9d38f78a2131dc48845763923233bca3796449cb7396c58f57619896317cb22d3932c895d7eb0e8fe6aebb) (ReplayFast.packedGroup 6 0x585490597e728aa13b448197a3122e016427384f309be3d2c10a896d0476084448688a3291e4c0c2cd89192052539ca8e95f11fda5092af8d51d26862194867551d8cae19149e39470a66f5f9c905821f121a088c485863d2c2a515427689032f46245c02c84e709e6137c7a593371232523c882914327f6044c11f8fed2a3a40bcad497990b363ae42e78915200a096c01f95692be243a299bd7e72416087c4868223121618f4b0a945509e6084448c8791205e5d3c43295952bdd51f62a5947d1e0158564d98918afcf5f9c905890f22b64d942be8918afcf243c47d8918a417482c7a584e72f46245c276890300b25f9c26f961512321ddc478885d266e0c5cae793fb2d0e245440b889d26fe0e1c89f5337a4165e8c48b84ed12060164b0a933711e224643bb885d102e227448b84ed120613cc26f8f4b106a5d0c2cd863111962454b5885e32be647fc75e948f20c6096c29292f51fee21b46da900d227e24847188e152f514cde99b920b1e96139cbd1891709da240c02c97e709be58548f689190eee23c442e9773106a232ca479063220a450c78893fb021e045c6c99687122a45d4b0b94cf270a0624b5297772bea2434b4f91691c7e0bc48388eaca66f482c7a584e72f46245c276890300b25f9c26f961523da24643bb88f110ba4cdc7ca83172ef220d431a971d2d0e24548468fdb102e166c44e91e31d2a5c7c9bf849108fe243489f91350d5e5744b724fdb9232240c02c8f4b06be533c01d93852d4a4b0c48691691e223f6c7c6568792322054394937f11393e567a584e72f4613b448197e7266e482c26f961512321ddc478885d1f2a205c44e937f122e016448c8729122a096c80688f10eee217440b889d20164cdc31d86dd2dda166c831948f2d6217ac78888752d0e450c89f8e311c2a242c7169139297658ba7cad20b1e96139cbd1891709da240c02c97e709be58548f689190eee23c442e9063291e441440b8eb9113a24548058875299e4e140ad962ead3f5a7c48651ed91e2243cb4993378afa2462b0ad7e7241613b448197a3122e139c7a597b7123223ccb0a83172b9e0e1cad78eb9122958569058f4b09ce5e8c48b84ed12060164bf384df2f6e2464479877710ba58547e6859b2c2e5a540c9818d200a45ac48a825b056e523c88291432b5e38c497d810f20760ecc1c288cb2bb647fc8318ef5266e3c44a38886d121a22748b4881105e2569c922561589da240cbd189171e96139c02c97e709be482c48c88f310ba58542be91e10b3618b48f686dd122a0adca47910522863e5446590630c2e3c4434d8ef5121a45a417897e92b4e5714af95615a41623d47a584ed2f465f9cbdb8903122e01641af818f04aa044ca019615122a096c01d938528f20adc7ab907d02660dfc9c383c69b27240c02c8d911b2603746c480d51dee099cb329652afcf482c42e84ed12065e8c48b805909ce13cc26f8f4b2fce503c104895f04222434a1e859b2e9e242cbf296172d2a45ac48a891911e652dc81d948f2b5d5f961088209121a2174ba7890b12be091447a91e12cce18b436e97e50d625462a1ec209121a08444af885d1206245c02c818f2c2e23d448c90630f2250f49cb94b72e565462bf3d20b2f6f5edc48756919c0e3bda905d20b09da240cbd1891700b2139c7a59691062e0854bf391049b9f05d46e75135a26a3c5c9cd51359206096c1c683811df63edc01f95f12ad15c7e7a584ed12065e8c48b8317122a423427382151232450c26f91691e22418a6e7d0711df55f9e48b831712060e1cad7891511823ae2b48d6912fce482c27689032f46245c02c84e709e6137c7a58dcf27f6257c0898919291e450c75c891504b60adc97d8e0706ba1e4477c95a91e22569c01f971e9d73044c75c84972e89479e9ad8dd123cd373ebf3920b09da240cbd1891700b2139c2798f4b291e4a5c9819105121a084431e974f10ca373c45186c32a7e44d443d85bf23261a4a6e7d7e72416523c6e7969112423d2c27384ed12065e8c48b8059220a084494b890d2e9e166c8869695200a5e8481d882d2b5e541c48a57a1ad2a2194aed939b238e5e82886c919272f585c12a862d0afa0824ac0890c9b9f5a44bf3920b031e585c12a8209121a24642be862d2b014cde6c7892112065ea499b8dcf12464e5c01792f4ad2326cc48c52ff85e24bfabf3d7e70b362464905890b09da240cbd1891700b2139c27984df1e965a44ba1883511ee18c448a825b221a40a43c88ef91e221d74a47904927f6257c0898ff722864034397913f1c625d0c48a88f7106a245c1de83851e6a585a824c83511ee52da886c91704b6246447b890b00b224841f895b520aa5a5c465910d291e418c91990491e2243dc9fd895f1fee450c806913f1c5a38c470994d5297646bc1a8934326a606a477d50f7a52e441448682112be95a4648c920b2f4613b448184f309be26ccb48903b2a3240a487b93fb0226523c91995af1fee3ae448a4f95a3c24ec69f69602a1ef482cb489519105a40ec7a584ed2f465f9c2cd89171206139c85d90f72c2e4c74b4a8209121a523c46195af1d0a4ec287bc91900b215f431695b9121a523c94b56919e9613b4bd1920b12162464bf389b30b36240c48b805909ce13cc26f94b727f6257c0878113022e5a4481487912f323be4788875d291e)))) (q (q (ReplayFast.packedGroup 6 0x3b248e2882d114e3b54a1c87910f9e5c5cadd854704ce3a9c81692f2aec3536cbb050d3920a242c48190d3006a45d4969576192062d9459a96232ec240b47ca5705835604fcb828f6ca2ab247c4818905299a02449bd81b72e061e7482691552cda245c80580591fe65d8c97996692605533648292650ee2533287bd69125f53cd648c84dd24655d4e8c99752a093417488357a1a5d24f22886c1972b2d4e5e41a8f870c1e3e46a478f90a96f459c7bc57e5a7a6523cad74f218f3a24626e9c9051ba63c82a1ecf412e2d594e487862d1f0959962f185ed1dba55e26c4c62d28494e1e31696fea0fb206c3b8889c9eaf56bc4815765aeca2422ab5cdfd1c12575a8e0c90f0c765f7a94ccfab1e3e4a64bcb90b518a24702920cfeb2a764902793d1af205a3c9c9895359a6b255aaae2d1b91df54d66a5780d726b1379e81680370bda16744815359920a245483782b726264d649fa8df71bcd4a562469294aad7245448282b7280a485c176956b2625509e2f594270bca5a94481902d00b2559abb2c20d2ec958be0ec81729f1b1d6c83151fd8c1e1674a67879d122d5d8e7cb9762a1a74c3c0b090d2aec73ce47ef5565806e5592703c09b207620f448b8ff3056e507c981913d2602095c70392d29c07380c7ef8e091bfa4c12701cdfb1c064c12bc6c7cf26c5561eac3890a9e430bbca4a5749aaa25d22a7bcbeb2f0a2d04bc9890d2c562d6c7e1978f1776481c85b8f232f1653dcba88b27167a2d5c7e09791176e4a6c82f8f212f1a31546338fb11f763c6c7d1891928de33bc9f58f1f2f2e3144be38c63215631ec95d8f492ec6483462f90b518964a64a6b91fd1f553cf6a478f3cadcb533c48a50719212228c7fc94d320e2427289ac75d23e15c7ea268ef69fb7245c641949d25455f2e7af9216a867320c9509433256a245ca7897ca9f2b4bcc1338f689f5b3eb4ba84ead8e524b647709209a662264c977529fa89a4a8aa05d40b1c6a458a877c1392506458c1fd8f78a9ef3e94a7b4f2b9e5631cc73a8fc5251a5e5487791c9253e3574a379208a0e35a94307547b82fa51eabbbd2e922f257f28bac26725e5364e48f88f52dda20d4a478f911cf6184c77a8fd2a3834704be35761922a2facbc28b412f262434b158b5b1f865e3c5dd9207216e3c8cbc58fa51f5a5d445938b3d16ae3f04bc88bb72536417c790978d2a063ec47dd8f1b18b63e8c9f58f1f2f2e3144be38c63215631ec95d8f49241a42d494c8fab1dfe2a8c55085490a8a5d82bb9c921245e517a72fc90d1242397c6cc5443921a228c42c953eaf975f2ca218efaa3fb5ed477f4f279bee52b2904d2091e4e47f2a24c28d289139e673c9298a3db4ae459e92bf16ae58f45da4ebd88ca118c97551c1a38242aabdfd44d2f7d52feb2294bf1df155eeabd9272abe74fec0899364ad63245497796b126614426884891ead63264cb1692f2ad0f0824a085425a91e592c94b4dd192424d568149354aa3b2414a15809b28ed44ce48f87711036448285fd0bf12d243b2991c3f7264541de2718902aaa73fac89053559242461c9aa88a110fa3be2a55c90f042a4c7aaeac905006a545c9875401920a00c4050930e9c634414a08941f12193676a158d9d28ed44fe8bc91cf26855f76a3a892301b64522905c3a5074e51d2bb8d033079a062cbb850ad85de0bd48b45513920a5c0401a82f52d59397e72f95129d8f245402193f4acbb40cc3ce89169b6b0e841cf9474aa87228c3e19044a6ff1e7c48c4f69a9e23c2cba55369a5ae4a528e0d20d2575432eb9f90caafcf5e5c78f93eb167a2c9ca07d75129ef3eb47d78abd29ee3bfa99bcfab2531585640492610bc55256a4a8904af473d2c27397a3122e13b448180592c2a4cdca0789192fce247c18b910528060e1c42e95af122a23cc40d9120a66f5f9c48f885d09e6137c99b91c112424da477c879112314706a4797e7123e217499b8f4b09ce5e8c48b84ed12060164b0a84df09e6470448c8777209a3da48b3910527f6044c9bf879120c6550c9b48eb51e5e1c1c48a825b2b5e00fc81d83852ace4bd44658db52cb9470648f885d12060824108890d12321ddc9d691c1122a523cad7903b11964f74b095337afce247c4798918ac2b5f9cbdb891eafcf13b426f84f309ce5e8cbf39615266e3b1c85689211e96245c4818059123240a490597dd27f6044c75c891504b6523c3c890632466450c7fb900d227e38c497d8e0728023cbcad495d512155006481825b007e55a497a94011c2a36d4a5557dd89da139cbd18ec71e96245c4818059291e4412856d7e724163d2c27397a3122e13b448180591d8e585427984df043e2434111890b0c7a24642cd948f0f224414aa1919327f6044c75c90ad2b52245480595b52ad24154bee4ec7a66e585490597e728aa13b448197a3122e016427384f309be3d2c10a896d0476243441a8ec71242228ca38865710ca523c848955320ee4c0a763d3372fce20d4905896d121a0844b0a945509e6088c485863d0c62166cba78ec70c2e21948e38f432bde5374805913306be36ea99bc4df266e24842798f4b09ce5e8c48b84ed12060164bf3951d123240a4b0a920b291e44148a193fb021e045c11f8eb92f32245412d835d25f60f1c6c78dd11b92248c01792f51afe41e2af8d3fb0afa4c7aa8ed3371242) (ReplayFast.packedGroup 6 0x954c1bd77d306b463ca995833923e41fc7ea9105231e507c48193ad100e1674c18d53b0bc560be48f96e10eee415c89093ad11962044baa582daea2247c48493fb270e3e1c9f696f92b7224141089403124260b482a88592422230c9f1582daed21e748b39121122a245c8a991af056e43a2ba8c91f121624244868197041a5d447a98f27921208340cb891f2ed21e7448a89173056416483f9429295e4654b7e80592c963c9c481582b921208340cb90572dfa1e7c6c45751923e242c4869013121208340cb938727da3e1c48294031ea63f8c7c58d832d161e74b2e91671c32245448b8f73056e3ee4b019697237d5e4682a909d2d4a24841f885e3240741548d7888b26413f0e48a900d2e8937a6482907f2fbe3e14a579105124237fc1898ff3212a4b4c1fe93fd1bd24cb2aa9c91f102e554abc9d7931f853cfe79f9202af1f5e4c9014f319e622d0a7d9cf3116815e16bc28b409f573eac7d94fc39f865e3a901d2032f1d3f067e097909f7b3ef4bc84faf9f5e5d42a11c9071e024c12b27d15b2c9d3aee75d8920abb357644865133934244ca9e5c79f28495f76bee8906a14f429c48257cbaf96241a97ed2fd122d5c26b84931ca97b26bca5e540b8d72502a886c219221949069fd9240ac9b59344845589835a5622a90d74d2a416076480981cb003600448250efa1de242abbfd77f123d5d160899744a443488448450bd8baa42f2b7bc8f32ded37c66f88920a22323b4888563185de58c29f8c96f27e160a6c14890eb04b60944825595a43e2422c02c8ef30095feebfd8904a9d353a448457edafda2422a66c77729994b8625692e0a337466c48457d5afaa247abdcd7b9121d5eaebd5891e9d0b3a144845779aef2241aba3c1132e8d54062569500ae77088cb9d56c19d865b02b79d6f3121d3b167629594ad6b5ad4487550591be54129ffd3fb27fd431eb5290c6a37746ec48258158626605285fd0bf12153c0e0888f02a9cb20c4a7255b5ab6a247a999d3331241430682a90c0a80b021ca0256f9a2b65be2b5dd6bb121d543ea87891ea74304fc9d0516da2da2422a4bcc6f292e50d49e55019af163f1aa22c92112161ae448f944526c221bcb83912f20321744a1158298d563e12bb6d76d1211609e3558f84a8a746ec986876b2bd5535e3588f84af2f0e4c77d4f1fa5424ae478f979718a25f1c63190ab18f6591495d8c5f241a312c6e394d72512514ab4ec7772d3960963bb930cb047203ca445821920a46ec986876b2325570e633950318b93cae2bb8fd4a14f46ec33f85ecaf0f46bc1af9256a51f3ad48315789921245e47a750b398ea42ccbc48c79251e5e1c8538d2d1e555afe490886f2d7e570ac0fc30f122d405e4908501232640a480b4f43a5d2075c7a1546590d65192a06c63129153a5e74b940caf174a3cbc34f239e465e2a9e6c8a1113e4f32be2cc5f2f89607631a9804a5134a24481581ba95e245ac0cd4972545605e8c78902a37746ec4ce9128a97b248444f94bcb00b15f4c02552b9216458ca958efab02b025ca5d54e19242228ca705647ac8e60127ebc90b121a08244848f3b26f2065c098813901ce3f5cc07581381ce5b7a9e6d193279a3bf273ccb6527d655dc9ea8e78b023338467187b90f662492c07d6df1df55ebe5388a732f5e140c77c580d8f3a2462c05c4a30bf61842c04d0552e4a4e6c48196a52ae9601e9fd811325ed601635c86dcb0074fec2be931ca8f7205c88957fd8c2e24340cb82192ffa51ec8df4e8b8f6a1ec44928e891d15600623e939126155f0655095512f815ffe04881372fd93a7e99b90b49c8f463c48b57f792062464bfb8ff70f62249423e930b1c8e13fc90c8e9f20515ff69cd890d0432065cbca57fb8ada141497b57f792321ed42b68ff6af2b185c9cd9794a0234044bfb57f9890a2492bfbc4a30c215fd631a97e2a9bf028ca6f5385920601649c257f39212166c98357f183da517298acdd5120a010ca8e80792629502e09c813122f2242c8ad8e39237e577ca0554e98262067c7c54f49a7f615dca14965ea5434a847a494e918f14a7e48b8c83253d51de48c87b10e3e3fda6ebce6b1cd2181498d54bf921a036c0bc936ea7334e64a5f52e19e8212bc97089169bab24146ea8dd7010e51dabf7c9190a1a140483157ed841a466a948ca710a2a29cabb7c90b237e49cc719976eaf2b4a148df5069a0d2243a7e2c09b27113f1e78e91eb18ca31dc6398fc71f8a5e24bca9290afd73d04a47855d252d36e6b5295310c1d4f3e9e789029b47243c2be90e09e07015c7815389921a083c8ad8ef7271249caba6c613132a185a9c8c50927213e56856912a9e4f247c3ce89172f622414042907f1f0e3e148fb859d122a455448680d701c241bc79395012cca40b487e4f27922a241448f94291216590c793970ca2ab247c8fb89150b3a20e4bd88905010a41fc7c38fd520da242ca14942b0f9645528bac5fd1fa54f9688c80e127c95c5e3c787971df147163ff880b2ec346249cd50d38b323d12756cead1229455648f91f727c64f6c7038914ae0b247c48189192d06243c106890d20da3e1ca66881b2d163e14356915b1faa160483f8cef183a5c143ce8916ae0b242c482891f12062164a66934f2e0a542442d9155175a2af4a768a8b178a0834486809112420164bb190d32ec2)) (q (ReplayFast.packedGroup 6 0x54ca6f3c21f04a94d66a47879d1fe2245a701c909121a0834316891f2b2e1b746f48e03122a206cb9a4e03ab2e18b44848de90dba2434c178921041a247c3ce8917056e380c9a791af21d2067c7a94e0391061a04a1395a5120960be4908909041a18b448f95972ed251cc3ce904d2242245448b900b10ea46bc408982f27da5784c1a85770afa24140428e0326b240b46f396430b9a5df29acc905010a08349ac5835a7da1e7448b862d1bd23f54adf879f2efa523cc1a582f8f3a245c15b91af0c5a242487496031e1a232c8318efd291e3bd430b86132e9a5a942ea8f41120602447f895652b4137a604293d71209404e84a90131df549f6acb890924fa18b483695812cce08449fd8905010a37a4c17527dab2e2434484820d032e247c316927d120a02149c38f531e4d49f6316820d032e247c2be877727ae1b743418f5324f9565e3169596af2f50b4491839b2f2d42a63169596a7f34fe4b405013869a0f1aacbc90b1212565c7a58953010a025c0488905120615f42438f6b27ae5a04a2989152dd2247c1ae93572f9e5f540d983db07e22484bf1890d22d22434485859d202617b484796df2271565e4849597042242a48ad96f2a9e33bdca78929ea86706640cd9432a15342a448495970422389cba894571c0e1ac4b795633988e3114a9b86f50e02507cae893031e024d72703c9091216381c7af890512420fc4ac3963329761e7448b56339212242c49083f12b0e49a4b1991551d1a3bdc9958f791b5e430aa5dcff320fe4934bb18ef7297659ac48a826723ee240a926c059283e240c403859d249942a64849597042242a48ad96f2a1532424acb821116ca389c106975128ae381c3ce8c83122e06b485486b12de542a660e8bc5175a58ac79f8bbb240e2fac85b8f231f6242a478d8b351516242c48294ed1f4a24247af83dd2f6a3bfc7d78fb316b63ef45db929b20be5ef462a92a507b6356c7e5892123920fc4ac38f79292253c4861944d1c1e054c72d8b27167a4facbd38cef254639d49468d4d081e41fc7fd9763100e507aacbd4571c4e242448597512b2e415c838892120a2088c82d92112ef9416e82a905aab2f515c48497511216389c7038f5f120a565c82a95351fc645b4c1d915b24c6074c9b182f5261e15dc77b902d2f2246043ce981eb077242c4848e071ebe2414c1d879d122d565ea2b89092ea2242c7138e071ebe24143ce89172b2e60ec8ad96f2b0773e14485916d1fe62424a3386b11faa15dc7f8983b120652ec8aa91f71229565e3ce8917183a515c48497511216389c7038f5f120a0f74acb8d4d30725c6c8ad955b26c6245462d856f0b0215dcbe594af1e0238c4a3888a31b3220b441c935d1d02523c3e587cf20864b5c8c78e451206264ca5094c525dd38c65d68b651c4e58ac59a975128ae381c545890b120a53b47d289091ebe0f74bda8eff1f5e3ecc5ad8fbd176e1e7448b85772f962fac6ad8fcb124247249468e75178a3cfc5dd920725364a9c7918fb121523c6c7d1905f2f7a540c9508abd2f6a320c48b948f0f3238c47b48cef2a6e4e4ac1cc90b2ea2389ca2b8e070f3a245c48483dd2b2e353460e8bc5175a2d94b158f3f1776481c59a8a8b120a53b47d28f5f2f6a3bfc7d78fb316b63ef45db929b254e3c8c1ed8c831f6242a478d8d5b1f96416c41c94f5164e2cf45ab963d176a4afc95497bd18aa4a94c1c93630aee2af4be594af266e39e45f58f01216a5e9c9068c51257631a48558f1d23d63194c1d88a31b324d7474087c31d4633bc1f890b32b0e5c7ac1dc90b12420fc4ac38e031ded60e648483dd07b6519c358958722a6430c77b505b9212232cac494d32dfa183aacbc407081e41fcb7997df292a5eb4a574e07921215f4bf196e10dba5464108973928aa519c8a9982b20aa4844bbe54579c4e5d449fd939f120a044c7ea515585ea0f74934539fa7f6242448597e32dc25be436e95190422519c8a9982b20aa480c7f1909d2422178ca459005092e240c20e8915027e0bc4746582b8f3a232c48b91ff0d36392430b8353070a0f6cb044e279212242cba8890d032e08347f183dd0f3a245c713982b0f3e5f2ac15c90d30565b82713d3fb1c4e24140898fd49c4f24244859751121a065c1068fe30f3a245c1ee8f8b1c325bf4b70900520264fb48198e27273e455481d960321aa4034b82c915092e5d128aac90d202641544659697248649ccbea8914a73f101c8b59153122a60b677d837f21a95d464858d5b1f96242448f8d4b2ea260b4c1788591bd208449cf905920fe5bcc49091c9120a456c9468e7522aa240ca6697052d4a06ac09f93e328ae4f6c987966d1c0e2454a64881b2b2e4d3ab82c909305e37a4108905922aa4e7c3ce9705122d455648f8fd510b245542ce9240ae0b2414108891f12060164a669565122a206c9a7900b2e095596ab28902a483247c92093e29bd3247c42c905512124274b529833120a37a482b98090c2e4f8c76492450ef258da6f4d055213a242448f88592d4a60cc4828f4f1b6645b47ea924127b64f8cafc908b22aa245c7a08903027e37a2c19c91f2dc21ddc82b93e2b05f2424bb4879d122a245c15b982f120a50a4a15809b1fe660cc10896512076455482d565184225bcc7ea88cb0f96594445393ad1fe960ce484879d122e60cc82b944f0f3e) (q (ReplayFast.packedGroup 6 0x5a5470c904d2242459c6c18811223e44342f684872b4e240c6f18def2fb53a86487820d120a5174a0b81f12bad5fc648f879d122e1e643c8948f121e2424106877723265fc475090552a664c7c089915723f6121c48a8903056e56bc12d803f23e60e141bf8efb069a38948195533918641543c8879923261ddc3ce8917291e0834b4a818d032654cc089810f300e455c8fd94ef1ea6427c24389150c1e067c48182b71e7a56bc12d803f027e036c1dd837f2b8a41e2a99c8c30f3a245c3cf948f041a463ca9993ca9d431e443cc9193123e1ddc3ce89170f3e523c4878909041a41348908ea12b6e21d48d789151242418c15b821f282e5b1c8ab84dd1206016412d803f231e450cb93956925f64bd483d811701b604d46bf8dcd21d2063449157f1923e1ddcbf85469a04251a2730c59d20bb121c7ba905d0bd939be10f91592f41548e48f88072a453d5648f881110b24482bf8d3fb123e243c484820d2d9e3d8486b94f91242242c437904d1ea65e84bf84ed1a762243c484890d041a3b44b4a924b263e4c9c48593fb0226087c8ac89211eaa241448587990f22464c8ab96c70b9e39bc9a88e6110fa418a768c9092762243c486820d1da249f4482921927a2242c0cb82191fc6600c2078d8307ba101c88f879d0f32245caf595a722ad4f4693e89051da22424486820d291e1e7c3c8879d0f32464448b919323f6455c48a848706ba605448195a722860bac8b45219a4fa241476889092762243c486820d2432242c0cb821920c23f8cb7e980307b60f74a47879f0f3a1e649e88916a7830a24980558f921a0fdcac753d19216241448693d1080a447c6f795eb22d2455c8a19252a7a32414802890b121a4474ad383f722ae17b48b495eb2dbe4f448475219a4fa24147688909121a0834a47879f0f221e743cc8917232646448ab91fb090e2454481835d302a0adc90c51918f3a245c3cc87910f3e523c4828909041a4fecc0194d31bb64c148c780e103d6240c7f196fd090e0f748c893c11ded3abe48284871d5d49f676889092762243c486820d282e086410f91591216248493e886f2a0a5c3cb5f97a1113a201c3ce8799122e405c9e69629279214f49238e6120515e86490890b10de216c7a990172f415afe490890b10de147c9a890210f865afab87c90f282e0834a2e81f10f3e5c3a93ed3b1121e2434484820d24fa42b4af38e27122d49f69d8890f121a2424a0b927d043e24840898ed1041a49741ee87910f3e3ed4a47879d0f325a1c48b8e591e2258a48c7853d20c613744814fb59212243410693b1121e505c10c890b24fa087c490852d1f6a5cdc8d790052c46562c78c819f276d3ed648693b124fa147c48789092c361e7ca0b8219041a044c8ac91df25d2562ca12527d921249f4a0b4ed192124ec4487890d041a3cb43e58ed1120a1ddc3b99557122a0f6c1ee835d223a3d54485819704324184bea958f87ea45a4b6f958f26dd3d564828773122a0d74484955707ba1ddc796890d041a523c3cf87910f3a1efc91989172b4e5e64c1084dd12064866bbf97da9da3243c4849417043e248410c890b22b23cb493e87730ed61d7429485230a5e24541ae87912e6e3be480d91df26a239b444f85bf20423fd42f18ed124323d547da527d921e044c484820d28ba07c43cf948f26094ec648493b124fa37a404296d29ff718b482c527da76249f448f959712122434106862d1ff6545436e86b91242380c482983527da1e7448b982f0a1a14048315835923e3fec3168909041a54547ea98352e715d4648b830f0205380e3168909041a54547ea9387306a379aa8ad3fb0afa15dc48290ad295e1e7448b4ffb8c5a247cacb8909041a3fec7ea86dd22b21ae44909515306a1e74b9c8917270e60bc286850120c5497648f9357242240127fdc62d123e24249fd857d0aee4cb487e8905205a530c82a83db07ba1e7448b94af242e3f6493f9541235e3fec2f1925d0b7e5bf42cf91d3033e07ac82753b1ab2e49f480e862d1e5a247c484890d041a1f2c7ea86dd22b21ae449095150ee6555c48a83db07ba0d743ce911d122e0fbc15b93b12d2e1e7cbe1921727da5b9a9d8c909276242ea713c1130f3e52baa8acfd5123e24241068905244e044cb0d902d2e72530c1ee96970f3e523ca8a927f28214076796891f12123d2c0488097010a02044818905090e15f47b5876b304244a448a8f1306ba3bdc88e8f27a0160fbc49086b9202d591e486936d1be245a29bec4dd30413cb6796937ca4fb2434484927d0eee241431693872c8e1f2c7ea56478c5a1ddc48280850ee224543bc961b25ba240c2ce92291b1149f6acb890d24fa591c35c862d1e4e1b727bac905090e4c348ab84ef202d591e316892124fa565c48696471e4f24242be8905010a08342be89050aee4fec3ce8917295e42b487e902d2c863c9ca125137892e44dc7ba5647ab2e242410698350f3a245c7ea821f121237a410682552dfe2414c17850d0a02418ac17c90522ae47ec243891512060d7415b951b21d149f6acb8909121a083493e862d305e21bc8358f632e0e591c35c881b10b6241448a8113010a50ac3c88f53203a4ba48938ef8b05f18b4484890d041a60bc82a8e271faa37a47018249242256fc9e54e27921a60bc3168909041a4fec2be8905010a230c9e58f27a6b2) (ReplayFast.packedGroup 6 0x484c7fe94dd090e4cbc4818263007e0f0c8795191ad4a243cb4a982d121224341069191022653e486b8f6122b25a748cf8487092e240cc16890d07865bbcbbf94bea33f45644908ffd293e210ca47879f233e58c4b9b4deb922a245c486820d1bd641e48b48d7f1b16068477b8ff325f63ea47028dc326d9362eb6f936f1df6370c6c591b8abff24247b093fb22ae56842869062ad3b5a744905191921e5a54c168909121a08341e183bd031a064c8c8959129f257fc7b05591ad4a043c3ce89172d96121c24b95a712062454175803f2dde564412d8ff320f24bd49ad800d00263ca2b65c5e310aa4b32affd82d12122434106821f22b208fc49095ff090e125c48196ef297e5dfcb4ed7a12d395bbe02c879d122d52fe484820d1f721e7c89555ffa2ae56849d8c50d20c546468c8890c9f73242410680e103d645a41ee9220b05b2424486820d305a02144828fb92be24ec448f877727ad604e4868909032e083410c98132bfd4ec648493b1297e242c486820d2dde04e41ed915caddf4ec41af8909121a0834c168085120a3ee4a5f890b2be2492c04889030102025c7a596ef0ed65f3c1fb848722d23bdc78996cb0432456c3169360ad9724340cb89052dbe5b2c8dd56ef92122434106982d010a24147dc95f10122240c7a58487261952fe7dc8909305a243410694bf123e502e4848085120a1ddcaf88de8a97f3ee4484982d010a2414486820d2be252fc6f48909010a24143bb901c9e4f3c4c7938ef6a97f24249d8982d010a02444818fb9121a08344878fcd043e456449089052be20d7c7a594bf1e5a1dacb9b9017090e46eaa5fc905090e4c327dcc909305a021448293b1031e3fea8cbc90b123e0fdc8cb911cabcb055c79d582da7622424486820d305a242cbf68131027257943ce89171f72241478194bf123e502c7968feb0ee2043448a83632dde51e4b2e8ec701420a743cf8d90a81752fc9d8890d305a242c484820d26f241543ce89171f72241478197ed027204c4bff8197281646bc1b1834f02b24d3470b8efb20160dfc7bc90bf045e08b405080a301363fcc97e828905264662a05c90d305a242caf28fb9120a50b49d88909041a492c3ce89172fda04c409c96e72cba2484a0596f2a85b242408995fea97f24349d8982d1216242410693792bca492cbf6813902620d7c71194bf2cba2484a05942d2d7a4fec9b24fb9921a60b448589092bca492c7dc862d2d055af63cf948f0f3a245c4858197041a485c6c29297260a0fdc02b80d12d793ee69d8982d1216242448695e5041a4de482a97ed0272065c10c94bf123e1ddc6c191672cba3dcc7dc910f22c552fe4868909121657fc0878117043204e40988197041a0d7c1ee952b2cba3cec1c894bf229d57969d8890d305a242c0b397ec9bc724344848197041a43f4b368de322d25404a5a86189e77242cac78f78a66b25c499a582db05a3cec48f93b11212243410694e92bca523c3cf879d1d42245c6ce87cb1fd6500c3b89365122a1ae41b182b721d224826cec905270e1e7c484879d122e247c10694af01c2367448a968b1186427cb52862d2795379e484820d0226379aaf2c909041a247c3bb95f12e321e443ce87992326245caf289212f6e2424106821f04aa044c76855e5923e5c1caf28f52ae33247c484820d121e492cb0b8e6f2e3160b679d891f27622424486820d2d2a063c487968320fe4fb43ce8917295e03846ce8915123e24249f68feb121a08340b3881b21413cee9d8890d1e762414c16890f2ed618b4b7f4d91a85a5e5c6c897dcaed724241068905251260b4bb594e906be523c3cf879d1b0a4a5cb189305122e015c99690fd01a240cc6be9796a513242409c83db200d5dae487890512120834a7496952dfe3e148ac86b9291e1e7cb18930521fa05948038f8b07b6485cb3dc1f91be1485e1ee879d242e245ac16c18f12120834482811304aa0874a74835f291e1e7c3ce8d85252e58c4aeb891700ae489c0f5903300623e3c1ed97969e772424486820d276253a41af8f3b121e15f4b39982d0f221e743cc89172dca59ec4908e232ed65b9ac16c90f0afa59cc484835f2aae388c487857d2cf62482711c3db212a59727fdcffb121d3cee484890d041a4ec4a74835f031e1e443ce8799122e40cc79d87732aae5f3c48a83db1c4660b279dc909031e0834af896e502265ce2bf8d30d22ae13bc3c89192adcb464cb639157131e125cb724ed1a3f6455c48a8487299d4ec6484890d041a4f545f68b352762243c60f8ed11e96024404b808501022414bf8890b032e086492594f93006039c07880f301de5b7c88c936f157a33bc5e28bad16ca4ac47d68fb32f1e2eec90390b71e4624144818487304a353448f8fb11f763c6c484890b151234b46ad8fcb0f221e743cc97af122e3bfc7d58b3d16ba3ef45db929b20be5ef462a92a51e7657ac98587730eba555c3df9233122a31741ed8ce32f324a241ae97d518ce396c9498dc72f9e3bdcb1e920d07e238145da92bd25824c0478f928d0766526a79dc9171216086448481971c56423c88f8db707ee3bec77b83db070a381479d8e1b22615fc64848ed1010a24140488903090e3d2c8dd850d0a02418a768d3b1121e2424486820d1da2247ca47879f0f3a245c75087772fe2242c0cb821924963e2c7a98fe32b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ca479273223246fc48b82eb01b638fc6e74fb99212243410694a52be23ee4b4e93d70eee4072b4ed82d1f7218eca528909121a0834b4e97952dc2546e0898254af2b5e54b4e982d1f7218eca528909106a243410695f12a363f8c84e92e9032e5a948b7860f0c2e1ad435b8e4f24a2555cb2cce950f221e642e997292cb1546eb4e8909121a0834bca84871206546cc168fb9106a0f6c1ee981d0f3e1e74b4b948f122e450c6f89168af2b60b47dc94a51212243410695f12f2a415484e96a524ae5e1c92c90c11e5a3a92bcad82d1f7218ecb708909121a5e540cf8fb9294a5a741069137122a60b431d95f1303a5bb43cf879d291e1e443cc91ff122e60848c995a9302a455c26e8f2d0eee240ca61914307b607dcb2357959f725a74484890d041a60b431d88351f163f8cb5292571006203cb4b9794ad3b60b47dc94a51212243410695f122b6566a7dcd4a51212243410695f1121e4c7c0898fb91e96024448184870f2260827dcd82d0c62242448694a52496243c106931f0226585c7dc81eb034260b410f91592d3a20d4af88ded213a1e7ca4f8487092e240c48a835d2d9644743ce82eb122e3fcc8a1549f843e24843c892e922b2527cc10859f0b2243c4a5e92cd10ae46bcbe954bd90aa52f4b118f429bdb242448694a52496243c106931f0226585c7dc81eb034260b410f91592d3a57c4b5281b1293e121c24b8903122a56d43ce89170f3e450c7f98ded24b93ee6c168631121a60b4484820d294a57c44879617263e044c7c596a51fc6527c24b8915090e240c01f951b1c32087c92591592d3a086c08781170f3e4014b6597cf223a1e7417589171f720adc02c825b25f2564497a90791fe60dfc00995c4ad971014ad3879d122d527e2f18ffd235e527cbe796caa94b60b448689092d2a529448581971b8a02440428903120a36c448f881728f65c4cb5295089b6324246e28085120a02444818487012e3d2c48694a51216065cb4a820d1b6215f4b4094532ece38ae88f83f722d25b7c715936e9b6360b441a8909121a0834a52890b305a3714487821929f24fec07880ef1e96021448280911206121cc12819701ce5b7c88c936f1b6245741ed8cef01e62af460f8081012e5a546ad87910f3a1e64bd78bed178a2eb459a890d27aa4ac47d68fb31216396c5938b3d16ba5e4c5dd9207216e3c8c7d88fbb1e362a2477f933721623f045db929b20be5ef462a92a51a9a08644828903090e24240cb820d1f962d942ce963d176a4afc95c97a7272a3dcc88f91392bd659dc2f4539598aa31446348c83122e0fc41fa83f7272a24849608efb1dee33849d1928d1b7e05dc94f944d1f322d3c7928c791f3e40626d8c9090102025c486890b032e08340dd8db11c42384470a8e1b1b023bdc702879d22613886485958f1df63cec71093209c572414485930d28a63cb43b98e2b211e24546db8efb06b20f6c9ab4dc5921a2424a52890b032e5a54c16820d1f163f8cb5290551b8a247c40b9713120a5a2492c9121205a3cb49139396ae275c4c48f5677921a46bc401880f232e5f3c8b4930b26de3cf4b3b4dc59212243410694a51216065c7c596a5305a371441a9695272e09246c4576784325d9a6e2c909121a0834a52890b032e3f8c1ee8f8b1c325a94b4a982d121e5a24a7c8219022e563c79d911f1b8a1e7cc118487092e240c48a803f291e1e7448b825b2286036c8b48da905d637dc1599086b047178cc119106a94b2424a528091120602144828f4b090e46ec286850120c55296484890d305a52944829689242320d48c854a5a94a247cc1688172d2a2424486820d0eee44849a79055242217ac34091250afa566a892c909294a247c486820d305a205c3bb9121213e5a54a068903027e4154908916b122a178c01f8f531eca24847fd821f033e435c08b810f0f3a245c02c825b25ea0f0c1e083bd2b4e44946f554a5a94a2434aff9689120a5a54c168909041a391a8c8c20d270e4642723d397270e391aa52c909121a57fcb44824920ae5292b44c90512120834487945d02263d840f8948f2d1157feb4a96e12bfe24241249057121a529610691919b12391e3cf859d291e1e7472389029d4b206448a890920aa43047f18d8129e60bc40d08ef7261a455c7898ea5232536263cf8d88abff60b41e0890f121257fc7b0811327f624341069191213a0f6c82a8f8b033e4ba48309695305a529479687732f9e2454b2d84870a42240c86e803f0b7e174c2e583c32b4e3f4487989171c52098c77d94471e3251a2b2dd7cf0eba1dac3b98f2d305a402cb4a83c30f2260848f8965b120616fc7e88e291df63c647fa8ffca94b24243ce8917294a121cacf54a5a2ae56842869062abff2424486820d2322243c11f8f8b03d61e7ca479304a3235a54b5290052d4a243cb4a982d121a24248c883db027e240ca3d9113090e4d5c99094f31ffa3cb4aff949f843e4564a4f94a512414646b52890f2d2a60b4484890d041a464479687770ee65f3c9ab900b20aa06c41ee901b2a1e121c481951b07862434bbf8fd122d238a4c07550fad4a3ff42f18f1920163cb4429950f1242227c3df918caa1f2434a8783ef1df645a46d8936e9e6b26743c88f353041406e3b989150eba1dac79696950432087c8ac823f202e415c3c8935120363be42da85bf293e) (ReplayFast.packedGroup 6 0xdfcad754a58c1e08449148487291e1e648c9937d220a407c7a591baab5357249e9537da7f6044c9be95a8a85b20e441690212a955a262bb9362a2533d2c986582db05a20d44849129121660b4486820d2d122414a1680852eda5a9431a96ff27955a2648696892252242c484820d305a52947eb9379123e02147a596812ffe121c4815379923e1ddc484890d032e4de48cd8f532d4a5f84b4b91210c6a202cbfe4fd7ad122424a52890d2252242cbff8903305a08347eb863b1212025caf2857d121a242cbff8903032e0834bb3981322ba0f6ca5b58139212242c4868197026204e4a9598132fc157962be8909121a242cbff8903032e0834b4a97672bca45741ed94b7921a5a5cba691bf02ee52da7ebc909121624340cb94e926f241541ed97e12d2e18d4a2791bf2e9a52de0be952aad132424a529129121624340cb820d121e53e492582192d12247c3bb94b71e96025cc038fd72a12459c88f87992bd53f5e48f8777121a2424106890b043252dc7a59807012e065c0dd81571fae423c8b3885b2bd552de48f89091216065c8cd8f5302ae52dab44c909121a242c925890f041a53e408993fb04325ffc48181972d123d2c04b80e72dbe57948ae83db22c6423c2439452abcb242c4868197041a04e4af256899216243448782191212492c0cb820d26f2466c1ed83dd2bc944a6c168835121a24248948905010a5a24c16863b121a2424a529129120a0214b44982d279e3d8c48f8909120a083486f86dd2dfe45640c782549ec74f3c48f890d121252948948905010a5a241068f6327f63fac85096a527954f3e4868909294a44a448280852d1208349e789051faa1b74b7f9159031e09529e7c7cb1ec660b4a5291291212241404293fb294e2434b448577041a4a24a7493cf1f0a456435c8ef120aa401c7c796a52cf240e4a57967b23293bc648a92d90aee4fecb76942526b23bc44818ead23114f3e4868909294a44a448280852d1260b47b193fb294e245496c820d031e379c490857727f650949ac93cea25360b441a9129305a18ec8948df50eee247c48494a51e5a1dcc48a836726ae0f741ed96f11ec660b4486820d0eee247c3b9891506ce2674486981d2fc21b743ce969712421f248ac891707de063c42b97c307460adcb2397a91c660f3a894c909121a0834a52890f1bea1ddc48f8f2d0ee624541b3935707ba44a40428113008652cc8b4879f0f3a606a894d4a5121237d43b98915133a1e7448b94cf0eba1dac3c8919323e2121c8944df5b05a37d431a8909121a0834a528df52d2a38ac82a9211121e587c98f89030226121cbf84df5b05a20d4c168df51c564154a5292111ec6607449097e1121224341068f65010a3cd48034f6592121b7435b86b5121a0834b0f89031eca52147a58f6b25ee24542868f26a90b2424106961f12064274b52860f094612a474a89249ecb141c23e91569beb3d8ca52982d12122434106890f1bea3d94490821f290937d6a529211121a38ac6fa890f20aa24241069735010a044cbb28e6f1ec15cd642d8885121e242410697352496585c8ac821f1cde405c7a592f6ae6b063c4874df5a94a1e7448b890f121224341068e2b20aa587c4818df5010a044cb9a4df59c564154a52835f2642402c4849211121e2434106961f120637d4b0b9159043e3dd26fad4a5031e243a715d82d1c5618ec71594a512123d8c8909211305a243441a835f0dba1e743c8879922b2245c8c98df523223b42715d4a512122434106890f0f3a245c715808502263d8498f81670f3e3ee2715d4a5121248443ce89170f221e648c98ed0a4235294484890d041a15f4487818f2be13d8ea5285df1ec53c9e3c8879d0f32418c48b95612d8d3cd6b528909041a5bfcbbe8de69beb24247b58085012e3d2c2be94a5305a243410696ed0f3a1e443cc91ff122e6084b6392df0eee57a46fa81b324e550b64848905010a5a22a56c79d122d37d679697cf1bea52b2a59c2ef2966033a7b1d1af294a60b448488170bc2247c7b1942d1e6a3d2c04b8085010237a4c1091bb120a1dac79397ce9e6b60b441a942d121224348c88909294a60b47b18819122a1784482879d122e533c79a9210a85b3d8ca528909305a178441a942d1e9602143c89820a85b243cc168819122a529448689090f3a245ca67973502262434a52982d0f3a245c4848819122a533cb448f630bc23cd4908d30d2b4213bc3c895a8ae6b2424106931f1ec2059c9148fb89ec760b440c8915102e247ca52890927f63d8cb6a857d23553d8e9fd94a512122434106890f031e4c7a7dccf8b03d652ba992d325123d5296c168909121a0834a528fb9123e205c7b197351216065c9088905285a18ec486820d010a391a908c91f121257c43bb97131bd23d4ab9ac90d12120834a528fb9305a247c40b8f630c765cd4482808524215cd648f89092be21ddc6f497350db93d8e48f8909041a243c9259617263e087ca01890b1ec62482830d1af102e4d5a7dcc909121a3ee4482982d010a5a2441a91909f735294c168909121a0834af88fb91216065c925863b2ece41847a58091012e02149eb89030eee121ca298e2aa0c32434c168909294a3ee4485924b0c760834af89767032e41847f196a51c320f7479d8daf30464e5c2438497106a362448189152d2e445430b879d022e)) (q (ReplayFast.packedGroup 6 0x5e149038b5b0f3e1e443cc92ab1f7a2af4bd797491e362edc7d28eff25363eb47d59337254e2cf485890b51e4658f49068bb525764afc95b92a92f4e5ef46288c5518d24a94931924b2c2e43545f582232a5e245485592c12f8e4ad49468d4d10364874ad25263983e5ffc5e28bad305a58ac5b28f3f1776481c59a9071105a20e4a6d978516b63ef45db929b254e3c8c7d892ab1e362424487951911461e7c55e905702262a2448287910f325ebc7d28fad07ba5d2477f8fab167a4cdc858963d176a4afc95497bd18aa4a9485a920d25764adcbd3946f07b6543441e8917106a043c08b93fb2076084411f818d24c6242c1f8823f2d2a24241ee83db022624149fd82112ea64a74aae9746aea7242484a83b522a65f3c6f4574782262414484929d122a5d1cba29753201a3d641e691af2b49498e48b8d2d12120f741ed8cef120a356c7e592c124c63f6c95a928d1a9a103420787772b4e4b34ad093d7201a5bdc8a98f5107993f6e62a8c5118d2242c7ed97c7253e564c855911f032e2faa931cc83122e0f741ed890b080e0fd46a6928d256a4fa47ed929f03320544ac9908ea0e3242448782112ffe242cc169071120a51740898f611ebe53f4490947120aa498c8b682f51dee1e7cab553e9a7d23becc0c92b4a0e3242448782112ffe242c838924b1d0e585c98f95f12fad44d68dd913522ad5f5ebff890b04462484089945512120844a2787911ff21e6472c97d71fc60754aab9157300e125cbb98915110a56d2bebc9092aae37a2838d6951212243c10897ff121660b483893fb022608fcbeb9589230655d48b892cf12055626487811327f660b4bff89090422242c82a83dd1ff251c43ce8921122e0fc4ac48f4b036603bc88f956d28a5562648589092b123e2abebd82d2d2a242410897ff2d4a51b4beb982d2d4a185c2fd860f12125ffc48590052aae37a47f1819b291e1e7c3ce879925f2245c96789031cae125cad3891505d60bc412d82b721ed395e96695a1261a395c9bb93751f3a13f2967c6170bfa3d14a45848725ae40542f689152b6a3b74967939b1d9e232abebc90b20aa0f740dd81b12d2e51c43cf948f2fae2482838d82d0f22242448782111ec253f449090710f323d2c04880851cb2494abffd7ff0c5a5aca7dfd6d506ba4d5ab59d7ff2d2a24244878211263e585cb59883524393f0e1e495591f85487681d8113120a5a5441e952f1346245c86a8915092e5d1490e85e6ad67243c48497ff2d2a084498f8113120a46dc5448cef021e045cb0b8c1f23662cd4c168b650c621e449a4890301225acc7c5909d03de0f6c5f5879d0f3e1e6448b8c83157a464c02c8fbf2ada3704ba397d8ad67242448797ff2d2a084498f982d0f224d2448180910c622d940898905236e2a24677961728aa043c08b93fb183e46cc59a8135027e523c3cf879d0f322af448b8c832326450c0f98beb1f7e3f8caab92e903ae5acc8ab4fbf975a5e14c16962b16b63ef45db8fa51f5a2c9c59e8b572c7a2ed4957905f2f7a5e3c5dd92ad216e3c8c6ad8fcb121241541ee944f28e25d245e189212392089c7b496e71f7e1034a8857ffb05a2424bff86ab0dba15f448280851f0a4fec82b82112486534c3074e37ad8a4b5c48a52438b3a4d6448157ff9212243c10897ff263e490c41e8e36a693044c482848727f64d242779820a487243c48482112ffe4c7c089890527f61e4492196232aea42744818f4b090e6082b11d243305a1e44487890904225ffc98f8113120a585ca2a93fb20aa3fe4a27879d0f32229c48b91932692240c04880592a8a55b48ef91572c46402c7a9534982262414243937ca48760b43c8890f12120844bff931f02262414b0b810f022e4fecb52860f1e8a185c7a085fb0be217f4a528903012204d409f9243269253747fe8903120a125c48a803f092224240488fe31e824014aab879d1d2a245c8d6825b2b4e605415b97fb25ea0bac2ac8da71dee3fcca4392f8a693240c48290052aae4d2424b8915007e523c3ce89172b5e096c81982b706fe4bec97a90791b923bec6c691b8a69324148ab95a10a1a418a921c9030c2e17f42fd8f450c1e1e44a2a90551ff251c43cf944f0f3a1e64921869d1242245c8c9891504b64d248108f8129ba3ff499784911f263e6c9ba4f81a00a5b9abffc909121e5ffc41e90571c6f044c482810f022e245c81d8909042220d441c882d2042552cad296a50b3a16448c192d71c6e240c1ed891501ea03c412d929d056e3e2c7c08f8926b637046c69796afff5ffc484890f04223f5c482945d010a5a5c84e4fd78f2224241088fd72aea460c481946d29493f5e3c889090f32464c7eb8f4b01220214929d25323753f5ec16879112121e648c9879d122e3fe4453948f0f3e08447c59545306e044c7eb859d0b3e240c81080592b4a4374ab68f2f1ea746bcbe74fd79ff20f6c3c8946d2486529448a89031f0237047eb5837a91e60dabffc909121e0844b5297ff120a0214089977cafff5a94484890f0f2251b4a528903026a04fc484890f305a1e44a3694a5120602443078211200a3f5caab8fe32ffe4fec089948f0f3e1e743cc92f9122e464c6d291fb1e5e2454ad39815056e096c17590f6afff2424487821129a53f5e048821120aa3fe4b4b94710f3a523cbbe92431242245c11f89152f52) (ReplayFast.packedGroup 6 0x4aa6487818f2949426e48494a5121e08440c7931ea94b60b4a52909b27f64aa47c3968d0c76565a954c90921364fec954891f294a500c6f48113120a0844c16862d2b0242a440b883527c65c4a84dd09b2552247ca52982d121218b4b798ffb20da3f5483f86af0d5a2414acb8581010a205c41a87911c8e0834b28905510b2216c92096a50b221674b0c890325d253349a7948f0f3a22d43e7891710ae016476f90832aca4c0c8218ed5108a24549af97750a8e24942418ea6a22f247c40b934f0b3a240c42c88350c5a523c3ce88b50f9e245c42b805907860ef476f9303222e410cadd935e9c8f18b47fd8905010a391a84dc9092136241482b808504224aa448f94a5305a5d54acb8d931e5a53349d24d93923e205c3168d9327c7428442c96a527c55d56a52862d1212415c10892a9305a56043e595231eaa5d54c0488caa1374aa448f8777294a15f44848211305a18b4ac09597106a426cb9c540d921e088cb0b54a5b05a529441a87910c624aa448f8817121e2424a0693fb0226500cc068905269e448448b885910b656949f185cb22ae5684be4540da94a20d4484890f04225034482945d010a5a5c98f91832ef95036a528631305a20d4954891f102e242448782110eee5034b89890320aa216404893e32d4a4272a52c90f2552247ca5293fb0226500c809879d291e241481d88c31bba41348ab95a1251d404ec16890f1212404c48594a527f64aa448f9403022624149eb821121365c64b0b945525a2088ca27892110b254d4a32953ea137247cb4a909b20aa21648c193e2a1375a5448f971311964eb44089754a02752949fd89092552247c4879403022624149eb982d2a463d54a4787910f3a1e648c99349122e455c8fd89032086377448a805904b640ec4be838506fe00fcab69521026a5a542ed901321355296484890f04224aa448f982d291e1e7c3ce8917231e240ca52890b263e56fc7b09695289e1674c1b8859010a60cc4824ec19d822482a52d48f0f3e24243ce8917121e08448c789030f2256fc98f96950b3a592cc1b8085294a2412954d2a92ffe565c31d939f20b22414b7f982d2ffe4aa49cf9597121218ec82c8905010a550c8e0974922b6381aba4d7ff2552565c9cf863b1f09550e48589090c7660b482c8f5f106a550c482808507ba3fe4b4b974922b61a6c7bb95251c5a50f2ba4c63b1f095836a4794d3231e58329cfd39f12120844ba492a92ffe565c31d982d121620d48c186170c1e3d142fd85f10bfa3d04a6e9071124241441f8822327f6044c482916f226e495c357869b122a494446595b5111a3a52838c2112e561e7c482948f010a044c882539fa0aa2424108974925525ffcacb863b305a242c41a96ed289e546c12a890527f61b7434d974d120602449cf5749ae924aa4bff95970c7660b4484907120b2241404291c12bc24fb47035543a016519c1f893652a86248273cc3c1264141c6bff92a92b2e20d4ba4863b305a242410882492306576c3078f450bfa5374a698091010a240ca458904ae934aa4bff9597121620d4c16905528e224841f89697077257847f352a9921e5ffc48589092552585c743924b2e9241c482b8113120a4fec81d982d106a20f4a97891721aa245424b97732e525882954cb350f3e2af448789092ffe242c838905702262a2448287910f325ebc7d28fad1f6622e4a47883d122e08fcb4a974919de4fec81d8211183e2f14c168d5b175a3ec45b2962b107220b48c195192f1e2d6ca6d8bbb2aae3ef45939207176e2cf4955929b16ae3c6c953963d1e462ed495f92a91cf25ef4bd38c55254a3774bf3967f25d2065c83e83532b324f5c4818e652cca427470d92c4a0fb242c48482110f32241441a9557207620f4a478ddd2cfe066c0cc951928de460c48b96951f9641f49609095253a24549f4916b107a245cb4a903b264249a41df8f5d276e4c0489e90a3051a3784abf53e99e825992b3fc90512163f8c936967f223d41f681d8905291e20d46ee89091216555c6969183105a20e445c891720fa06649f49825248a45acb328f3d28722454c0a95baa7d3320c48b8d4d26424a341a593e8afcf41c481d890f12125ffc48590570226241441e948f1bba1e64ba495572a3208448c188b9122e5a549fd83f72fce0d4cacc957125d2065ca248e6527ae5632732c903120a4fecbcc82b727e640a448a930b1cc639949af860b228d51267a09664aae34fec83e57e7a0e240ec487890920ae044c482883d291e3774ba4955727f60844bf3907c9bbb121c24b89032b5e245283ec90927ae3f8abf3cfcb2ffe242c1f892c107ea402c838890f2a3251bc416883929b620d46969749121208448c18b65118620f4b4a905719de044c544903b183e2cd4c168d5b03325f9c9468d4d20fa599448a8f411212245cc0a83f707ea3bec6ee8ff32ae2512477b4ddd921237740cd9220ab1b245c4848fe3213a066c70d958cafcf2f145d6962b1e7e2eec903978516b63ef45db929b254e3c8c7d892ab1e36320c48b890b1212065c0ed8beb14e2417c7d297bd18aa4a94bf393e8aee71e6411194552e765f44bb987bf2b795d2648483dd07b6243cbff890b20e2415c67781131512241481d8c1f178a2cd4c168d5b1f962eb47d88b65106a58ac41e8839105a546479f8d2d122e5434a6d946f1776))) (q (q (ReplayFast.packedGroup 6 0x2414042906d1216232c453948f28e21e747f59401120a248448b819103160ee41e183bd2666575448197611baa4c54a15943f063e0c74a3a572fae5e5a5c9fd8fd4ad2f5d14b97982d304e4154b039683120a5294a388909010a523cb4b879d1fd65c147058921122e415482693ad2bc2402ca0f91611fcd5c16c1698272e8a5cbc8368909294a581cb418905010a3fac82a94712d2e248482695e120165d7ab97c18f29495d16ba2862d2c0d5d16c1697452e5e5f7c490572fa94a60b4b0398272e8a5cbc41a903b2e0a41b4203890907b658fc8ad8f84ae5f60b4b0398272e8a41b482a840712120f6ca52969728e23e14490915b2c3a3f9aba2d4a512125d1441a972f20ad5d1648482110f3a245c3cf9745120a0214089960cae8b4154c16947112422424b039697304e5c1420383db294a15f4ba282432b0258747f35705ad2a609c207840712120f741ed94a5305a581c3ce89172e0a242cbe7903b031e20d4b418905010a3e14358915b12425874840929d27fa3f9c48a943b1c021dc47fb93fb29295f3e484982d294a581cc13970520aa5a5420383db2d2e51c4490818f1f0a456cb0e8fe6ace359c43799042ae0b5a540c7906cb04f529448f835f304d48969128904b04f581c3168909304e20d448f9705264260b4b03946721362414b0d8f84ae0b5c143169606ae0b5c147c38909123e0f6cb8297cf304e5294c169607107a20e441a891720665a3448280852a82465c711813129ae242c1f897ab0332051c87680b902e5535ec16970530515a362be968d29ae3e14490946722b65872b82d827294a242448f883520ae5cbe81d972f2e095f3ea52818f2d2a247cc1696072f9e4c84a338f84af9f581c9f6891f12120f745d6982d2c565294c13883516ca3cfc5dd8d2d107a245c41c818f183a5a546a696071ab63f2c7d897cf120a2a2c04294a72a82316cbda92b1232e5a248e4928d1cea58cc9f394ed1dfe33bc7d78b271e622d6c7de8bb7255a4aac78d9463178a4a6c9538f231f463dbc5e293e7294e316c48a890512120f741ed8bad157a485c99b8beb167e417c9f597bd2f4e540ca78943301364c3c0ae9710a8c752940c7982d2d2a60a2b19d82d2d2a52940c7982912155a26484982d2c0e247cb4a9827294a063c41c883d122e2414042919707ba5ed495894a718b6245454583db175a58ac41a8b651e7e2eec0c58191190620b460e8d4d1ab63f2c7d886b111464d8cb44856f0b021f2c3e787c3157a485ca47963319de3eb45f590b91e363d34a31890b178a4f9c1f894ed2802481c5938eff216e3cc499b8f2316b62cfc6298fbd27d6319c5db97a72536312c82f8c5f2f7a313c63190b3292e08cca4e5463922a518c43d88dd1dae3b84977933125be264c481813700b25ac28cbc3dd12421ac445193632d121f0c90b948f29ce507c82193032b764d72be7c91f12120f741ed94a5304e062c41e8917031e5a54c1696070afa5a34a6b8f8512162484a33915b2f565f3cb0e8e8d223e3de48408fe727fa465c0a58f6f1fee38041928e2d1b5a51d4a478d9b2605609eb03862d304e4aa47c35827ac0e18b4c135761922a3ab478a97609d5b24544008eacb04f529448f835f25522424c169607304e535c7c2890b1242519c8ad97ab264253547fc96970f3a1a6cb3e9067122e38b47438953287a184a743c79f291e463cba68902a553242410894a5123e60b4b0392a91d0e565c48280850226546c80392891fc64ba40f7967906be4c846c093572072075417a8921121653043cf948f284540e648481312d4a3f8c6c096e70c6a40e493c94b0ab2f242410894a5123e3a1cb0f8903305a581c3c8959706be4c849a4890b07e25cac4905597a94a3a1cb03890904224aa4c16825522b61e7448b95970c6a426aacbc91f06be4c84819844b2e562482743c90904221e743cf89171d0e241404281132c1b5344b064e87a0aa247c484982d2c0e409c490969707b64aa4a52974504863a1c48583f12c3a3f9ab72c09122853a1eb03857d305a1aac31686dcae8b581c2be8909042209548ad94d10db94aa60c794a4a13715f436e56079212243c10894a52c0e20d40c7903b21364aa4a018113120a4fec41e93d7122e51e448a84972e8a438c6c1816b21394df682a879d122e513c768890aac0f60b495487992136243ca018113120a4fec48494a504221e44b03961f12064df44858e872c2e50349259455289e4b4449088591cb23aec3da87b120524fcc73598012dca4c2a743c90f031e5292b03d82d2552426c4878909294a084482a94710f3a248448b8ed125ce242a768d403022624149fd97ef1da14df6a01937ca5534aa4485891f121e426c089890527f62424a529607207620d40c79519107a3e9cb0b8e872496245cbcc82b728aa1eb448a8773092e418c916922f2615581ec1692a91216247c487909b02264fec48494a50422581cb0b8e8724963fe4b0f890306be2414990900b090e5dcab03d4a5031e243a954c91f121e426ca5292a9207620d4b979705831e40ec0898905107a245ca3c9704a5535294487909b2552415448487910422587c9a48902adcb1214ae8537d822624149fd937d131e5b1a954c91f255252944658e870f221e7448b835f121e2424a52961728aa426c08989050f32464c9fd982d2dca48ccbe7864d2c0d) (ReplayFast.packedGroup 6 0x5edcc16960724ea242c35596f2a4eb581c31697452eca60b4a529607304e2424bbb9275210a245c0429527204e419409c816702d65b9a7ecd30f2d5a3f6479c9332a4eb60b4b0398272eee5294ba29765204e2424042961924ea4c54a1581db03a63f54b7985770d6247f47a09762a04f1e648135275b05a581c93a86b12de549d6a52974512120214a939275069e0d5c77d90952c0e0d7c4b391af2c32609ca008feb2de6058c0b8915b269e4894987900b013e39248618e2f1c7638f4abe879d1e0e377c6f092fca4eb60b4b0392750d625bca93ad827122a206c7ea92750f3a245a93acc1d2e8a5d945f58bad305a5294b158b651e7e2eecb03982730522f1490390b71e463ec485c8f1b18b63e8c48a8a8b29da3e942bb8abd1f5a4f9c5938f3116b63ef45db929b20be5ef4a8192a10b0215bc7e591c912120214b0c952720ca3facbbb8d5b24ea489498781db03a65bcc356982b10b25664861957d0f3a33bc17a8de119061f0c6a5952119c64a342fd86991cea47a45519392ab3324541c2959921325824481962d0c2e123499d582bb0565a2a93ad6070b0215bc48a94a52eee60b43e79274a0cb5d14c1698272eee1e64b0386353052242cbb29065204f248435888a3204e4d8c42c909aa0cb5294ba28909010a60b4b0398270c6a60a448595271fd65ddc83296a5026e04e493c86170c1e3d1448185fd1e824714bb093151f2e3ce493d8857212a4ccc358978ca4f749ec9c69332aec3185c2fe8ead2ec221649cd5065ae8a60b4b039827294a18d4c14890b12120214a938feb2eee419478c836312293c661af88170c6a1ca496c836306ae0d3c77d8f19269e420c9dd8f44a4eb00d493a973d2cdd419648497452c325294c1696070c6a60a448580852eee419448a93152856076cb7991c12f5a50f48fe5065ac0e609c31a88172eee4b641d190650f3a245a832c729304e581ca52974512120214c1686353052242cb0c88171fd65ddc83283bd2c9a58bc78b803524ea240c372859d27354196a5297452c0e18d4bbb8909010a60b4c1398291216586440b92d90e523fac83283cf056e58bc96f803524ea4bbc48186e51dc2410cba6562fac5e4c3a832d4a52c0e5d147818909010a60b431a982912164194a00818b2896533c8d58dd5285250ac13c8f33286a3fcc04f92fca897581cb418909294a5d1404298271fd660b4b0386353052242cb0c88170e52512caea885920ca5d94a9397770ade1604b37930f2cda076c0e98ff32de6470448480852cda4894b03857707864ba4a5298271fd65ddcc1690c32afa1e7417a964f222e51b2b37d2df006a4bbc48196712e995756b0386352eee232c8ff95d4a897566484c944b12055ddeb0394a5121240ec41a9777031e586c482883d122e44dca3c8914aeef581cbbb93fb2d0718b47ea577791865dda99dd67126755ddec1394a52eee2414b4187772cde46bc1af9120acdf5294b4a88352c0e609c48287770afa580c80685dd27f15ddec1394a5121202147f59777235e0d7c8905777b05a581cbbb86ab2de55ddeb0397770c5a5a0abbbd82d2c0e242cbbb966f2e221ac4b79571192120214a52890b28025d14a9388350f3a245c781903b12424254b7383cd03165c4415a932b20ca3dbc6c78f5f07e23fcc20e82f51dee3a341199771124659a606e93029b1f20d4a5297451212021448595270f3a245c4908d8f2dcd59bec1696072cde1ac4b795527921204c4a934d8f92165294ba2879d122e2424042883520765c4499581992ed2425448a82b707995c460c58909010a242ca0089171e0640ec09881ab02ca055c84a97112cda0f3404f809b1fe60ad4bb889231ede4c0c6c780dd2cd244c2b37c92112120214a52890b28025d1441a879d122e3c0c81d81392cde4264a0490651d76580c14c829b1ede4c0c8c78f5f07e23bdcbb180d301ba4a028c7d76912293aeeb0394a52e8a1e7448b8909027240ec84c9409010a242c832966f1242500441a8f03304e5a540c58ebb1ebe0fc477b95e11f0a41fcbd6976300aa463c14d8e01079a0e7c6da91992671463e4908fe71fbe0c7c6da4ebbaed22452bbbd7452eca60b4b0394a50f3a245c41c8909304e021441a8f4f278a401c8b681391b0a248435888a32eee181c3cc8ebb0f864d8a6c2cf0320764254b7383cd0316059415a930f2cda3dbc8cc8ff31b095d16c1394a52e8a0d8c48a87711b055d16b03862d2e895cbe2be9364ae8b41543ce89172e8a5294b97918f207620d4a3c97691229463e8c79745304e51c47c390552806205c8905471a0aa60b48c7972f0f3a245cba29827294a2424b2e94711c2651e4bb48914a8e34fec7ea905528e224843ce891726fa044c768961d22ce24128c7d72f20aa1e7448b9745294a463c81d883528f25da448a509b8f863aea8c7c90920aa60b4ba2972f231e5294465879d122e426ca6797b32e99426ebb48914a31f60b4a3889212c0e523c3cf879d122e2424108905104aa463c485915b1206426cac089050f96407c89093ad1da7183c3098ed320855cbea52818f2e5e4fec7ea572fa94a5cbc0c7982d106a41b4b41890512162424042818b032240ec82a879d2e8a50fc490948f2abe5da448a555fa802241448b82b71baa50acaaf83cd013e36d2a1fd82d2c0e1ac4b7955d592125294c1698272d06)) (q (ReplayFast.packedGroup 6 0x183aa2cc90f1212581c10b93fb2be254c4b4a94590c1d5ad648493c50eee581c10b96b52aa64f5c84e5553ad6a5d7c487890912164f143bb9607042e41541ea95532f725aec0c7811327ae5c4c40d88070bbe17642f088111f1646bc48a9043259a0744806928b02e6580c1c3803b0c2a3c3c48b577992421ddca3b821928aa4b443cf87992bce245cbbc97d110da418abbcc217245a39ac917930b0912120424989032ba20244bbc85451e09554e4849607278a1ddc40b8fcead6b5d7c4849607042e4fecb5a4eb3871a3acabafc90b278a1ddcb0389090afa5d7caa9890d085610a48cd81310272458c8ad82192e5d458e48591631212065cb0382172a563de49d3916720aa5baa8cdc9091216085c8cd976d27e23d2cbb385dd2619554e9e289092c0e085caa9857d22b65cbcb3996f92e71554e9e2857d1212554c9c596732ebe581c88897090d6247d44905709a78a15f4b398909026e240cb038fef042e5cbcb8491f527f238bc71a95592d6e3f0a9fcc921026e240c09c81310afa1ddc94193ef069e5a049fc93f3201a40d48c351f5827204c42be8777083e4fbc8fa900d27f144469e2857d121259ccb0382170c5a44429c5c9092c0e085c9e2975f2aa604dc48181392d4a15f44858777063618d4bf097f50dba24843579455271620d4b25928321de458c30b860f07f606bc85785fd0952587478b95d108fa142c7975553a78a15f448487772c0e085caa98de92139554ebaf84352c0d5d7e484890b2c0e085cbaf890d032e554c9369378aaa72424b0383e326f3242c484975f121a065c9bc9553278a15f4b0382172ce638e48ad82192e5d5d7e4849379026e240cb5293c50afa242c3bb9607042e5d7c9599201124245b41c3891727de12bcae493d2a5674f142be8777121204dc48181312d4a581c10b976f25660e1c48b93ef095e56a2bb7d48f08795d7e9e2857d12124de409c960720aa0f548b3862d2ebd4de69e2857d1212242c3bb9607042e4de44868de923354de69e2857d12121ddcb03821726f237a484e5379a78a15f4484960720aa0f541f091670c5a5d7e7ea95b90dba2484a2a975ea2233f5436e94552a35554e9e2857d1212242c3bb9607042e0c6caa981390c6a444448681972ece4de421e926d2edd4de648589092c0e085c41a83d503764de2888c8350c6a04dc48181312d4a44447ea86dd0c2e51542fe91c51f9e4acc21e561d8c1e5bfca985553a78a15f4484890b0eee581c10b95532c3a24348cd819722ba3d2c04b905507aa4c342ee976727c958769e2857d0eee581c48482172c3a37a484e561da78a15f4b03890920aa0f541f091670c6a4444bf086dd12425154b0e8fe6aaa74f143bb96071212085c042881724dd4f1648293c50226243c9fd96829c73242409c976f237e49cc71c93a702b20f2a9e2c9092c0e085cb5a8909120a02147f593c52c0e085caa990892d4a04dca1b89032c3654c486d860eae0f41541ea9706a11324344848905010a085c84490072fda415448597071242063c6f35553921224140429607042e554cb528137120654c4842903b21b6183a842c62d12124f1448689052c0e085c84283d52eca242c9df843d062e59e2842c9092aa6581c10b8905010a04dc48195312d4a183c9e2890d1fd650dc09c94e9210a242c8358f85277e24848ad90952b9a23148265085921a2414bb28909032e0214a008217026e240ca9896a50c1e186409c94e9210a10d441c89171bc652d4781816502d2036c0689797079550de4848217120a021409b89032a625a9431a88350c1d554e4848905010a3facb038217278a2434a749089200e3e2cbf6905507c2242cb838d83209a248480584232aa64254724915b2bc207ac9b283cb0aee10dc98253c592122414b038217278a243c08996b4a78b24244828085278a3fac9fd81132d054f164848905010a581c10b93c50226415ca1b890b213e5a9409b89032a62436c307509f8d5624240899057010a581c10b9089200e427caa290a107c210e421d8d83275a5c1c4909539031e0f2c6f390951d8a3c3480a55398c6a5d74405910520863d043095437920a4f14484811320ae0214b038217286e5a9409b89032a62436c3075437a78a24244828113010a581c10b90071f160f8c21d9407286e1e7cadd9304a78b4f14b41516da91e10f2c16d5e7122d4f164849607042e4fec86d93fb121224140429607042e60a47c297df1216456c49093c5305a587c803916d12065a9409c90852a62183c48b88c5106a54e46c2835f275960b6484960720aa0f541f08435209a402c7245607ac0e18b4c1655b3920a56cc89a582db05a609cbbb87992c0e1e44ba28909294a49d4108961f12065edc482857d27221ddcbf186dd12421abc35695272d4a04c409c90853016185c30789170bfa12a40c79725124a3c5c1b196e69e2f471474a5391920a4e4423e9134ae4b49d4b0398272f6e2414c16857d0dba515448494a504225ddcba2961f12061ddc355890b2a4e5a940c782550c2e1a6c46588592e4a3c5c8428917027204c4bf18921122a5d8424490952c9a3f0aa93d74524ea5edcb0389050afa609c3bb8909042237a484e57b7ac0e18b4484974524ea084480396a5010a044cbbb94d30c1d49d6c1392752f6e241293ad60724ea4fecb4156f387860ef489e5275b04e) (q (ReplayFast.packedGroup 6 0x242448280852c0e085c18883152ca6586c7f1942b27b636844868ef70846087c93f4df3a49a206c48a8909120a0214b0383e31be65abc8bc86b10d72242ca148fc528555abe6f989092c0e0f8cb47924d103624544088817100e241404282171f0a586cb578ff1121a4ee4b0e890b2e0e3cb4a669227120640b42ce95310bda18548108ef31dea4692b0ecf490db94ee6482808507c6085c9dc890b2e0e5334481859d2c395abe482808528560f8c10b83112a5a4f6cb57890b25d25c1cb7e8f2d299a489c481902d2a6217b430a90210c063bccb4d4df39212581c1f1924d103624544088817100e24140428217124237cc8ad8ff52c3650acabd901f121a108c6fc916902064db47a092852a49407e80f8ed327363d048c296a52aca245a7facdf322b62484484960707c60f84b47924d103624544088807120a021410b907f087644147a08ff5121a108ca0882ed1bf237c4989819f205a00dc8df8903250a1674b3286149feb44147a0881b122a2044403906d2086242c30c8ed328523fd4b7e8eed284650e26f9c9211212581c1f1924d103624544088817100e241404282171f0a586ca15957b1fe2243410f842324fe50442bb86dca773243448280852856085ca14822325a610840cb92729fe3407c82189030dba184c7f893b8aaf750ac490831108664f6c486821f2af649fe93f8df31fbd4f6e48290430c2e5d34b7e8903006e55f2a96c905010a54b4a15524d920a4934089890f0c5a2414b7f924d9212581c10b90db12122414926968f2c0e4f6cace94172d523cb4a669549244d5aa64848905010a085c7e796a91fc6460c2f185eb205a4c3c0e9890b0b7e361c1c3891723ae39f26c3c909042e3f8c9749455087a3fbc0f69057212251b46c353db92122414926968f27b63cb4a669227120640b42ce85e2a7b74f6c4858909120a4934042968f2c0e085c7e7926f2d4a17ac2df85b52d523d3c1c3891723ae41d27a7c9092c0e085c21e923520ae183c36e8f410aee4412b54c909120a021410b8311062a5aa29edc909120a4934b4793db1e5a53349138903205a16742f153dba7b62424482924d010a5a3cb0382171f9e49bc7a796a50bc640b498781d32a36064c0c690c92c365df2864c909010a085c1de88352192554c1e1951712054f6e4848905010a5a3cb03821706220c549ed8f2d2d5159f697496aea49b49343ce89169bf337cc6fc967ca7b72414042952d26595aa64848fcf120a49bc7f1957d2d4a5aa2982ce0926094936487862d2c0e242448280852d1e085c926890b27b641541ea9769225e2454a1386812ca54f6e487976f246a594a926c909120a0214b47924d1e5a533487e9549920640b4aa4524d9212581c18b80852d1e085c7e791832eca41fc4869105283e49349ed501f8b3a407c30755538b3a554ab47c9092c0e085cb47890d2ee6501c0c798052c2e4f140f6940b1fc54f169e2975f0eee2424b0382172ee6501cb0f89031b7a6014b5d96b50a025a3c6f389212ede245c3d19714b00b18b4c02576f862e0e1c21e5805aebe4f143bb968f2ee6501c6de8de7300a24826f3c18f1212581c10b961f120624342118de72ede0e1cad989169b7336e484e4dbd9212581c9e293fb0afa5aeaa03cffb27895dceb47890d278a5d7c4849607042e41541ea83e122ce56dc49084232ee6087ca038e491b7a039ca7457739212581c10b93c52ebe5a3c3bb905507aa459cadb890d12425dcc21183e3121e5b9c48b9365124224248ad967d2eae43ec9e956e7ac0e242410b93c50eee5d7c82a83d52d1e2434adb892108465dcc1f0916721c2243c6c183e3070e59ccb7383c52e5e067cbcc915b2cfa0c8c9395773a7f615f486b568fa78a5d7c3bb89092c0e085cb47818f2be25dccb0f890328b2245c6d981132b6536ce4849607042e4f14baf968f031e57c4b9c5459a8b22424b038217278a5d7cb4797732c3e240c0c795f10eee0c5c1c39479087a502c48a8f8f213a12246d996a50272387480692cd11925874316959ca8b32424b038217278a5d7cb4797732c3e240c0c795f10eee4b9ca5596b50a1a14048315773aee61e7448b5773aee64f14484960707aa5d7c82a968f031e0e1ca3c919d12295dce9e289092c0e1ddc40b8fceab671e3c3cb91932b655ad60899157131e601a973c6352b015d7e484890b2ebe243c973890d031e492a973d75f121e2424b0396bb02264fec10b890b25ce2484bdc96b52c3e240cbb993c4a74f38ec89856b5ad6a10d4b03519d90365c4ab5ad75f121e24244859607042e5ad448694f92496065c10c9119233a039c0708f8b1fc6055c1f193a71ded5ad6baf890f12164f143bb89092c0e085cb5a96a5026e240ca2c92e72d7624849fd81132ede0e1c9f757738432515445187770f22121cbb9886d20c647c4ade545992125ad409b89032d4a5d7c487890b278a581c10b81bb28b25ee497396bb031e044cb7b9778a7df245c9e984af27de4fcc985931b2b8e46a2bbcd75f121e242c9e29607121210e4bbc879d122a51e448b56f7aebe24249e296b52d4a04dc48181bb28b220d4baf890f1212581cb5d8113042e242c97389212f720864a2a818f278a1ddc21c92d10f3a5de4c0589170f221e6448a8363056e0f3c42496f7230e55849168e6b0f6a1ec4c00930b0be25fe2aa9d5312e42) (ReplayFast.packedGroup 6 0x2432c0bd24d0afa2424b03821727f6605ca7c890b1eae231cadb5817a1b2581c9fd924d119215ccc0b55f98b3a12bc30758179022201c48690431212581c10b879d122e5d3418b9816a1b349342be890f27f63d5cb4787771212581c10b90d92916240c04895f929f2242c437889d2d9e5e82afcc9092c0e085c926857327f65a3c7ab948b12060244ae789171f9e2324afc91852306183aafcc9092d1e4934b0382170afa522c4818091121e3f3c18883152bf2600cb6791831fc645ac2f1900525d2245428e95ad279157e69269607121a242410b968f0eee522c48180911f9e5194890909d2d4a57e286cd24d0afa243c9fd8f571f9e5a3c4849607042e53eca45890301225b3c8c18fe30bc64ba428e93c89eaf3f3c4849607042e24847ab890d0846523c21e4f57ad1e581c4848217249a3f3c4908ffb1eae43647b6948f087a1e7440888072086206c48a8817235e245cad78ddd056e507c4819249079a44f4ba6823f087e0964b2197529eaf5a3c92689091f9e581c10b91830bc6523c3ce8ddcabf321649cd50d9a49a24243bb8f6d27ae3f3cb0382171192460c7c8860e9edb2484926960727f615f47b690d912193db67b68811100e410cb0388c910362454afc879d2e9a3d5aafcd607062e1e7448b4f6dac0e4fec490924d0afa3db486c890c9edb2424b0382172d1e4934a45890301224fec2b995cf122e3db441d859f1f22183a7b6d24d0afa2424b03821727f62484a7d890b2d1e522c48180910ae6573c48b8fcf213a460c7b685bf2bf13f3eb038439249a1ddc48496071f9e459c2ed96951be64fec94592cd0c5a56728b3d6070872459c9268df320b21ddc484960707aa41547e7919d122a08fc92482b70f3a245a8b3c9092c0e49343bb968f07c20f5482a91671f9e37cc9fd93db2b6e4164a47890b0226467448a881107c63abc9e997e51bba240c98691570b3a13bcaf595730bd93abe92689092c0e0f5482a919d122a1ddc9ed8df327f64164a4781130f523abc481879d2b5d416682c924ca7b737cc9fd924d1212581c1ea90550eee3f3c82693db2d2a176c6c1890b10ea5c1c1c389170c5a5674ad09716ae0f49343bb89092c0e3f3c9ed85db2d2a37cc9fd928b259a18b4ace4d83a7b65a54490862d28194f6ea4789211be64fec92689092c0e0f54b479055233a24543bb904d07c6085c9ed81131b065c1c486821f08465d5c8f790fb27a6245c1c39766ae0f581c21c924d1212581c1ea968f20aa46749ed8d830eee3f3c40893ad291e5c1c48a4d839216248492689090eee37cc9fd93d72c0e0f5482a919d122a3f3c40b91671b060f8c1f082170446454c8278e49212a10c41e6900d056e3fdc48b90fb0f2e3c2c8254df39212581c10b90db1be6243c92689092c0e0f5482a87771f9e205c9d682172ef656dc48595bf29f224348868f8b070e245c8c28ed29f17443492687771212581c1ea9055275a3f3c40882172ef656dc4858df3121e53e448688172b7e467448a8f8b24523b4c48184b32b5d3e2e484890d2086085c7c580912e9a240a7c5d1051e823b4a886c43b2c0d5dee6f9960712425dec86c890caef7581c21c924d1212581c1ea968f20aa46746f98777275a3f3c4088217124253ec485948f2e0e2452bb3d5af1bba240c8ab859d0d0a17b2b83d0430f3a56bc6ee89032c865d32a7dd4fb121d37ce31689092c0e49343bb8df32e0e242ca47968f0afa4f5c1ea9055233a24547e78811102e459c82683e307c2085cb95890d2ece065cbbd910d2b7e3e2cb7e911f0bda121c481803f1bde400430791851bb937be8829411003637bc6fb9072aef741649264df38c5a248492689090eee15f49eb90552c0e0f548b383e1042e37cc486842327b6087c724977b033e3e2a9edcffb249937ce4849607042e49343bb857d27ae3f3c40b905507aa4eb482c95bf1f223b4a926c905249a044c9c3890ea49b493440d8915102e242448280852c0e085c6f9890f2b3a505cb0d969527b6460c96e8d87070e245c8eb860ea5bb242448280852856085c7f18da1062241bc96e89032a62183a9edcdf3121e242448296072b3a5a3c92680852d2a205cb0d94171022085c82a83d527b6435c80f890d29f2242c437904d1e5a53349138903205a1674a9885ed0c2a408477a8ef3234d407e40d89151022201c80f50d79036245448296951022201c49090d7203e24329edc43b2c0d37ce316924d1022205c4038909120a0214b0382171be64f6cbc4967d2a5a586c7f191831fe24ba44869765121621bc7a79347070e245c8eb8e7caa5b2424b0382171be624149ed97891f0959f692689092c0e085c6f9890527b65e2440d8915010a0c4418a890512123f8cb3e942aa7b737cc926881b122a205c4848905010a581c10b93db22b654b491a961b2a36460c6dc946d0c1e240c8829185200256ba91ad607249a201c40d891527b637cc408952d22b624844848905010a085c83f91051e8248d448684231bb649c4bb7843d20de245c81d83831e6639eca928903202a180c8f9979f2c8d48d684596a5213954b68ad8909120a021410b8311062a54b448592350d565d5c77b8df928554f6e4908df3249a204440b8807120a2424b03821727b63e14b0d91831fe22434211976f122e475c73d9074a7b724846f9924d103624544088817100e))))) (q (q (q (ReplayFast.packedGroup 6 0x587c48190e11b72044c89b92e3122a0bc43078f4125f236948b492791ded52b6a5696a187025a8293cd6a512120f5410b92790c1e3d0497c80e51c1210f4ba0928307da0fd449094c1121556ae484941b2c0e493448f83d5042e20d418d96a5123e0d7caf4890324f2183c7a092f91b4a56ac48a84890e523fdc75b930d08ca47c475592f0a1c3506c87052e1a8ce3e12803c9092c0e493448f83d5042e241480396a5010a3f8cb0f890306be36049ab82f51192183c25792e1122e369484b976ea8372424b03821727f6506c2be95f1121e5a5486d809112065b3c48b96192b7e57e2b0cc9092c0e506c10b90db2d9e245c04889032be25a5441b95f8ad9f506c48490db0122240cb03924d123e0f5410b857d121e460caf896950ae64fec18b96cf2c32059ca9495bf2ede43649108d81235e444a86cce0921b24c5aa94c9092c0e085c926891f283657c41ea96cf2c32059c18b90db0122240c040809723065a5441a95291dee183cbb7838707863d0425796b8aa5336048d79112ad9f581c18b941b1212436c04b93fb0afa493448f890f1ec20f5410b91832d9e57c4b4a857325d254a4adf976f1fde07b4486860f1e824244add9316aa532424a0d90db0122240c24393fb0afa493448f890f1ec2581c1ea8217230657c473c976f2a523fbc4299230a1b7581c484924d123e0f549fd941b0ae6085caf8857d121e460c7b090db0f3a245a86dc909042e5a5418b8d87220a40ec7a0860ea8374fec4849607249a247c1ea8217120a0214a0d8fe32d86436c8de890f2b9e245c9b092252c36183a912c909123e085c1ea80851fc64fec9b09224ab9f4fec484924d123e24148de8f612c0e085c98f890f07aa0214a0d8317070e361a8dec9092c0e085c9fd924d123e24141ea80852d86488c7f1941b0aee46f47a095cf1f1e4a24b909678ab9f2424b03924d123e0f5410b8905010a4fecb618fe30aee46f47a090db2836573c48b883d0c1d489641b860eab9f24241ea8217010a4fec7f191bd1e82436ca0d95cf120652a4b328db8a37b44148958311062a46f2b61c9052d86247a865c3ed21955c86aef97212449577e48f835f2ede4c84aef9032a44b20d43074f8f9212581c10b924d123e0f549fd8905010a401c7c78165244a0bd4abe96792c0e0c444848217249a247c1ea93fb2d765dbc2bb9304a49b2424b038217249a1ddc7e78f572d2a5a3caf893d72c4a2484316890f2496242c7f1961725d251540f693c92ede14042869717122d58967ab96952d1e18b4b12890ead1f3d5c4d1890d1eae5a547e7968f249a1ddc4849607042e5f9489095f127ae18b4487959d1fc6585c974945525160e1c48b93d30f621ed48ab8387122e40ec314862f08fe4944ae884a70c21455e48b93d30f5a5684b8b528b8c5e18c4b4a877725161e744868917062e43546ee88a3122a455cb10934b212251dc7258e732ba157c69fd857d263d4486bf28f570c5a581c8908387122e2424b4a890f249a1ddc10b95f127ae51947e78fe32c2e4ba49e99455288640f4b8988cd102254fa890c9091eae5a54b03862d2b3a49343bb82172be24a2c4639120abe35a54af857e5921a3d5cb4a924d0eee2424b03821712425f94a7d95f129a218b4089940d2c2e51547e18387122e4f4c75b87971d2d3f0e4848f572d2a18b4b0b9607042e53443188fcf249a1ddcaf893d724463f0cb518487092e240c48a90532b815a8e0898777135a4b327e1c917062e5dbc6ee84471f8553eeb0394fb070e1e7448b4e9792163a5c8c985cf22ad53ee7ab9695249a1ddc484960729f618b4ace928b118e4482a91c839105a3bf2945d6950bb64a2c96654fb92425f947ab96951f9e5a3c92687771212581c10b93fb0da253ec8ec959d1216548c7a580911206121c8dd96a322f6111ca47843caa473d5c490890d2fca49343bb89092c0e085c36893fb29f6242ca91969523b208a41139455119215cc9a78811103645ec9249043122a0e7c15e82b7122e18447a084af2256240c9d09095026a5e029a7c90b2a4624344848217269e448443a88b71eaa216c8fc90430c9a18449ae8ef91e82152c89551f9aa463d54a9f57e59eae18b44875361842e461418a93609eaf581c7ab83870f3a245a9b0c4b31e82085c8c2912b062246f286ccf410c1d3d5e7ab881b122a2424b0382171f9e49343bb90d927ae4d84bf291f9121645e4b5a89030f3a56c2b5ac113090e5ad4ad093b09eaf3d5c4849607042e3f3c926877721b24f5cbf291f9121621bc463889cafcb5f9448688071022410c7ab936121b22434451924d2e5624243bb93d71f9e581c10b91831fc64ba49a594552c2e2324aed57e5921a4934484968f0eee43649eb8f571f9e581c10b948b1206460c7f1916b0bc64ba448a847f09225f943d887b52ba22434451861726962314468889ca3f347e44845179a49a3f3c4849607042e460c3bb90d927ae23247c8860ea6c34934484877721b24f5c7ab8fcf2c0e085c487936122f23f8a86ccf571f9e5a3c92689092c0e085c9fd857d0af615b448788c921b2201c40b881110362454c0b888730065b3c8c195b7043e53e4485958327b2242c7e789092c0e085c799890301223f8c9748f47291a45cca1091b0ab07242410b89172a965dbc94e90211fde2134ac155b79212085c8c188c92736) (ReplayFast.packedGroup 6 0x4f863078f412836547c051809b1fe64a5c4868f4527362004756885727c243c4b0255778c6a23e44af8f86a54f245ca268c832c7a2ee494d92a71e463e8c5da92bf20be55dcbde97a72a064a7c6288c791e4a5e2c90694feaedf415442e9356adb30bdc1ae9372a413482448a55e98b46123492b518392065b1689596c522093f1e8e7890ca133399c77c4fd3a4ca3f4a758c69726813f2e482804321f9553640b926aa837506c48c56ed91f25bb292bc81924ad4bb677092ecaba72434ae995372a9a3be2760cec11f9542ce8598fcaa39347247e552c1a5823f2ab7dd6fb1d615bd6b7a9098a9ff53fc7e3561f96b65e4a926cb271e61506e4d9941aac0f178c7a292d6a837506c4849607249a247c1ea82172c3e460caf496950c5a5b64b0b890506960d74aab8915092e5dbc894890d1fde0e1cb9f89172786488a894c1ed22523f8a7f7d41b249a247cb0f95e90c620d7448a89092c0e085c31696952db224141ea95572ede3fbc24b890f2c2e51548c181f51c3a3d2c048930b1bae411c8314e1d920a24241ea95572bce245c7f783531fc6488c97493b71c3a424420f97991cc624843d69062abd32424b0f91af2bd24c4404880851206522c4825311a6222424b038217249a247c1ea961f23064012988d61f1212581c926891f07aa085c9119311213a2434bc4843d08524eda84ec9092c0e493448f83d5042e488cb0f909d2f130df49db509dac3e493448f909d120a0bd479689092c0e0f54bc4821724463f8c9889183235e57a4a0d843d2bce245c9db841f1c76109c4908da11dee240c7858da522fa403c8a1509dac3e2424b03924d123e0f5410b909d1c22488c98891af2bd2506c9348e1f1df65cfc4828909042e0f547f19183087a107c21393651242242c83485e3022658d2988c31b2c0d5b66b6c890ea6cb24140ed932d0226243ca3393649b43247c48297891dee36842f1848d205a245417b9310af132414b6181131f0d587ea0d89092c0e493448f83d526ae3cb46f4961f1212581c926891f07aa4d5c79693212016506c10b8fe324464ba4bc4972b2d2a18b4993890f2b3a51548b985cf259a403494393df078d5caea4789092c0e085c926891f07aa3f8c8c193571e5a506cb9589051bc238246d2860f1e824be42598559200237749864e09ae565e24485924d123e2424b0383d52642085caf4935720163f8ca478e091cc20e1c3ce89169cc32414796941b1212581c926891f07aa085c21e81f908463984481975b2dca60b26f0c8c92c0d3826bc4890b2e562414a4789092c0e085c926891f07aa3f8c974922323064d5c7968d812642506c464860f1e8238241788de1122a125c8fd930d259a3974806960b227938267a08905249a247cb038ef71e2638242598f3720023772704c90907aa085c97c8e091e0210f4a6092052e7d560648b83872b5d5caebc4890b291e2424b03924d123e0f5410b8fe323064d5c6c0941b05ea5dbcb9581a11b4a2434ac0890f282e567408995d72002361ab95cef71c1223243078f412dfe040abb7d76f30595e264849607042e493448f83d51fc64c840ea97892d2a18b499357899212581c10b924d123e0f547f18197291e488cb0f932107ea5cfc21e83f1124207540cd92e9213a460c9ab8d8128365e24482972b2c2e58ec2138e051df604fc70d89031e6644c4464946cac770f54b9f843d1e5a3bdc1788de12bce58ec4648efb28da4e9ab1dc9152bce245c482890d124258ec48188c90c1e5d34869980b09524b142f885fd25ae403475e97f6af13242417a94172f123bdc6cc93632ad6586c2a9860eac3f2424b03924d123e0f549ab8f2d283637a44849607042e493448f83d5106a18c48c1941b26ae0c6c990900b1b0257a484e8fe324464ba4b0f890f1ec22414975890b295a245417895f91dee38544869531264e51548ef922b0a1a418a70ac9051e5a0c6c80580e108561e7421e89171c2a5a8477d83ed20ba240c3cf9142aa633c4c48589092c0e085c41a86310636183ca9889030f3a18c43078f41122e096cb795531a69254c2a56c4971032178aafccda50c1e3d042ae92f8a5d72424b03924d123e0f549ab961f1ec2241410b92231fc6427441a863123060c6c6c0932103360fd40ea96170c1e4bac77b95f9120604fca568efaabf33d04afc84ad122e4be4b508e091d663bea975cf411e5a0bc46f08915092e1ca440c92eb0e2e5bca7b0c90f1212581c10b924d123e0f548c1831b02264c7c7b083bd1b0d587e4849607042e493448f83d51fc64ba441a86312306506c9ab8f2d264257a4b0f89052e56242c307959b0c2e1adc82486b51c9e5964928572b87e2065c490972b1219587e4848217123e0f5441a863123060c6c9ab93210c1e3d047c8855d2292044c856890d28ce4d92af4d24d123e0d7ca0d89092c0e493448f83d52bd237a44849607249a247c1ea95e92836085c84e922302ce04e4b0f85dd0c6218b4aef959d122e26b4966561f9212581c926891f07aa085c84e813902ce5a9491193212bd2587c481941b200e121c87095df2196245c49084af2b924f4a870d0071212581c926891f07aa085c84e81671fc64c84b0f890321c2243cb0b931f03aa044cad5890b1e264d22870c9092c0e085c926891f07aa20d4a0d95e90636401c7f192e9213a5a949ab8d812642)) (q (ReplayFast.packedGroup 6 0x5bfc48297a31f0e4fecabb866f2126444c48a941b2f46121ca675113920a4c348dd875d2fc3399c83154cfa60e533c3ce8916a127241475c941aafeb55dca0d97f5120a51fc48c859b2682523c849879f2209424e41a86351e82183abfac91928365fd42cd90932aee4d0441a863511f25f842be973928da523c830879f22094186a0d97a3260e4eac0e0890320c2444abfad0932aee4d0441a863528365fd4482925f28fe240c2d389192c96523c3cf9104afeb4d0447c89192fc215f4b8e915b031e0952849d577268218d4a0d90930b365fd448282f728fe2454af48f6f1032240c88a96c4afeb506c2cd89191e5a55dc9a0883511f25e8cbf0857d260e4f5cbbe9738a127506c84997f5120a0bdc93289191ede166c48a9341106a18d447c941b2a26240ca728ead27355fd6849934111f22464bf0857d2fea4b9c490890b031e4142a08c66f0d2a576a849d57726822434849890505ea0bbca3f8f6f291e5042849c919268223e4bf0857d2e3a456c0c78254aaef18d447c941b20aa2174abb909327f65bfcb8e890528ce3834b6a835f1b75424ea0d885d20aa424c2cd94f3120a496cbc392612bba2452a79d41b0c6a424c2cd90052edd424eabb9055268218d4a0d90930b365b5448282f729e62454af48f6f1206445404196c4adab246447c857d2e865fd4b9989151242242c4bc979aa127506c2cd941b2aee246447c883506be415442e93212016519c84986350dba5b542be97232eba3604796886526825ba4a8989032cf23ab4b25904323964d9c7a596d72255424e433863d0c8e242cbcd97d0aa27241488a8083225644146ff9512add35ba4abb941b0c6a23e47c294672d3255dc31a88f920da242ca0d8f8528ce456c8498fd52daa2454bdd97432bd2166c482890324ae0bd4177911501064b547b797631ded5eee47c941b0c6a55dc836890b212624841af97baaaef506c2cd890d2aee5ba4a0d88350c6a185c42e886520aa23e49da890512323b84b2a95dd12294ed648695772dd2506c31a93b525c224529dad41b276a0d7cbb756e98c6a20d43078f4126825ba4482811305de42b448c8f6f262e44ac881830f2cf15ba6a0d88350c6a185c30788f92f465ba448c857d2e3a3a246f298072dfe4c347298e412c023a5439091af1fee5fbc3d8890b2f3624826f2c8350c6a24643078f412682379448a82eb05e245a4a47879f262d37967a0941b10ba41549a086351ede4ed41af948f1f22360498b8de522d155de31a941b106a183c7a0861711f23f542aa95772292241448c8ee111f218d441a941b10ca5954b6c8914acab532440c96549dc30d7cbb756d990ba4154b6c5149afc22462abbc90d268255dc48290ad291e4522abbd7e112314d069a09577106a18d447c941b1dc2247c42e859b287a2434a0d918b0c2e3d14bd185fd1fa62412a1ec20d12b64c1c3078f4b28793b86a0d859b1dc239c49a090e5120a0bdc48a883525b23c54406932f0dbe245cb168903010618d4a0d88350c1e3d0447c96ab25e606dcafa92c32dda08547c24ee1a83621942cd92d99ce24d04872890524ca0bdc48a8f6f12320bd4abb88350c6a23e4a0d860f0c2e4e6c7a088011d5a4b644819101108e3b849648edf010643d4816930f22ca3f6496993031bf637f49995165a2ca242a738d34121ca241493282f7122a3dbc48c9577106a18d447c941b121a08341078e710f3a232c48b94811e96020c48185a72e9a3ab4a7293091dea4ef2a40d48f28364f2ca4092969ce34d04872890505ee245448c88350c6a23e4a0d88651ce2166c40c94c90c2e595696492d89ce3506c486934121ca241417b891506be36ec8058209041a4d0448292652aee18d447c941b1faa3e142cd941b106a18d430786171c9e39c48e58f4b2fd539c64328919106a18d447c8e811ce2242cbdd892121e24b644008efd113e1f0c8c64e719d1224642c08e710ce6190483187c32ca9439641a88f921ca3ac448c518ba836185c983866f04221a547c250e5a836166c872941b2f4620d431a88f90c2e462c10891cb0d2a1b742be8918a3173f549bd918aa1cb243410497e112314d06a0d9341123e2174abb88f921ca2414a3f9693120a247c2cd9259205a43f2b49c90528fe43f4021891522122462872d41b2682247c42e883511f23ac448c5341a6822414a0d90e52aee20d431a96931f6e40b4b0a947f21f95856a0d859b10ca4b849cd961512295a4ea0d90e50b3618d441a860f26822414abb88f9121a0824b49947f2fd55a4ea0d859b106a185cb298e890c1e5a4c72a8e711c9e219490a91af23c617ac72192c9124a215c3908918a42b506c42e905526e54d06872941b2e862454bd1859b106a18d447c86172682243497093070cde084434a9652a5c3415442e835d26e54d06a0d859b2f4608348bb96e323c24dca872d0e5122a0d9cabb941b26822414a53976f28fd4d069a090e5122a0d9ca0d92e120aa217490a5341921a08246d18918a1cb506c1af976f21ca20d447c8eb112314b86a0d97a3106a18d447c92e1042a084446593410d2e599c36e52e1a5c25ec488e4eb1a8365e8c6d1857d042a0824108971d11963ac448650e5923218d4a0d9577120a497c48185a721ca245c41a951f29ca23e48d0835f2ede51fca53932d27c2242cb0294251219581681f82113051) (q (ReplayFast.packedGroup 6 0x316c48a8c1d26f62eac7d8921f17da2f147dd8f1b22b6166c8e591cf29be16042b793870c5a35344328d2d16ca5e3c5dd9207216e3c8c7d196c927ce4cdc59f8b5d1f7a2edc94d905f2f7a404403c8083016a440c9c48903211e45446ad8f332cf212349468c83289a3e8495a8d272a1a4ecc81b91451d064ea2808d48f252d5b2649089152836473c2cd8865299239fcb648083016a240c84785c51eb2170c9e39011113e508449256c9a91e4a5a7bcc9190aee18b4a0d885d10ca4154af6890d243e3d2c32b8f791d8a577448a95fd2a160d7c6dd8e5f20165b22afed0552bda506c42e891911f624347a58f792ca6577448a938723c25b0c32b8ec50c5a166c432890b1cbe46bc1af91e30bd657f481692d52bde3cb417a8409261e3bdc0528f13298a54647489762a98b195c762890d10ce219445193af245e53147738ef920524cf272fc65710ce23ec6dd979b2016397a7bcd5ed123223ec9c3862d2836166c8f0915b2d02519c35586b11ef246bc1ae835f1216248448a91e32bf645fc81682f5120655f4bb18f4100b252e4307521fa8364dec48c88fb0c5a166c42e886710ca41548e5921f0c92242c7df89151ef2594c7be8dbb24060d7c1a9917f0bd6240ca448f83047a4d627bcc90b0c5a166c432915b2d02519c7bc91af06be0d4ca4485eaaf3b229c454979cabfb195c32e88652bfa46d42f34f7da016191c31e8f7d2fa14786a0d91e11232506cbd195ed11f65b7c89d969527da5b84122859b260e51fc85d977ca2775b7c48c857d28365e8caf688fb1ff644ec9c397c0adbf24642be941b2bda23ec82a885d2dbe5ce4b4a96e10dba496c1229681017a2434af390ad122e1e7ca575739a83657b4b6f89190afa23ec3168ffb0dba5a04b079738adbf0304bb75681a8ce36eaaf6d41b120a5e8c48c857d2bda247c3bb92f711f621748268eb5218a5a042ea866f1cce418aaf6c905123257b43ae8f2d28365e8c2be953d122a0d74b6f859b0f3a19bc48b95a72376399c83156f98d621a54a8c8616abdb2464482857d28363f8448197a3261a4bdcaf693ff2aee54f448a835d2dbe23ecb7c93ed2cba523c3c887990f3a3774b6389170762242c02c97e9070a166c3168ffb227657ac33786dd12be55b489192e9258e563ab6fc9192dbe241482a9556adbf2464a0d89052f4615f4a9e89152bda23ec7fd835d2ede0bc442e90551b0218b436e8dbb28ce24348b4895f2dbe3f84481920d23965b96a47879d0f3e5b9448b520d9232506c48297a30afa54f448a95ed11f63fecabb835d2ede0bc442e90551b0218b436e8dbb28ce24348b4900b12be4bdc43396f927da473c733867324e64dbc48591ff2f3657ac3ce8921211e245c814920d1b6e40dc8c656df8b36506aaf6c919120a15f4a0d97a311f657b4b4a96e1048a166cb6f891f0eee45dc9eb90572ef95b7eaf6941b120a2464b4a96e10b3623ec2be86dd2f465b7c89d905728222434b24955703823a7e3cf9424ac93506caf6890512325a54b7097a30afa23ec36e859b2dbe44ec82b9411121a4f5c9e556dfa8362464482857d11f657b4b4a86dd2dc247846dd9467121a5e8c82a95570b365b7c8e593d720ae4f2ab6fc91928362414bd1857d11f654f448a96952dc24784bb782f120aa21746c086dd1b76519c48691692aae4bdc43382452bc2473c339936f2dbe242c1fa95eb0f3a423c48b920d1b6e5922af6d41b0b362464482857d2f4623ecaf6891f10ba1ddc337904d25ee3ad47339062abdb241448c88fb1ff615f4a0d97a32bda44ec1089738abdb2414a0d91e1123215f447d862d0dba3fecaf6890b0d5624341049738abdb506ca7595ed1b754836a0d89052f464c34a478ddcaa7b24143b9953caaab247c79687732aaa4dcab6ec90d0d5618f4b6e55fd921a57ecb4c8921201657f496490f8a57b4afc95e8bc5241a46cc74f57c184225ce2948d2b11f4a4a44be04da38c561af47c251edaf4e2c9c8f654c79b964cb2baed75d298d4b1ea3392c69ecf399c919575d810e0c4c94b54c7a98e45a403c912a9f0f195433885eaaaef506c2cd941b2aee247c7c3975d2806205c7b3575da91e5d74a0d88f9106a55dc48f885d1232368c8ba93412a9a4412baecda31232506cabb891f10ba20d431a975d299a442430d554d906a18d47a0860ea2eb506c48f86351e9651fc33789050c8a1ddc8ba86169b47506cabb891f1f0e368ca0188171ecd368e6d1890d123220d431a93caa99b506cabb891f10ba24642ac84ad260e240ca6688171ecd368e48c941b2aee247c42e8f4b28fe4eac4829681090e240a884d41b0d2a156c3374f87a83655dc48f885d0c6a23e47c389192212368c48a89052a9a51fc87e8f2d102e3d9a878d0f126a95fd67c286772395537ea6f890aaaef18d447c941b2aee5fd49fd96ff12322414bd190930b3644ecba190611e5a4f5aba1d41b11f218d4bfa96ff120a5e8cabb859b0cde24649fd97432fc2478479057e1920a4c348dd875d2fc13c8679095a7122d5d0ea0d957711f218d4bfa96ff120a5e8c849913b0b3619bc9749743122a24647c393fb2e3a5be49a088351e5a0bc4c038f21261a3f849ff8e771c8219cc48b84911206242cb25825b2ad2548409f81bf0c1e393c74486952b1e2494ada88171d29424ea0d859b11f2506c31a97f51232) (ReplayFast.packedGroup 6 0x55dc358892123b643f4996902d013e0284bd691e3a35e0d7c8f157adaf5a1e7448b57ad9b6a40ca8edc6b10d5e561c7a095ed123223ec9c3862d2836166c6d1942f1e5a0bdc48a879d0c1e186448b903b1072546482180591faa2024481858123b652a4b38835f21c64bbaac3d5ed123223ec9c3862d2836166c485915b1b4650bc8f09587235e0d741af91e3122a40b4930966d05ea102489197ad2bce58e448657adab0e57b448c88fb270e242c316941b06be46bc8f1835d122a4984204859b22b6368ca1797ad121a53ac795911caf5b506caf68da322b6242c2cd9587123223ec9c3862d06be46bc8f1835d122a498420491e1285e40b4b3682f522464c3cb3a86b12f5a5d8c08185771faa5be41089342ab0f368cac3890d2bda246447d93870f3e50bca479296abcf57b448c88fb270e18b4a0d859b285e0bd417790ad223a448c2bb8fd52bce0914ba85587ab0e57b448c88fb270e18b4a0d859b1216456c6d1942f23c2519cb1c8dd322460bd4a6a90fd083a40b40b683d907ba17b48f19343102252247bd56398d62519c8ad891911f65eb4bb185771faa0914b1c8102ab0f57b448c88fb270e18b44858da3285e561c48694eb1faa15dca479296aceb028c04d8ff32ce9447694b941b05ea0bbc891830f2ce9561eaf6891911f64e1c316941b0b36242c8ad8da3285e4784abb94670d6224843ce891720660e3cac390fd265a107488e80a301365c0c7f98903292a15dc7ea96f91b5552562cd890b2ec64414a4a81b907b23a149a192c3278e19244039352ab0f166c17a82ef22461e7cbb1512392164b4c77b91232b0e4d0a736c90309c619bc736931aa85f506c7a58085285d368e8f095ed123223eca0d905510ba368cb4a93ed0b364dccb2986dd048a063caee8577122a496c8d791db0bc645fc816926112060bd4041912b220a37fcb56525ba836166c6d1891911f64dccb29818f2d2a4154af6885d2bba2454a6486dd0aee09149f688651b763604805925b12163f742df90212a465b74a36975d2cf1496eaf6891911f64dccb29941b10ba415492d8da32d2a1b742bb824527da5e6cb918f4b1cbe46547ca5723abda506c42e9055123223ec9b9965324b60bd46c08dbb0b36368c0c796952bba2454a6482452e461b74af08865243e472c48691cf1cfe49cc8ff91a325923b8ca9195daa6e7506c2cd891911f6368c9f6969510ca57b49b991af06ba0d7c2f18915091a240c04193fd0d564734486882d27954ff6af6937306ba24546d196952836166c1af91af0bc61234481808323b60ed41a9891911f657849f6890b27fa24349bf8f78a6e7506c9b98f4b2d02368c9bf97f5232b506c2cd88c328d95fd648c890d11f64fb4a479296a6e7506caf69681121a166c48c88fb1b464fb4b4a885d10ca41549b997f52ce657746c089152992532caf38671105a245c8e5946d0f3e4652bfad373283657b42cd891911f6368cb4a886520aa4dec36791cb24725fd45e197931e8251b4777883d278e245c02c89032ede0bdca51929512295e4e3678c1d28365a049bd8bab236624349ea92b1123215dc55e8fad164e4784545867314e63bfc99b8b3f10ce1904ba591cf1b4621746a688652ede2fb48d9890d27aa4ac455e8fad249a2d74bc98bbb240e42dc7918fb11f763c6c5b28fbd176e4a6c82f97bd18aa4a9435c891911f64fb4b4a95ed2aee0bdc17a82ef19de245462d91031ba224329b9d41b2bda5a04486859b123223ec6d193ed2d2a217482a890b26e64c8c6dd82f720160fc448a915f1faa59ccaf3824529925b247a0946d23b62024abc56c9922e1e7cbae515f92322434a0d859b1216457c2bb858126f6472cb6488c328d95b2649086bd0d7e2434af682f7123223ecaf093ed2d2a5b240af908f016a523c94b53fd90ca519c358969927fa3f9c17a82ef1c024b4c77b90a525aa52242f24da3abda246447d941b0b3618b49c38da30dba3f548ad82550422082448697332b725be4a8c91cb0c1e1564afe4dd1a91e4a5a8edc9150c5a506c8f1848d12063d048ed4f79a91e4a5a6d1c9190aee368c7a58f79283657b447d93871ba23d0446191d49ba3523c94b4da39ef2506c9bd95ed123223ec9c3862d0b362174433886520aa55dc8e58da32ca6577410494eb122a45bc485821f247219044908dd1205243aca09835f2992532c33d9450a82740cc3ce89169b47506c9bd859b239618b46d19413235e0d7c7c35413a836217482a94131f7e2452a09d41b26f6368c91c862d0b362194a098f4123aa3bbc41e9369122e1234ad154138d9e307490f8bed28364dec2cd91cb1b4619dc5e18bab123215dc55e8f7927aa4ac47d691b3249a2c9c8f08a8b0ce629cc77f9337167e2d74bc98bbb240e42dc7918fb11f763c6c82a957710ba57b43168fbf18b63e8cbb782f51b0233bc43386412e961ae48e788fb270e35344328b651f7a2edc94d9413220701e404191032712240c6ad8f332cf23b0464197bea827523c94b4da3a8364dec2cd91cb1ef257b448c88fb270e18b442e886520aa242c7df89151b4646bc1af83532992478ca4492610812504a6d1d41b1b463d0446191d49b47506c48c88fb0d9e242caf68dbb07e224846d1946f2582217482a8cef20163de49b982f50aee2af49ea92b11f5a478454594ed1dfe3eac79895771f7e)))) (q (q (ReplayFast.packedGroup 6 0x247c42e94732d2a5d3ca0e890d278e4f2aaf0d41b123223ec74295e127da5a546d1891f10ba57b4485947f287a3f2c48a9713031e3fac02196e120fe41349d6930f2cda54746ea900b2cea597c486879d2fbe245ca0f9762ae27368c48f941b123223ecaf68e852d2a3f2c48a885d121651fc9f69713100e50f4b8695770f3a245c15b8ffb2be62434bf5942b2cea422c81d93c72c3656bc9ce8fd5120655e47a482f325c9422eb8695ed2836368c48f885d28fe246447d8e8527da5df2bf5d41b123223ecaf68da31d0a5a549f6890b2e1a3f2c48a891f10ba1e7448b82b71ff657cc486947f2e265e8cbf5866eabe7247ca0d885d28fe5c4c4038811273657cc845903b2f464e74b3a942a9ff73f2c48a8917056e368c48f941b123223ecaf68e852d2a2174485947f27da5c4c4038811287a5c3412281b9041a3fec83f9405121a50ac9cd941f2cea4b4c81d941926053f2ea0d8da3123e217448c88fb2ed150f6a0d8da3123e2174b8693072f464d0caf6947f123223ec74295e127da5da448a943d02be3f2c7f59661228150f6a0d8da3123e217448c88fb2ed2245474293ed2e1a57b4b4a947f2e261e7448b82b7268650f4b328317070e56049ce8903219a441485e946caccb368c48f941b123223ecaf68e852d2a2174a3f93ed2ed22454b89880710225c349a19613121a5faeb4a977d2fd642f685e9664a87b368c48f941b123223ecaf68e852d2a2174a3f93ed2ed22454b89880710225c341228f85287a083c4869685258550f6b4a891f28362174a3f97131022201c9a19613121a50f49e38e812fd61862b86c59b2835431648f885d11f64314b8685e32a761b72b02c20d2c0a2432742ce852836368c48f885d2bda246447d95772ed250bc48a859b0c5a4e1c9248917056e5c4c8d796031d3d5c4e48f885d218a5c4c93552498f3a2462742c90d2bda506c6d1891f10ba51fc48c88fb2ed218b49c389150f3a245c15b95f32f463a141c39249218a49ae9358f2d21f93a16abb941b1b46247c42e891911f65da448a95ed0c5a1e7448b82b70b3651fc74291d52076586ca3c92492d0660c486251d5a836246447d8da30c5a3a14af693870b36247c42e947f23aa232c30b94d304225eca742c59b123e217474292551f1a4f72af9c59b123e217433786470c8a3e349eec59b123e21749d693dd278e4e6ab09cfff2c2620b446552979e9602149834da3abda246447d941b1b4650bc94b95f323c25a5436e8f85031e166cb078f4128da20f4a309664ac1f0914af689190aee50bca479104a3c3478448c88fb283657b494b95f31b4650bcabb960f1e82166c316965323aa3bbc81d883d1072586c48b941d00b24354481891529524da2b07d1e1123223eca0d95ed252e57cc6d1942f0b3618b4b2986dd0aee583ca479104ac1f5814b0751e1923223eca0d95ed252e57cc6d1942f23c23d04a7596951f0a063c2cd911b2cca20f4a30d4a928c153ae8f095ed1216246447d941b252e57cc6d1942f2aee166c31696530dba53ac2b78581121a59c48b7879d122e0164b25941f120640eca9794a921aa17bc4048914ace3506c2cd8f410422183c30c8eef0f3a3a1481d8839122e435402c89150f9e1f2c481967125ae48228f0d5ed1216246447d941b252e57cc6d1942f23c23e9cb4a95e10dba3e142bb8245031e166c882912b2cea37fca15932d261e374c48a82f5215a40b4a648ef7224624342f18da520160fc476e8813211e43e49cd8eeb1eb13e9eaf6891911f64a5caf98da3285e18b436e85771f4e523c8824fa7923223eca0d95ed252e57cc485965329d6243431686dd0aee166c6d1942f23c255dc10a8211047a1e747429343122e598c81d882d107254649e390d5114624543e192d71f4e3dfca734fa79eb253247d38f03029217bc15a902d25aa4984b36930f05ea3fcc8cc966925a54b6e17b92daa52f57b448c88fb270e4a5c7a095870d562434a0d95ed1b4650bc8f0891911f6166c316909528da20b441e8839122e250c02c8903295259940b69673294e43f448a9369283a15dcb1850958c5a506c2cd92971e82561cabb91d51dde40ec41e8839122e408486a891529920d7ca0d859b0c5a4a5c7a08da32bda50bcac38eef23aa20e4810903b2aee20f448b90d5122a532402c89030d722484b0183cb071e0e5c14d94a926d23c34a0e909525060f6cb7a5297abda246447d93872b0e1aac4868da32bda50bc48c879f291e4a5aac3d41b2bda368ca1791e1123223ec485859b0c5a4e1cac38f4123b651b46cb903b105a20f430c89171d12250c02a8059120652a4b32816d031659cca53940121fa4c3c8cc856f0b02245417a809f1e1250d497e962d2632394493b9610a3b7561caf6891911f64e1c316890b2836368ca1791e123b62434be590fd205a478caf6890b23c2246447d93872836368ca17958723b62434be5932d0142027c87e8d95205a3d04316859b22b655dc8ea8619207620f4b3296030796245cb8082b5241636d402a8e6d2f4a24843cc913f2052453489691bf01da4daabe5c9190c5a506c47d95ed270e53ac7ea85771e82166c6d1942f23c23cb417b82f5122a475430c8eef207620f448b80592f96240c9a194a91d02599496b93c706be17bc8718ee92411476eac395ed123223ec9c3862d2836242c6d1942f23c2) (ReplayFast.packedGroup 6 0x166c7c88617120a3bf48b5866f122a3a04a36890d0bfa1a7480a88cb2916240cac0879d123151b6483941b0b36063c7c889051d1e0844b4a916b122a3bf4337946d2bee4feca01980727ae24649ff8fe11cce240ca47879d20c65b9448b8f111d6a559c12d9169209a431c97f55f7abee241a7c8c9072836166cb4a911b022657dc94b8113121a3e4410a82112cc552aeaf695f7265252acb6092d111953dbe7b7931c9f8f19247e34edd8bc617b476e96409d1f242477e93069d273a4c7474e798446087ca205581922e0c5cac04dd3a07e374a895c75d2d8d40fe48c8113120a500caab891ea11b0c5484652919e9602148e5554babda243c984905711955106b60891f2bda243ca20941b1216243431e89192a96044c482929120aa219caab941b2bda243c08989051dfa4fec48c87912d8d552ea20941b1216243431e954b207e4d0aaa5d54b123223dcaf6890f0422415c895931ea07f40fc482954b2bda243cb60891f2882242ca0d905510ca39e4a2a93292d2a20d4bce818f2da139e6a0d886710ca2464af6890f2882242c486863d1cf208448e58ec50f2240848174e79a83657b4b60931f2a964c744339055207e246447b8e792016505422088c728b940feaa589192bda243cb6094412836242c486863d207e4a44108905510ce4c7cb668e792016477c3c89192af3b2434764939aa5233bf433756db921a2384451844d2db5572e486844b1242228c47195caa07f3bf4aca554ba836242cb6095ed121e307ca20890d0c7a552c4af821504222d946ad8bab1d9a40fc8e589051516415443288672bba4a4448a979d26525a540c794c9299616fc416939aaf3b247c82a95dd10ce2194486962b1216353431e8beb17865154762979d2042408c9a590912a7e5764817900b10f617d475f8abd264224848e48ce31f5a0d7c9468b3519de3ecaaa5d41b12165b0448f95ed121e5104486863d2a9643fc48a931f27f6044c48289191dfa19bc82a886510ce555cada96172d8e402ca2a88a921a143fe487931f0226499c48284971ba54356af6890f207620f445f891721aa245475c931eaa97506c48596c1123e57b44879441121a5a540c7912b207620f441688392a16408448a954b120a044c87f955aaa97506c77e954b2b2944aeaf6890f031e5a54a0d890b2d825104486863d28da576c2fe912b20aa541c4328915208640848e695dd1db224149a2850d0a02418c48c512bad2a57b44879441121a3d14307818f2836242cb60891f0c7a19bc7a58efd0ab2241408996cd220a44ac7f692db1206118cb8584f92c0e3be448a955b2856402c89352dba5b638dab60d5ed121e5104a0d890b121a18f442e93430cde08447a58efd120a044cb66931f2d2a5b0485d939b0c1e51b4408932f08ca15648c154418b36506a6e9d41b27f6044c9868efd12093b0e7618ec929b5578e62895e2ad9b1aacb6650ffa01643faa12c79f28493b36766941a9d33138474c4e698b36506ab1bc527120a3cb47a59636af3b5e744854e8b9d162482766cefd1d993a6674c8e68aebb5d744835135a26a2412bd4d7a9124155563bb9554a8fb151ca3e5335a66a24326eccdd91ba5503e2cd941aaa5f22fca975483a906506a7d2cfa5281d55b68d9924ca89f513cb3196952c2d57deaf6941b041257daa17c20929f146167a0948f283646147c88917285e06f4ab68904af470844af6941b2c2e4c7ca2a903112324fec08994030f321e4448297a325ee5b1c485932725a248b4a2051ed890e240c48b80591d9a4fec17882eb123215cc98b9169121a166caca4ecd841224342cd95949dfb139c77e4e9d91963a747664efdaf46241a796cf2d1231587e33c91baa5b7241404192da9d73506c0898eb912094c9e4878223264d3ece62d8fb11f763c6c7d9961f1776481c85b8f231f462d6c7de8bb72536417cbde95c325423bf4a6d91ed1f915106a208920af8b314c6258c672f89578e6328c632bc6312a85ad0b5254d3dbeaf68f6f120d4e0648f82ef270139a64868e69245a486c99f4fc9922a316ca9b8fc8a3872fac9588fad1f66587c5ad8fbd177a2c9c59e8b572c7a2ee495690b71e46470c85c8f1b176a4abc82f97bd18aa4a94ae1890b178a53b49f58eff25313aa6754890aab0b56148045335a66a4dba7f2c79f123140268048fe4ab0b17fcac255c398aa570a91dc9090b4a48ea9d6c807113a4eb443595189eff18f448582231efd3a1634a869d23454cfe323933eab9724848d1884d2b95368e243803f12054236049908cabdb246447d941b2bda368c48f885d1d0a5a549f695e128fe51cc0c796731f0a41b4486941d041a3facb7d904d0cea5a94337935920ee418aa0ec9191d0a506c6d1891f2bc223ecaf6885d28fe4fb4a0e56a5a8e657b4a0d85a72d4a3a146d1891f123223ecb39885d28fe1e7448b938522662452a39d473121a506c48c95ed1b4657842cd891f10ba51fc74296952aee23ec9f6941d218a46bcb029769122a1e7448b82b721164f2c81d882d2c36590c83f9445205a52bcaa380d701c2096483793f4a117246447d941b1b46247c42e95e10b363a14b4a957727da57b4a3f941d2c0a422cb0d96431f0a3f54a9d9730a8e7368c48f941b123257b4af0859b10ba51fc74296952aee23ec9f6941d218a2044a3998292c364e6aa0ed41b0b36)) (q (ReplayFast.packedGroup 6 0x5e6c77e946b1d0a472a952d5ed183e243c1048beb04222eac5b2890d2c563cfc5dd941b10ca217448f895f2652585c2cd97b92d4e576c8e391cd178a481c85b8f231f6242e478d939b1d862cd4bc28b5b1f7a2edc94d905f2f7a315495295c3254217c488d8e4f1e8a33bc48c92cb042a356caaa8d4d20aa245462d90032a6e24145458c4f29da4e0417a8fa518c62c9c63d8b3d27d65e9c6258c5f1eb240b424692d5090612544818ef73022020cb22930f013e028490783f112424b0445193b3251a3a2c95a918d108e34b2907d5ed121e064c0c6941b10ba415499083bf07761e749074f5985ea33bc48c8d5b0bd23d647748ee32cae4bbc87a8917190653841f890b3289a524a965d5ed121e257caaa941b10ba247c82a92cb2d325dbc8e8835d122a166c93089191dca4ca42f14ee5a83657b448789210412243447188a32016217448f886510ce5154b9d8f7d0f823b948675555917a2464a0d95ed121e217448f8f2d2d32402c82a92cb12424304bb788652d4e5554104895f121a228c3ce948f0f921efc48b973b231a585c99483bf0776520c1ae859b227a24549cd962d24c24bb2aaad41b2bda243c82a88652d4e555485d89051d9239a408994f929a24e6c48650bba836217448f95ed121e3cb4860976f10ca4154aaa91d106ba241448a8e690226498498e94d1249e17a2a17d42f121d5a9eaf6890f2d4e506c2cd88bf2176415c46193069dcb3b9497750bb907a245c41a95ed121e22fc85d941b0b3620b441c96a720764fec089895f021e045c75c8919120a435448a94032d2a063c0c6929d27fe3cb4bb795a71dba19ba9ffc917056e24149fd941b261a4ffc7f095a71bba240c175894301e23fcc12d91e6a8070d747c88914a17757b4487891f2176500ca0d811310ba2464479904d2d4e4fec97b8eb5281e19bc7339062a177247ca0d885d2d4e57b448790bb2fe55a9eb5395ed121e506c77e89050226505c41c882d0b3622fc7659695031e48bc486923d123e2174ba793431ffe4eb4b1b8edca47b57b4b53922f121e20e441688bf107a245c7658193031a063cb4a941b0b363bf448281131e9640ec91e951907e253f4a36979b2bf6480c1df82f50bc6558ca4c94a921460c3c481943522f948be487941b1dfa2414089942eaa3357b4487941b1dfa241408996a7107220b445f883d122e3b2c0c796950b363d2c91e89192a3248bca2a8f6f118651b2917c90d1146506c91793af29ce1eb48314ecbabda243ca0d8efd120a044cb0b931f28aa39e410c92d112424ebc91794e71d962464a36886720513b2e765891f202a3dc2a0bd5ed121e506c77e8905022642eab53d5ed121e5a9c0898905282e48ec485903b28b65a540c7883d281e20d4a1656a7a47657b485d890ea8b720d4af6890f282e510410490d4a82f48ecaf6890f28820824485941b123e40c4a0b89051dfa516c8ec93fb28062464b538fe920c5516e48f941b10ba57b44879695031e166c337863f107220b445f901528b548eeaf6890f2476044cb13944104123dba91dc905281e230c7475627abda243ca2082092c4e063c98f8113120a503c4618e8eac4f506ca2095ed121e40c448f88352c4e08244859239281e48ec98396e3117622cca85890521aa247caf6890f1cf25154a0d9695200a4c84a9793c72056468aa85d5ed121e5104104890b2836044caee931f122a5a54416950aac4f57b448794410412242ca0d8f4b1dfa2414089931f2d2a063c41e859b107220b448b923da47a542ca549626a8db57b44878209121a0844a0d946d289e20b441c891920825464451879924aa515473c93af1c9a536292ad46d289e57b4487883d122e20d448c82150412243410890412a321e4492a8d4d1fca2af43cc946f11462f1460f8beb17562d94b158f3f17765104a768a8b1f4a20b441c94db249a2d6c7de8bb7255a42dc7918b271a5a40ec7d890b91e36356cbdc8b35167a2d5cb1e8bb5255e417cbde8c552b864a9495093eb2f4e578c63d955b25824a348e98ecb27664ad4880955119de470a880d063205244028e9d5ed121e513cb0b818d0326044c994946d107a245c48c821504122434a0d8211208254643c892550f323f94a4788a3107240eca2091d3283e410c786864526be4c247a5930328fa039406f82f5265a372c8cc9357056a4f049db51019a5a3b2c43c93b3231a4ad4880929d122a316c6779398a4ab57b44878211041224348208839042a4954b0990252759556eaf6890f041251041f8944f2c2e06340c997b902264ca4486821128da4104a8c8fe5107a245ca4788a3123220e4416903b2ab624548a5954b1bb23e5c9818f392ade531c77b554babda243c104890d042a044ca0d8f4b0106552c48186451efe123496b8f5aa29757b44878209121a1e643c882112082510402c941f120620248a5848d20c6442c81485e92e5a1bdc7ac933d014a428a7cbcdd907e206340c993032ade3e5c22c83b5076e5354b4893009f2f4c0c6ec83f11f2e38b4a63c2f5298e4b2aa27d46d2bda243c1049441121a0854108944ea8db166ca0d4e81a0c624628b5c9210f62539a7c8c9051dfa54f2994d6950c5a4ca2a49d49312155e8e2c88f44a95752ac48c879f2f4552aea55941b223615747c857a39f22241ca0d8113120a3bf4bd197f29f23241ca0d9695031e) (q (ReplayFast.packedGroup 6 0x4b2eaf6890f259651041048e9b28363d2ca17937b0cc2217448f95ed121e4b2c48594410412219443390552d4e064c0c695db2522044c087823f207e374c48c890528065fec6f48fe125ee5b1c248847f2a7a5dbc6c089030a1e3c4c48a82f11dee45a40d09371039e004c006813f1246561478495d126dd4a46a0d8f4b285e4dec42e891f2bda243c965890b2882082482a931d252224541ae95dd1b765dbc7968fe8a5232464af6890f28363d2ca1786612d4e4b2ca2082090cb64deca9e92912ef93d2eaf6890f25965104104941b10ba4154b538f4b1dfa2414089931f2d86446c7a085592eba24643ce89169d373a6c98f542fa85e57b448792cb28820824485941b10ba247c43290552d4e48e487f891529fa0d7491f976f1b020bc448c916928aa585c7e694e30b36472aa71cfc70caa18f49b795db0c06538aa2ad41b10ca219caf6890f28aa39e487850ffa8364b2c485942f2bda243ca20820910ca219cb5390ff0b36063caed91cb2992532c32086790cf619c477a9267263a39e4a2f8918a4cf499cc0354fda596242ca0d9239175650bcaf6890f2882082442e891f10ca4154b53891518ba0d74aee8905247e53f48e595951f8e47640c9911b031a063caed8f411c9e36eca35891920522484992961f0922368c23f8487120646cc15b95a704b65fa4796927322d25fec216933527063bdcac285f302f64bd41c28925001a367c94e8f09088a248c0879338a3674b2caf6890f1b76242c8d9818f166a4154a0d885d123e0d74490932510ce2464ba592cb121657b448795dd120a46dc5449441041235348468d5b27aa3b02b0fd61f0bd94f56af68c1f17da4b2c5e1890b28824f549588eff1f5e55b45b2978f1776481c85b8f23164e2cf45ae8fbd176e4a6c82f97bd2b863ec47dd8f1b1f4650bca0d886510ce245c64090e7157a4cdc85897cd176a4afc95c97a72bc633bcbac92a32f8a4fdc9c797831df140a6a0d92cb1216415442e8867247e5774482891f247250bc43288e32052429c91988dd1142227c75491931df2473476d933ca46721f483150a7a836472c482835d2bda243c33990a70f3a245ca4792332b4e47b497b546ba8d63b5c91b4dbbabda243ca0d885d123e0d7443394551cf236ec8058919116a517a8ecd41b2bda415442e88672596243c48a923f2bba2414485886523b2515473c89211d02464c77c887d26a2408444f891928bf2484471945ea3b34b2c48595ed121e506c42e9055122a577448288672882082491f91d912324fecbcd912b1df15e6e3c88918a11b108c8469272a9fb166ca0d523fabba2414485859b247d50beaf6890f2596510410496951d364c7a740c79112313ef65b28fbc9d374b2c485941b2bda243c08989051dfa24649fd885d123e219c82a95572d8e3fa474d8e80a1e323dc8788920a597506c42e891f2bda243c965942f29fa5e6c9fd811328062462a17c921285e238c48c542f923257b4487941b10ba247c82a942f27f6044caaa94032641555645a900b2bda243ca17811327f65554b539045121e5154b0b941b120a3bf488d859b2bb6393c97b930d1cee39042488e8b231a3a4c7fb5045a01657b4487942f02264fec49095552836219cb53904520524114a0d89051dfa243cad092f71c82124491682192c2e446c2cd95db1c9e3a2aa17c921259657b4487941b10ce5a9ca17931f263a2434a2a92d12b6a402cb9d97d10f5a3a648ee941b22363d04a479316ab6b57b4487941b10ba247c965931d25a2515498f9695285e2434490886520aa5a9cada9203122a063c2cd97a32bb64e6c2fd85f10bfa3a8c8b5924f0f6a4792965d5ed121e08244868b65042a356c1088bab12be506c42e891f1a9a219443390552d4e307c96591af21825ca4bcd89212582228c946891911c61e443cf954f157a515436193292f72166c5e2939b1e8a2cd476193b31006528c4048d2d120a2a2448a8c5d256a5ebc17894f6a5974b2caf6890f04122434a0d885d123e219443390552d4e307c48c8cef238e515473c823925a224843ce88e3122e543420495cb1efa5b6c819550d9cf224843c89455123e506cada9321122a316c1a9835f2a1a53d4b1589051dfa396424b91baac5708245f5821117562d94486962b1e7e2eec59a978516b63ef45db92ad216e3c8c7d890b91e36085449087912ba63d343cf8abd1a9a356c960928d28de1e7448f941b29da4e0417a97b525623eb45938b3d16ae58f45da92af20be5ef46278c63200618c469692b52f8a5e9c95c93eb257a2f1477f8ecd1515400eb158b3525623eb45938b3d16ae2d9479f8bbb2f0a2d6c7de8bb7255a166c490946f1f6242e478d939b20063b24a738a8b239a40a477f8bc51e164cdc85a8ef6a38f33bc48c92cb2bda243c104890d2c562fac5b282151ab608445d5895f2836217448f8d4d10ca219c82a96a7183e585c99497b90b36576c7a28b35238e47345e28e8511c623dc49091c907e24a34ada89152006241454594ed05ea3e947b48fb29d0b57b44878209121a506c432885d123e257c99496170b365ee4b53939b12324b2c82a8e85122a4a94801900b2e5a2414816848d25aa4e0417a89031dee020c987809f0142483a742d5ed2f72243ca0d885d123e585c2cd96a72bb6257c99492cb04122434108886520aa0bdc1ae95b5120a) (ReplayFast.packedGroup 4 0x24643cf8907123226ccaf6890f28822414a55891f02264b2ca36931f2d4e1e7448b948f0f3e520ca3f9104a8835104af6890f2596506c2cd8e8f04223bf433796a712323f1c3cc879127f64c7498f94d12efa183c94b91852376411c84c53fba8363bf4965859b288224647e3879d2d4e232caf6890f0cde4fec0898eb9122a3f84ac089029fc31e442438fe11ece44d27e3c9b31231510648c941b0b364b2c7478efd0cde51047e395ed121e243410c890b0c823c44a0d859b2d4e50c4b4a860f25963a3c77e866f28823f1caf6890f047e2434a80890327565092a18d5ed121e506c2cd92cb1d1e3bf433794411f8e243410c890b28620844818891f263e24649a4890302264fec3208f1122d2555c3cc96c6a2d357b4487821107ba45a4b724f119e22418aa20d5ed121e0844b5388a30d3e1a7449094412bb64c9a7e3d41b2596166caf6890f1d1e084498e941b1dfa4b2c2cd866f1f8e57b44878e8f042247fc88c969f121a5a9c9fd8113123252ac7c8891f122a585caed817d02ee0d74c0a88e32f520f6c9ab8d8105e245a2c0ad2cb283652ac48f8f911dfa166c3378fc71d1e5a9cc0a8903090e3f848dd95570eba399c1ea8e9cb02b2454a55891f06ba57b448782110f3a245cc0a82b72efe49caa55d2cb2d4e57b448788f32955)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000020000000110022000000000100020001000000000100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000020000000110022000000000100020001000000000100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000020000000110022000000000100020001000000000100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 96, 113, 128, 169, 173, 184, 188, 221, 253] 0x2000000020000000110022000000000100020001000000000100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ false
    have hv : Q7.OrbitH7.ext p d 110 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mpr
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
