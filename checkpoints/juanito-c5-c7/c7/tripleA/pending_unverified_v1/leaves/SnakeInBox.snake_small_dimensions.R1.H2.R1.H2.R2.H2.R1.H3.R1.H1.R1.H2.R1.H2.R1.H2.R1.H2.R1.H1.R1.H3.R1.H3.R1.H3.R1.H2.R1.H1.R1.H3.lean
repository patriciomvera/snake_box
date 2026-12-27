import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023fc708df)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x108e0a264)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xdbdb024a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xc5d84306)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11ee36270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf1ddc3b6)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x161ebc296)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xba56d2d8)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x112e1e26a)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe5dc4386)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x149e8c288)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd2d9e33a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12a64d276)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0xfb5ef3dc)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x17e6f52a6)) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09402803) (leaf 0xb4561234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10ce12422)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdfdb836e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xccd92242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x124e42274)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf6de625a)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1622844888f) (leaf 0x16fed829e)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xbf57723a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11862926c)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xecdd2254)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1546a128e)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd75a7248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12fe5827a)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x101dfc260)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x158880)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 66] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 72 [71, 80, 88] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xb155b2b4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10ae0e264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12681c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x140850)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xc958b240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12163b272)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf4de2258)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x168eca29a)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x114e22442)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe95cb252)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14fe9828c)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd55a3246)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfddf425e)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1857032aa)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x11b886)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x10315d) (leaf 0x10f617268)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1438d6)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xd0599244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x128649276)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf8dea3d2)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x1776e72a2)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xc257d23c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11be3026e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xefdd8256)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x19226444887) (leaf 0x15aeae55a)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd95ab354)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13e84c)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x105603262)) (leaf 0x1f23644c859)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x2bf)) (leaf 0x1c236450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 27 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x119802)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x109e0c264)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xdcdb224a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x108177) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc7d8830e)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11fe38270)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1656c3298)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xbb56f238)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x113e2043e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd45a1246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12be50278)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xe214424811) (leaf 0xfc5f13e0)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x181efc2a8)) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0xb5d642c6)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10de14426)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x104a07) (leaf 0x141e7c284)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xced96242)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x126645274)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf7de83ce)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x1736df2a0)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xc157b2f4)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x119e2c26e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xee5d5254)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1576a7290)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd85a9350)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x130e5a27a)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x103e00260)) (leaf 0x1f23846c859)) (.fork (.fork (leaf 0x13225c4a819) (leaf 0x2b7)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨⟨(up h 76 [75, 74, 12] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10be10266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdedb636a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13b66f280)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xcb58f240)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12363f272)) (leaf 0x1fa3b47286d))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf5de4258)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x16c6d129c)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11d80a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11662526c)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xeb5cf252)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x1478de)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd65a5246)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12de544a6)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0xffdf825e)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x1ae2644b887) (leaf 0x15787e)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb85692d0)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11161b268)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe45c124e)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x144858)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12964b276)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfa5ed25c)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x17aeee2a4)) (leaf 0x16e25c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc3d802fe)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11de34270)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xf0dda3b2)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x13222442809) (leaf 0x15e6b5294)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12589a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x133e6027c)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x106e06262)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1fe3ec5f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023fc7c8f7)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10960b264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xdc5b124a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x105177) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc6d8630a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11f637270)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14c868)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x11c888)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x11361f43c)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe6dc6250)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1458da)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x123896)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c848)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0xfbdf03de)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x13225442815) (leaf 0x1548f8)) (leaf 0xfa1d41e835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0xb4d622c2)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613424)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xe05b9370)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x142854)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xcdd94242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x125643274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf75e73cc)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1706d95b0)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xc057923a)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13783e)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xed5d3254)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1488e0)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd7da834e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13065927a)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x102dfe260)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b3)) (leaf 0x1f23a43c869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(start h 1 (by decide))⟩,(cycle h [52, 60, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xb255d2b8)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x133836)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xde5b524c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13a66d280)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xca58d240)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12263d272)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf55e3258)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x14e86c)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xbd5732e4)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x115623444)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea5cd252)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x150e9a28c)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd5da4246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12d6534a4)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0xfedf625e)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1887092ac)) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb7d68236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x110619268)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd159b244)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x128e4a276)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12e82c)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1528f4)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc357f2fc)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1388c0)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf05d93b0)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14a864)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd9dac356)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)) (leaf 0x2023e474879))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x105e04262)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1b22844c889) (leaf 0x1622b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 11 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xb0559232)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x10a60d264)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xdd5b324a)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x10c177) (leaf 0x137e6827e)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x120810)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x139842)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf45e1258)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x14d86a)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xbbd702de)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x114621440)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1298a2)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14685c)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xe218428811) (leaf 0x12f82e)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb6d662ca)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10e615428)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12789e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x142e7e284)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x122814)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13b846)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf85e93d0)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x151872)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11e88c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11ae2e26e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12b826)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x157ea8290)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd8daa352)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13165b27a)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1318b2)) (leaf 0x1f236464859)) (.fork (.fork (leaf 0x1422644b819) (leaf 0x2bb)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨⟨(up h 76 [75, 80, 12] (by decide)),(start h 5 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x11a884)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10c611420)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13be704de)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x121812)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13a8c4)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12d82a)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14f86e)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xbe57523a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11762726c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x153ea028e)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x124818)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13d8ca)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x130830)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x16e2644b817) (leaf 0x18c7112ae)) (leaf 0x1f23643c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 29 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(up h 75 [76, 91, 11] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xb956b2d4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13583a)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe55c3250)) (leaf 0x20230458841)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b87f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd259d338)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfadee3da)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x1538f6)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc4581300)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11e635270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xf15db3b4)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x15222442809) (leaf 0x14b866)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13466127c)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x1328b4)) (leaf 0x1f636c6989b)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1f23a46c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023f47c8f5)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x108e0a412)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x104177) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc6585308)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11ee3646a)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf25dd3b8)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1626bd296)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x11c808)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11361f26a)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe65c5250)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x14585a)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x123816)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x10716f) (leaf 0x12a64d498)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0xfbdf025c)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x154878)) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb45612c0)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10d613266)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xe05b924c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xcd593242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x124e42482)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x19214424809) (leaf 0xf75e725a)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x1706d929e)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xbfd7823a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x118e2a26c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xecdd23a2)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x1546a1540)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd7da8248)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12fe584ae)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x18ff182b0)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10ae0e41a)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12689c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x1408d0)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc9d8c240)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x121e3c272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf4de23c2)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x1696cb29a)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xbcd722e2)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x11562326a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe9dcc252)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x14621441803) (leaf 0x15069928c)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd55a3344)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x12d653278)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfe5f525e)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x13225c49817) (leaf 0x15687c)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb7567236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10fe18268)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xd0d9a244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x128649490)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xf95eb3d4)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x152874)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc2d7e23c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11c63126e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x15b6af55c)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd9dac248)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13e8cc)) (leaf 0x2023e4748d9))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x105603404)) (leaf 0x1be3746d8d3)) (.fork (.fork (leaf 0x13225444819) (leaf 0x63e)) (leaf 0x1c23745089d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 2 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨⟨(up h 76 [74, 68, 12] (by decide)),(finish h)⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119882)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x109e0c416)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xdcdb2362)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10a177) (leaf 0x13766727e)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc8589310)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11fe3846e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf3de03be)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x165ec4298)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xbbd70238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11462126a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x129822)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd45a1340)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x12c651278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x15587a)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0xb65652c8)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x10e615266)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12781e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14267d284)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xcf597242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x126e46274)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf85e925a)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x173ee02a0)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x11e80c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11a62d26e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xeedd63aa)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x1576a754c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd8daa248)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x130e5a4b2)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x131832)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x1b22844c897) (leaf 0x2b9)) (leaf 0x1b23244c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 76 [75, 80, 108] (by decide)),(start h 4 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x11a804)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10c611266)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13be70280)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xcbd90240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13a844)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf5de43c6)) (leaf 0x1c234464891)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x16ced229c)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11d88a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x116e2626c)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12a824)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15369f28e)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd65a5348)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13d84a)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1005f925e)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x1578fe)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb8d6a2d2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x111e1c268)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x128820)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd259d244)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12964b494)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfadee25c)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x153876)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xc458123c)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11de34466)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db256)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x15eeb6294)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdadae24a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x107607262)) (leaf 0x1be36c6989b)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023fc7e8fb)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10960b414)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xdc5b1360)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc758730c)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11f63746c)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf35df258)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14c8e8)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xbad6e238)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x10915f) (leaf 0x113e2026a)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe75c7250)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd3da0246)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13c8c8)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0xfc5f125c)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x1816fb2a8)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 3 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 28 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0xb55632c4)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x10de14266)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xe0dba24c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1428d4)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xce595242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x125e44274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf7de825a)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1508f0)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1378be)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xeddd4254)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x156ea6290)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd85a9248)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1306594b0)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff260)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x2b5)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb2d5e2ba)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1338b6)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13ae6e280)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xcad8e240)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x122e3e272)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf55e33c4)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x14e8ec)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xbdd742e6)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1368bc)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xeadce252)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x18a23444885) (leaf 0x14785e)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd5da4346)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12de54278)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xff5f725e)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x188f0a2ac)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb8569236)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x110e1a268)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe3dc024e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd1d9c244)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x128e4a492)) (leaf 0x2023c458871))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x17a6ed2a4)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc3d8023c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11d633270)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x19226444885) (leaf 0x14a8e4)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12581a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x106605262)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1b22844c819) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10a60d418)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xdd5b3364)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13866927e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x120890)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x120e3a272)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf45e13c0)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14d8ea)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xbc571238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x114e2226a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe8dca252)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1468dc)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xd4da2342)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x12ce52278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x12f8ae)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x13225c49887) (leaf 0x184f022aa)) (leaf 0xe21a428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x11b806)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x1348b8)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x143856)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x122894)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x13b8c6)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0xf8dea25a)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x176ee62a2)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc1d7c23c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11b62f26e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12b8a6)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x15226444887) (leaf 0x157ea854e)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13165b4b4)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x104e02262)) (leaf 0x1b23244c859)) (.fork (.fork (leaf 0x13225c44819) (leaf 0x2bd)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨⟨(up h 76 [75, 68, 12] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0xb3d60234)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13e6754e8)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x121892)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x124641274)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12d8aa)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x14f8ee)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xbed7623a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x117e2826c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xec5d1254)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x153ea053e)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x124898)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12f65727a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x1015fb260)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x1ae2644b817) (leaf 0x18c711620)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 107, 11] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xb9d6c2d6)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1358ba)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe5dc4250)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x14968b288)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd2d9e244)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x129e4c496)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xe21842884f) (leaf 0xfb5ef25c)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x17def42a6)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc4d82302)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x11e635468)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf1ddc256)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x15226448889) (leaf 0x14b8e6)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xdb5af35c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x108609264)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2023f4708dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c052876b1a120f946908d0a9a9335146a48d589a9b35246a688d69a8b35746a288b49a9335146a488b89abb22b44578d5b9ab61d9c1e183cb0eca022c3b14d5b812202143b183c50ec9356646988eb11da350c4664d459a8a34fc4524d459a8a2fdc44a4d459a8235144424d419aae35044394d5790d621b46aacd550ece0e743b44d5580ce1d8c1cc87689a9f354c6a789589aa7252c68f894c9a9f353c49d89489a9f352c6a789389a9724ac68b892c9a9f353c6a48d4d124e24a448889131a9622dc46b8bf51212354647b87bb11f12fd65fa88ee9a97244c48888ad0f6a22ba6a6cd491a9a22f26a4cd491a7e229a6a4cd4917ee225a6a4cd451a92221a6a7cd411a9d35166a08d4510e935066a08d1310c135066a08d111a7a212c4268843108a20d4410881b0f2e20726a7cd4f1a8a35246a68d3f17ee243c5fa88ef121a23e447b8875110e225c45388bd11ae22dc45c88ad115e229444a888510e621ac43680c908421d9a5facd4d1a82344c6a28d4917ee34fc6a18bf51a8e22ec42588d510c223c443a88d1110e22dc44b88a69a9b353469f88a89a9b35345fb88989a9b35246a688889a9335146a488789a8b351468988629a8b35046a288509a8334446a088369a2320bc68888309a8f237c6a388dc9a9f353c69f8bf71a9a35246898d4511e623d446e88df1a8623545fa88bb11522264444887910c6213c6a3c8430f4221125fac8df11ba22b43d988ae9a87237c46e88c30f6e23126a7cd4f1a92353469f8bf71a26350446c88db118623146a1886310f2222444c88a9117622f445688af114e225c443887510c22fd441b884b1086211405583e70ec92fd64178bf51061350e6a28d41109e2144422883718d620c26a7cd4f1a7e2fdc6a68d491a2635146a08d3d117e230445688a91132222443b887910d6218c4278851108620e4011881b104135266898d4910c9344e42c8d1310b5353e69f8d4f115534fe44e8d1d113d353e5fb8d4f11352fde4468d15111d353e6a68d4f111535366a68d4910f621f4435886510b22fdc42d4d4f9a9e353443f4d4f9a9e34fc4344d4f9a9e350c42b4d4f9a9e351c4204d4f9a9e352c4164d4f97e22fbc40c4d4d9a7e35244334d3f9a8634fc42a4d439a8e350c41f4d479a96351c4154d4b97de2fb440b4d499a7e35144294d3f9a8634fc41e4d439a8e350c4144d4797da2fac40a4d459a7e350441d4d3f9a8634fc4134d4397d62fa44094d419a7e34f44124d3f97d22f9c4084d3d97ce2f944074d399a722ec269dcbaf1a731de45d64d2d9a5a2a6269bcd2d152d34d66968a949a6734b45494d319a5a2a42697ca8f1a5b1dc45464d2b80121f8c0054d2980121f840054d2780121f7c0054d25800a1f6c0034d23800a1f640034d21800a1f5c0034d1f80121ef40054d1d800a1ec40034d1b80021eb40014d1980021eac0014d1780021ea40014d1580021e9c0014d1380021e8c0014d1180021e740014d0f8ef61dcc3c54d0d8ef21dc43c44d0b8ee61dec3c34d098ee21de43c24d078d16002a682c6890015340e337800a9a0319b40054cff8cd6002a67ec669001533ee333800a99f319940054cf78cc6002a67ac661001533ce32f800a99e3196c0054cef8cb2002a676c657001533ae32a800a99d3002c329800899cf002c328800899cb002c327800899c7002c326800899c3002c325800899bf002c324800899bb17f40034cdb8bf6001a66cc5f9000d335e2fb800699ab17d40034cd38be6001a668c5c9000d333e2e38006999b17140034ccb8b86001a664c5c1000d331e2df8006998b16f40034cc38b76001a660c5b9000d32fe2da8006997b16cc0034cbb8b62001a65cc5af000d32de2d68006996b16ac0034cb3800e16a40024cb1800e169c0024caf800e16940024cad800e168c0024cab800e16840024ca9800e167c0024ca78b22000a652c58f0005328e2c680029943162c0014c9f896e000a64ec4b50005326e228800a9933113c0054c97889a002a64ac44b0015324e224800a992310dc0014c8f8766001a646c3b1000d322e1d7800699130eb40034c878756001a642c3a9000d320e1d3800699030e940034c7f8746001a63ec3a1000531ee001839f000131e61c6800298ef0e2c0014c758712000a639c36d000531c61b5800298df0da40014c6d86ce000a635c365000531a6152800898cf0a8c0044c6585420022631c29f0011318614e800898bf09f40044c5d84f6002262dc2790011316613b800898af09cc0044c5584e20022629c26f001131461368008989f09ac0044c4d801209a40054c4b8012099c0054c49801209940054c478012098c0054c45843a0012621c21b0009310610c8004987f085c0024c3d842a001261dc213000930e60f88004986f07bc0024c3583da0012619c1eb000930c60f48004985f079c0024c2d83ca0012615c1e1000930a60ef8004984f07740024c25800a076c0034c23800a07640034c21800a075c0034c1f800a07540034c1d800a074c0034c1b800a07440034c19837a000260bc1070001305606d8008982703640044c1181ae0022607c0d5001130360698008981703440004c09819e0002603c0790009301603b8004980701d40024c0180e600125ffc07100092ff6037800497f70004035800297f30004034800297ef01840004bf58072) (q (ReplayFast.packedGroup 6 0x159472f4ea38ba6177c6854ea18ede056c0c04e9f843e08cc12f4e0b818a382c6844e9d8ec60d843f3835c9d133a2436f876a9d3706d43bb4e9984121df274bc0f91a193a5621a87669d271d941c085eb07f13a463be80a1013234241708201063d3a3e0448d089d1b1c34193877e9d171c043be4e899b9a0be43be4e87819a1d9a742c4030ec93a0e37c877c9d0308dc6dd4e7f8eca02dc3c980b89cfb05243b54e7b863a1df273cc1530ed939de34e87689ceb1ddc0e0818d036939ce3bf816505e236ea738c76708661fa42184e6f8efa19f437c4e6d8ed6132429584fe9cd702d43b24e6982ca057c0b3877f0eda1c2c3a34e67834a1dd263cc7690ece396c3c1842f18f212ca732c6a50d46343a731c1470ed5398635486ad1a1d397e203840d0f0539760b081889baf11b46eb4e5b871e0e443c14e598b32167416a4e57821e12ec0c04e558a8a0d6a729c161030d39460e182d49c9f1db421084ab0a2539363b5876d09923764725c4a10a3137663b58dd909fd39263b4868f094212ca723c77d0d7a1d6c37c4e458bda390e10887749c83043c16c4e3f828a1daa71ec77d0eaa35ba71dc7630f3200c43b14e398c32378a716ce2d166538ae7158b809c6f38b459a4e359c5a2cda719ce2b170538c63b386011c5f103c2184e2d965e348c5984e2b96fa34a45bf4dd589423752710c76b02ca3882700ce01168d38a67008b489c4f38045a54e2596ae08fc5ac4e23973a0af45cf4e2185e2051270fc77d0eba1be470ec6bd0d7e04b270dc767085a10c465f8c811a15386622180ba9c2f349c13a4e15856e0acc6864e138a2e1db2708c3bb079a342a707c14d0ed538360d3877499ef1dfc1a28cf7056e3432705c411018e1db2704c2dd0f820b62703c1c504b538160ff81f71a1135c63be875d1ae1380e23c80f70ed538065a18d25168937fe0c0876e99ef0d1463283489bd31bfc3be4cd98c1a378e34e872c9bfb181430a8d0a999733441ed8ccb0ed605946fcc7450efd334e0ad87690ece18641cd872f09661c446eac49d1a1d37be37e88050df130ae2f585f10eea071c12b4bfd97fa36e461582569bbf05840af87c902c6377c08786791bdd317e62f8d0c9bdf1dfc3b586cf0e9a1af438087050fba06042318def1baa334c2638d050eea071c14882571bf237f46f1861b0eed370e1ca858499a71dfc3848cd30e8a189412c4d058bba17446854cd38efe1c243a2862519a6097439b87d30d2a1dda6fcc6910d320b526f1c22704461cb26eec04b06fa1d8a6eac5cd1ba936e612c8257186e30ec6844def8ed613346f784fc9bbf058c0af81610efe1d343b586cf0f92377c0878db90fca1a0c6ee87750e0e378c3a34db98efe1dac3678db90e9a1af43828df91a1e1dfc3a6876b0d9e1c1c3a386a30d5234143a28cc10fba1af43198de10eea17742f587650302370c39b822b19a6095c68581c5099a1ddc27e861907c21d9c04180b89bf31dfc3a686bd0ed61b3c38287dd08ee37e427f84cd19b21a943568dd51bc21dd46f485dd19ed37a63bf87090e8a334c3128259038a1cdc3bb869d0ed137861488de09bab1dfc3a685d91ba933663b5877f0d9e11dc3a686bd0e0a1f743a0874719b237a465a85d90bba1dd40c08291098e37f60e382d504ae0cbc3968dfb8d3e0ac43bb4cf78efe1d3435e876b0d9e342c6fc870519e633dc6f487409bf31dfc3b58cc5198213e467e87409bef09746fac7d304b137ce35286ad052637c616d87d505ad37be63f84e09bdb332c6f5cc7f1a1537a63b584ff09f213346f3cccb1a15377e3bf874d0d7a1dac36786ff0e02377c087877f0e9a1dac36787470ffa1dd43438de31bb9379630f8d0a9bc71a8c3548de1838e0b5a6efc76b0d9e1af43a687010e0e37766dc86731a1d376e68584cd07a213f26eccdb91baf11dc6874dd59a16187c38487449ba719cc33c8d0e9ba31dbc0858dcf83061f240c04dcd8db21b443b582ff0efd372e11482230ece0e6c3bb4dc98eca011c04380b49b8f0b8c17487349b8b117422a8d0e9b871dfc38387530e8e341439a4dc18bd2179c2f180b500ae1dd26dfc34b0efd36f60fe81f51a1136ee1a4877e9b731dac23684cb09fd36de5f18bf297eb2fd45874db597ea2c326d9cbf5161536c65fa8b089a3334644ed4daf9a3227626d6cd1913ad36ae68c89d49b5334644e94da79a3227426a7cd4f12d5354e6a989569b4b354c4aa4da39aa6254a6d0cd5312a1367e6a9894e9a97352c49b4d9d9a9624d26cdcd4b126536666a589309b2f352c4974d4d9a9a24926cacd4d124535266a489069b2735244824d459a8a233a6c8cd45119935766ae88b29b1f35744584d3f9a7e228a6c6cd3f11412fde5fb88929b172fdc4484d419a82220a6abcd5710e136266ab886e9a27344c42f4d879a262172688cd111069361668888329a7b34f44114d839a7a20826c0cbe5101935fe3bd86c69afb1de41804d7b8ec600b43c6802e9af300dc3b14d7782961daa6bac46b08e6343a6b9cd5b011e0fe41bb87629ae31af437c4d6f8efa1b3c37d4c2d84ae30b412d4d6d8ee61d8c3bb81990ab135ae237847d1a1d35a63ba818d038206926b3c18d03493596308872c9ac71af435f81329ac31c2c3984d5f856a0ae46864bf5960a346c5834d19939a34644e74d4d9a92242c6a68bf49ab3) (ReplayFast.packedGroup 6 0x3e4a7ccca191f31346668c8f6a9b5f36bc7c54dad9b5a3e326d5cdab1f3d36a66d48fa09d5f3abc4dc8da69b3f24f46cf4d97922a365a6a0cd411ab9362e6c58d8e9a83350469f4d8b9b1636326a0cd4117ed362e6c588811b12211c6c34d859b0a360440f4e8d9d1a3c62817c207205b3d343ba4c7597be2f846db4d73810635ca7e1c2af1f853bb66908eec9e7f055c79f4f3b82c23cea64fcc9f18e938ee71d8d78a057347403d50299a3e0372813c51b0ed9409629f876ea04712cc3b44d179a2e10e2810c5130ed9407e28a876ca03b0c6c3be501b8e7e1dfa80cc4330ecd405e0198762a02b00bc3b1501389f21daa808c6fb0ef9403e381877ca01b14643b6500b89ee1daa804c5010ed5401e27f876aa00b13ec3b55003885e1d9a6becdcd1af9400668f84529fff34741da4d59813635627fecd230b953fee2ba87749ff30d1c3bf4ff7869a1dfa7fac5770ee9349e693865c9fe702e43b24d159a2a01b27f8c1830edd3fbe0c4876e9fdb0c843be4def9bde1df27f5c6fd0ef93fa60c0876e9fcf061c3b74fe588621d9a7f1c42d0ecd3f861b087629fbf0d7c3b14fdd816e1d927edc0bb0ec93f661fc87649faf10043b24fd581961d9a7e9cd2103c53f460dc87769f9f0ffc3b24fcd806a1d8a7e5c02d0ec53f262b987749e7315c43ba4d079a0e3ce27e3c11709ae1daa64ac76d192a325c28c4fc598a234327e1c22306613f060e282d49f7f01641bc87649f7b1d9404d807f01713eee2c287769f731d94043804901693ede3ad86bd0e593ed633d86751a1d3ece04c80a11a113ec669085b69acf1dd410681c30092359a7d7c15f02ca1db4385877e9f5b30ec61f8ebe9f57057c0b2876d1ac21dfa7d4c77d1d130bc47a84f3999fa3ce26e6cdcd1d113e9e35f875b1ac93e961118fa3838a095a688cd1110913abe75789de9f433abc4f04f9f9d5e278a7ceca2f14653e6e5178a349f3328bc5184f9794ae296a7caca5714b93e4e52b8a589e4b3c945354f919e4a29b27c7cf2514d13c8e7918b289e433c845a84f1f9e3e2de278ecf1d17113c6e78d8b909e033c045db4efb9df62efa78bcf17179d3e3675789e49f173abc4f34f89945e28da7c3ca2f14713e165178a3a9f07295c52f4f8194ae29827bfca5714c53df67928a6e9ef73c945384f799e462caa7bbcf2316593dd67908b529ee73c845aa4f719e3e2dea7b7cf1d17153db678d8b929ed73abc4f44f699e4a29ca7b3cf1717a1354e6a989689ecb3c045dc4f639df62f026a7cd4f13053d8626184c505a93d7e76b823f0e953d7606f80e71a1937361798dcd0ef93d6e3be85e70dfd3d6617582e30df13d5e0e782569eab011c3b14f538efe330466187449ea30c7c3be4f4f86361df27a6c5ef04161d927a5c6071d913d261bf836f0f053d1e367877e9e8b33f46874f4382ca1dfa7a0c08d1a113cfe0af81889e7b19fc34382d49e77057c0b1877f0ed61b3c3a24f39992a343a79bc40f1c253cd66838d0e9e6732147094f31990e32247094f2f8812103c6854f2d877e118c26484e09e5714a43b54e759aaa0e4c1cd8e750ec53ca60b385330ed53c9e3be829b0635365630687510e6135363b1802d0f1e00ca6c1c76508860fe47558d3d87823b226abc76507f2100c2ea85e1190e342a689c11102361dac3678d4b9bae13fa6a3cd4711cd353e6a78d539aa6352c49d89469a8f351c6a18d9111d1351e6a38d111092344c6ab8d4117ee34fc6ae8d43119134466888d3d1b02202c4048d8310361e4440e4d4b9a9635346c988f911ee365448887bb12253abe3b484c113b93c96792876d1d5e1dbc533816314c93c96792877f14ce14c45324eaf94ce3abc5324f2594ce3ab45324f23964a34845934f219e421d9c5a7822d16993c865a7861d16993c7e5ba8d2716ed3c765c38ee717093c6e5c68d2b171d3c5e5e58bcd1e2e3c6638a876c9e2f2f347468bca9e032ecc780877d05d22ed2780cbb30d7e2ed277dcbbb177a3bec744ce890efd3bee77d8f010ef93c5608881329e27343470a828305ad31b670a8dbe98eb31d463687829e231b3476b4f0f9b9a1b3c6dd4f0d9536151c54e4f0b955a2abc2b685610f05395e72b84bb0edd3c260c2876e9e0f13f43b54f05830a1dba781cd251a153c065dd82f317793bfe5ed8bdc9dfb0bc41904efb977637345de4ef98c321cc277bc77d04120c7277ac1550ed93bce1fe87649de306043b74edf9dbe1dfa777c8c307ba231262cc2d918b20b52776c09303c53bae4b6847912dd3ba623a87829dcf0a5414c877d0d0a1dd2772c7770b121fec2c34ee3840a015c7354ee186b61d8a76fc6cf1dad3b76101877c9db7344c6ab4ed98efa082418f4ed78e8e1dfa76ac20304ad3b4e1ba835a9da32a6c2aa8a9c9d9f2ab4557819b033e1e02766c1f304b13b2e12d825703f63aea764c3d107b6342a763c7490efd3b162c487769d871d0c3bf4eab87f61d92757ceaf1d553b06220876698cb0b6416a8c6518b2343275fc777036e1e640dd4ebd8126020475dc233046e342275cc4ff0ed53a3e74787649d533aa47028e8f9d1e028405b4eb780fe04ca75ac0bf01823422759c0f301e23432747c7651cfe39ac3d78e8e9d63044409a4eaf82e2148c3b64ead82da05cc3b78eab8a4e1daa754c765013201f405d4ea78ede05940c14ea58aba))) (q (ReplayFast.packedGroup 6 0x42de7d78732a16b1dfc859c1610ed942c63b28ff30f3e3f6a857c4130816342a856cda913e942ae8098c89200d42a66c68f66a14f2a6c0c78a9ca14b1a0c83350a3810e1d8a774c4711dd139667738e591e79428623884751cbd427e2628768a13b1dac7648d0b09aa402284dc4a7094a343a84cc7670726425e1de8fe2a12b1dd41c9839b0ec61ddc849c04d1ad1399e3ba81c31ccd42465cf8d5f1739423e4b780f512d937963108de4a11b3f3c845c0a9014e3422844ce031d2d421e3bf8d0d0582398668f8e60a10b31746865077838e41da841c68320ce3cf2840c8f9018623da83fcadd0afa2b6a83eccbf1a16320c64290009bcf321c6f3507b8ed63acc7315077839e071483b8776a0f33b2436b8f06a0ef1dd41bb85451e7141d674190110d761b5c68550738ce219dc68750718a86349a837c27f05123432836cb5720b62d62835cb9f1cc22e72834c0e12051395672a8762a0cb343c267849d201939966878e6520c9419e0e38774a0cb1b2c76b4e5586ee395282dc62b20b5418e12e87cd04b541866838eb8a0bf19c482ec6d51fd5416e3128d0aa0b30f3c685505795ba15e456d5053957e2aec8189052a0ab071c14b82d4a0a72b4c5678ae915ca3e7c7c68b19162e40d469f8b691ab9414665c8d0a9dab071c76a504f809a1d8a7dfc04f1f7e1d8a826c5d51a15412e17b8f509cb339640e58774a0931d941c08eaa9a832b245714f6d95922b7a697caa1156134ce5508ab69f1f3e3c6994e379c6e34ba7cccf8f1a5d3e6e5008f9a9e433c847cc4da194023e62757ceaf13e13dbe7b789a29c6726244d14f75931226a26c5c96112e5367e4b089789ecb3d946cf4d979b2e367a7b5cf6b1b163df67be8e379c6e389e7138f219e423dd47198f1d9e3a3dbe7b78f1b9e3636847b28f6c9857179c6154f659a8e3d9279fcf3f0edd34466888d40a06f344481b4d459a22351281ccd1120713dae6888f6a9b1734446c54f7d9a223df271bcd111c6d389e6888e269e4334447904f759a223dd2719cd111c653c766888f1c9edf34447b74f1b9a223c6a6d0cd111b413db66888f6c9ecb34447b24edb9a223b6a77dcd111df5351e6888d46a077344481d4d919a223642823c6310ab541160bd830ca08709241235041858a017a81fc2c5058540f618383049a930ca41184d459a8a352281ccd45120140ee6a2903a9b23364481c50379b2240da76dcedb11f93bee77d88fc9a83350447e503b9db6240a81ccefb120540de6a089029a8f35046a34f679ece2f5a69ccba51a7136365d18d389ee33dc45cd4d5d9aba2e6a7bbcf771b19369e6d38d8ca06b3ddc5b050339b4e2d825facaef17e93e865778fa0a0632bb47d04f1995862b5a6c0cac115ad3dfe5618ad89a5b34b45554f939f262aaa7c2cf851efd3dee7c28f7a9c6b38d47bd4d8793f62842780c9fb142534664d98d189a9f353c4cd4d9d9a9e26626c9cd931b3935266a48f009db73b6c4714d419a82238a77dcd411df536265ec8bdc9b0b206c6c24bf7903a36127b1c81b1ec5363e40e8f629e3f3c7c5cc4f799ef2363a6c6cf7916c534fe7bc8b5c9e473c8c5ad4d8f9e462d7a6a0cd41119135166a08d449db7350476d4f6797923d9a78bcbc71e2d34e65d58d389a772ea469d4f7196de3dc26aecb6d1ee13dde58e8f769b4f2c6c7bb4bf596062fd27d0cb0117e936d657f8db49f3f2bf46da4db395f636ca7c6caf91b6536c657b8db09f172bd46d84f6b9ed62aca6c5cd8b15453dae6c58a9e9a5b2a2c6964f93951234b269bca871a6d3c965428d369a6b2a0c69a4f91950234d2699ca7f1a6534c653e8d329efb3df46984d2f94f234c26c5cd8b1a5d3df66c58a7a9eff29547bf4f7b94a63dfa7c0ca511f013da65278f809f0729347c14e2d94963e0a7caca491f293e5e5238f949c6f38dc7cb4f8f94863e5a6c5cd8b1f1d38de6c58a449f0b28b47c24e3594563e127c3ca291f0d38065138f869f1328947c44e2994463e227cdca211f353e7650f8f9a9c4f389c7ce4f9994363e726c5cd8b1f31389e50e8d8b9b1627fa790ca031b17362c4f74f759b1627ca68cc9cb1a3136be4e48dae9ee7271c6d74dad938a36b2715c9c31b5936ae4e08daa9b5326fc6d54e339c6636a2757c9bb1b51362e6c58eae9c6726f46c5cd8b13413c764d28d8b9b16261a7b7c98b1b17362c4b84f1b92ea362e6c5895e9b43362c4b14da5928a36926d1c9431b453db67b68da09b3f24fc6d04d8b9b16367a7b6cd8b128136764908d9c9e03247c6ce4d9b923a366a6ccc91b1b353d967b28d989b2f245c6cc4d8b9b16365a7b2c9191b17362c47d4d479b1623fa6a2cd451a8d36466c88d469b17362c4704efb91ca362e6c588c69db7362c4654d119a223b6a6dbcbe11b6d36164048d849ec7202c6c24d399a723d8a69dcd3b1df534e669c8f649a7734ec7804f719ee23db278fcf1f1e353dc67b88f6e9e3f3c7c78e4f719ee238ca78fcf1f1c553dc65b98f709e3f2dc478f4f779eee3dca7bccf791ee93c8e7918f209eef3ddc7134f799ef238a2791cf231c013dde7bb8b409ef33de459f4f239e462cf27bbcf771c693de67bc8e369e473c8c7164f7796463dda7bccb211ef13c8e58f8f229a5f29dc6974f7f9efe3da27c0cf811ef53e0e7c18f7c9f2b3e547c84f979f2e3c927c7cf8f1482) (q (ReplayFast.packedGroup 6 0x47767f18c871d29476e6fd82d498d337f47f24c11982231a26d2ce310ece433c85c860b1fc534661578fc09ed73b9c18c8e829d1f1d940248e8ea263021c05e50538e1637e28d7c23304b946b68d691af20a540d68d791ad20693de68d78f78a237446c8988f6a9efb446c8988f7c9c4f446c8988e269e3b44c488d8f1c9e37446c8988f1a9b3b367468c4d11a262344281bd131206d3b6e8988eda9df744c477d4d47a262351a6c8d1311b21367e88d8d9e9ecb44c47b24d459a8a369281cd1312071369e8d78da69eef46bc7bb4f71a35a3dc26c5d11b1b1535768d68d5c9e3f46b478f5033a35e40ca69fd1af1a7d3c8e8d78f229edf44c488d8f6e9e43446c8988f209c6f44c488d8e36a3b3446c4b251d7a236259a6a9cd53130144e67948dd722721daa643cc8723ab335468551d385d237343728ed8a05b083c81651d189761da28e7c6bf05d21df27a7c2911e9d39b67948e6d2012384c6688f2ea39b14c42908ff0a3971d9c7979018a393042c8e3c1c52361317e24f849b0f05442635e910898d331a462f51c59c2a46128e1c3c708c213828e0c69b1a4d46fe3b6901f0fee40828dec5491a4d46ee56e857b15b546e624c84f11fd546de0e480451a2946d62a08fb0a3673e2c6d88f6d99323db28d8c29305a9364e3038d518e261cc26a7c1571d613f1e08d8fc70ed936766a98d9d130a353c4b687bf12dd35168988d45122624446a88d9299332bc464c8af2a35f2ce48178b3aa35b2e5c6fd8b949aa7354c88dc95b22362572898c84522621dd41c38842a2632114898876500b6210a898c8450706210a6a7c97f1a9d364e81c8d92a14f429c8988774a1d343a43b651238976448a8d5c20d1cf546a610082e71f51469e1bd8ee0a34b1b3480851a38d9e3d6a8cbc115232d4686461908b118945de0879176a33f2a6c0c98a9ca33b064470bc0ed1c2d319e6338d0c9a57375c695519b8eea0e0c1ba8e67031a1d8a695cd2b1aed466608a8e0ea32f026473e51198efa3b9c33a9119203931b6636877ea07738cc7574d919b22350c81d519587060dd48c9c763232306347e54fdf9fbe320c770518f8ed63ca4804901309a61b3c85a518d87021dd28c5cd1f21bd46261489187838e0b528c2c2d90f9e0b6a732ce650efd460e6ea8c8da03e32348064c8f9916323c70951819a3e343a8bfcd1f1c2944863b68dd5201945de8bb84bb0ed145ee34b868d22f644828bec11709b604ca8bdcf290d1a44e2794cead1e5145e66eb84d3200d45de0ad8fe8a2eb063c3ba517381c6044c09851718ed21fd4811516f8efa45b636a9010a20344043b3512b851e44aa877c2d705b209fc877516b8efe0bc40898c6ca2d33f8c6408fe4a2cf1d9c1c983c71fc5344e35c8d131ac542166309084a2cb046409a516388ca154c6935161899237628afc28505da39ea8aec6e5200d453e33c914e9ca30a44728515b9e5e384a8accd8d22af2e7c7308b9ca2ab434c89680971a1144e67d7815f2271454e77386831e9d454658981cf16212ff65fe8fdc9acf1dd41488d669cc339846af51078442441a89ec619227a1dda8a7c6cf0d721c12859ce6d2165453655787cb1559452e54d8199153945267979002a1471d946ee837b214639aa8a3c76f228b05947f3514382be3f9a8a0c8f9082223da856cf97134e42b47ce513f92de34ac4b650ada15a281289ec1c1226d44ee5ab8b590486090468451399e8a32547348d011a1d44de882861104ad44d646180a3118936162a18fba99332b743e88adaa1fb404c85590fc9d3b3a7464c90229ec73d8c1a88d84a267039409651319536153c54e512f8a9a349a896cadd15b606bc0d48780a2570a1c6864cf999f23b0a832d0650ed933e667c8df8a25325bc6b5896ca24f05943b55125955e067455651238ede043c7f451219bae1daa88fcfb90ee9447655a8aca9ab30f846ac4e879ec60d4c6c24eb59d6a3a1a88dc45f0ed13f562a08fba9d0f3a1c3d28fd4a22f445c3b25119841a1dd288bc37b1bba1dd41068e6aa22b184486051138e221c1c85a4f45992a3d12888cadd035a2b6a887cfb31fe5443646183e11189442e3b390bf1ce1440607480e50ec60e4c8808e70a2131c2c3995107843e3422882c61d0c361d9c11287769d6f045475b4d138e161c1c689876ca2071b3c7454d2b9ad634ac84451018a22408a87fc3e51fb543f61f28d0aa1f71b5474550f9852e394287bc54b1f6143d63858734a1e72d5c3118b5898c7318c7e850f19f5e1cd2877c2a91a1943ae8758fe4a1db1d9c6ad80871fc60e4c3b150eb895e4082874cdd5219a343a873c673202143966ea84d320193916722820521ae4042871cde51bf1436e86d8768a1c307143bb50df8d1a1a5c68750dd9baa407a86dc4c11fd143666eb86d5200d435e34187749e533ca43bf50d587ca3c0c68450c78902431a869cadd03562b6a868cd072179433e1dc83c91a1543363b68f2f1a16136481350c38efe10248618f2ea197430c685503595762b3c5758f9f163240d46ae8b691a7e2c5c7c68ae515ce2b7456d8acb03562ad46848aaf03422ab26f3ccdb1bcd43265ab8b59046a08e468450c788fe343a771cee30ec943162a28fbaa18737943668df8a1831c2c39950bf8b9a176479750bd822e044481050bb822e044470950b98ece342c79783b91d29) (ReplayFast.packedGroup 6 0x1cb46b28cd90c721d9c3bb8d731d69468e8e791a30efe3d6c3b7816102ae3c127add1cf23461dfc3be8f5b088e130c16a832b0e6a3a3493b8f0f02c24092824cee7062e3a0a93fc76708863f8a940c76b0ed2451c940810f24fe18443b3904902b63fa2824c4bb0ed14a063b78447250149fe8a3902f04aa043c93f8317097e412293fc10f0efa3a0c7b5927f20920cb4358872ca5031dbc28f9024a4ff043c82484c31fd1412616a832b1bf61cb28a3c25104aa40bc3a8875b0ebe1ffc32287610c821dfc3be876f0406082418b82e9021e49ec8a382d505ae3fa47f8876b0656314c3e4872f1c2a1db48898d1f0e26412293ecf2316d541263b28775070241247da8fd91d9232f479c527ba4661da28a3c2e90ede1dfc8a38e73065a3a343b492330e5d49de6e69276a4f31a8434982d4a4ef3a3439d9272a4eb0e046c1511582ae056c3b691150ecd49ce3bf8ead1b75468e8d1877ca4e327ac7e389ec9d6b1d9c0ac8eb49bd733dc6f59008a4df40bc1048e82a4db07148ef526b85e236fa934cdcd062a37a27efc5451fbd49863b68e8320221b5c36a86bb0d72375468792611a153126624828d23bd49961599264a4cf039c06f8e151e2649961548e08a4c72b148a68d2ea2a32b9c6da924f22a149863888c8ca4bf3aec6dd525d84761e02802c76b1d92401292dcffb0ff63f2292cc5830afe3ce292bc2a9055a343292acdd7246945469079151162e489a799c2a9238d32066408f32a3ab33e46fc8dd50d9a4752929cdd5203e409c38884d31a1d49466da9227162e493e7c68db319322b82926c1c704b1492e7649012a49308e411a905b1a3a34228ead01f191a4752923c76d0e164032922c3eb1e0d424e8498774a05b1df4816901ca4871d9c2209098a4831df4104901c9b871ddc2a28dc2a42348443be4c0198023422651c1c7040a095a8d5d1ab0ef9340e67d8cff1dad35d6087853b1fd13d3e3be820d1e9d324e6788c931a1d33de8038cd1201145ae30887309ccb1dfc3aa8e649b8337042f38764a3531d946ee8fdc986340746188fec9c431dac3bf8165021e12ec7f84f4583860a4416e4f77a0622ba47cf8b1915ca3e3458b8f7715c23e2c58a8f791ee246665b58e251e453bb617381fd044206547764e0b91f223dc8a08e0b0ed940ee7cb8f95147e368464a903a9e3f2d9c78f8ba0a47f1d8c5fb80171b1d4766461809b1189368e6d191d8a1cb43943b65233a4663b9c349869d0d421ddc0e2810f05a9385e0cb8e16a4671a3434b9233247e1d948cc875b0ea21dfc7a28dd71ad61dac71082f102ca35dc8d48fb322d6310614482e51fd945ae089877f05e245ac6208cf69e8b1a4c919869d0d421ddc7a291c92469481e0cc8762a3570a448d54c95933e128c4ce4f45a47e1d9434992330d3a1a843bb82091e89394e0ab8e52a44f2c647bb8d3f244d48be9178aae9e8b428c3ba810f1ca1466691f87650d261a7435092330eee47240e28209233248d46ee92391cd6021c3b151998d3a1ddc3b281c52466082412b8221043e096434686970e3a375c6b5876b1f6638848cc8ff31e52057c03f8f45192a429c86f8239240d46663b591991ae934ae3b38443213148fe3fa923ea4770e043ba82910406466a6bac257044234246dc82f71c7d48fe91f84850d2e1a3491f8d7524761a4c34e86a124661c743bb810f1ca214f425e84ad0eea071416c91e31a561dfc7308ff11e52057c646901f192a1db486f8d0108f6340c80d8cdb1d463f246518e5f1d421d9a695c2f102ca38540898d2aa47f1a4c34e86a124661ddc8e48499021e0e047288774a47b0f04685523b821e1a4c350869d0eee48cc34686970ed6375c7288775070248d434986a10d3a1ddc8e492338efa1d6c3ae874d0efe1a4c34e8777038a1a84919923b021e0b6291dd02f0eee07140879230a4671a4c34e8777038a1a84919810f05a947f691590a71c0a47f2919c10f246548e63b28ddd06f61dd4102923797fa39aa919cee70e4a1df43ae874d0efe1c7434b868d246548d63fa8498a4671df47f88ea71e5205843b5876d1fd61b54872d0e51a1d48c612c833d1fe148be2b58aaca45b17342ec8d0aa457087c119825aa14f3424702822104ad47be3bb8fad23dd45263b390cf2291452e8a590a70ec548a60408d08a44f2da46ae522582ae1db2911c4451fe148864b790c712d9438e3bf870b21c547c68018e131ab647c290fc99f133a128c082876ca43b1db436b86d51e5e37548df51b1821646c290dc27f24330bd47f64f3599f23cd476151f38b2a47ca90bc33305b148563b28eab0fde3bca725cf291f5e057c8328e4b0ed9484e0b287510efd4846149901c9a732da469c8b671e3d483e5d38e231b19483633d86c31a4d482e5578567155948266518c5e9a0f419468392079a02406a637c4a11baa3ed424c8c6f1a0e340462f92059946406a793c2031e4d480e398872d22261b0c89c4f0387a63c0a900c69d0eed47fe0fa91fd846e09628fdc3db0ed547e662f9170a3ef10242078ea2a3eb473c171872ca3e70abc3bb51f19f8e04c2845c15b02ae1d9c6c9876ca3d3147c29091e89e070f7c781908aa3df087c12d51ed8efa1a0c2f58e82a3d744cc3b151e98efe3ea43b551e785e21dfa8f2c39b0ed1478e156828905a9478615482d8a3bf0b5c16a82ad1c29)))) (q (q (ReplayFast.packedGroup 6 0xc8c1638dbea11308240e7908923120b643ba90a3256612ec7f852b38c6e4adc320815d0e5a473c1048e431a260cd476c92afa55e48d295bcdfb256e4acc844c1cf23614ade6fd909f256e1ddc2cb85951aef46243ba52b7a13e37ec1048d13256646247e081cf0eea3b9c14482d921460acc70a92b70ed6059417881131aee1da48449234a56f37ec9598fc123121dd48518ee70ed21a3434b8dd724694ace34987689a27427c68951d3877e04b286ec0e31a19344e3b48d130c8218d486e91d309763fa28e9c77f02ae1db488a870b23a637e286ec77f1e52427c0c591cd2449344e3bf86350c821df4689815b02ae44543b3876d0ed21aec35c870b19f2427c8e64cf98eda33e486190dc9a27344c84f8dfe9a27344c959876b0efa1dfc95886410c6e4adc3b685210e161ccc8bb917d0d764a943b352b78efa4ac431d86410c8618dc0af81111ac637a4399873b2535344e0ae8e570ed14ad602480bca0a7414c3bf52b38efa1dfc36792b10c6a18ec3208de925661db4829c52920a54ace3bf815725664ad468952b38efe1b3c79d92b31bf14ad679492b38a4a3f9a958c6430c6e43b43b4524b8ed61b5c6578ca924954abe0ab876d02ba1cb435c87310e2244e2631cc631d353ad675a8768a55b3f8c65c91dca55737741c28764a553427c2618fe8a54f021c8995193956a3e345688ae49c873b9c377901ca287450c3b74f4d9e9a390a859c165216542b63b68a3d192a42b2890c7670c1e4a12600c76d1baa3004890529fa13e4a7c3e28fe8a09f35541c9904f23254a968618e129e8f057c0b08f470ed5491637492449cc737f48da4e0f8ed6383c3e38e62a0bf417c3be52a3864a31b2950c765040a3ee268acd150f0147968f287769af335e43ca9014a53f12ec3b44c0199ba409a87dc77d0ce643ea61bcdd50ed1310e6218c3718014a760e08256a537409484f818aa11b1dac73e8fb3211945fe7738dd322fe0b7292dd25b0ee9482625d876898df07fc7e952999fa63aea736c51122e132763e181309c93158c7fd528587363f8a8f3c20304121dd41c0876498170cdc6058d7d02ea40f681e817698d7477c70a87d505b533ce00887809e933cc468551198eca3b247e751178c3a372c1148fe29a0f2b1c8a68ac4a5274a4c3b4909f09763fa2949d2930ece056c3b784bb0ed14a5e6f98dd49c971db4672871122414a4e9498e4b02ae1dbc25d87689c97448c3b45293a526427c7f484bb0ed131f629b8f291fcd376667d8ff4a5271b1409492930eee1af43be8dd918fa1dbc22084450eca08240e282571fe6088404c8db898fb376484f8c7d02521db494987770d7a1df426f84dd09b6473c29d815b1fe21da436181651f5e3ca4725877f201a384c25c84ad093e324420f8f2f0db64a5c6838d6718f2445c88c847b093144667739119203a40bc90a5117a22e3d243b14d678efe1b6c31386ab20353d2663c8f4906e6359c3b24d0799ca1dfc3b48de71a0e406c67986ab246a31ac63c4dd99bb21dbc3b4909f1fe23ca435e84db1e6e1dac26f84db239e479c3b28ec91e0e37347a8902f25093cde3b687131e6d479e361876d0efa136c8e78ed923a6479c7264dd982524a4c3bb86bd0efa136c22084450a6a1d948e98209038a3c1c7f98257013608846dc52938d7a137c26e84db239e4a4c0948dd90ede056c0ab87670ed21db436286c30c321a741cd8c7d204639248018c91213e3fc43b68f2f0a0a144424e8dd5193a1dbc3be8e6d1d4e4a5c94c8ee705221dd47528c6f1db2082409f90a31fe612642e9847b1a0e48247e44c6f8eea12743b285d307023bcc6378fc8a5331df4920901d0eca40bc10187751d4a3ed41c0925aa52f1dfc36d85050a221df42498293205a49043b28ef31bce0f6480d86ab18bd39b63b6876b1bae39b26ecc4bb0ed1479e388870b23ce376294ac77d03ea412a949c769213e12ec7f45229812648a2948d09f098e3fa27eec2ef1ea14a36946876aa51f1d94947808d00fe3ecc7028fdca51f1d947358fdb01323812946c3e51e0d4a1e0ae9286a5171db46ea8f2f204e1fe481052899baa408a943c10b1fd14a167798485201146568ca8774a5071d9c30e91ca9e0b1d942ea83db1f9d47568ea876c9aa7354c4cb51d79aa626526a2cd4523ad3d6e46188c5226a35643b54eb588d203bc3b1511582ba445291cc375247143be8f190eea4d749ac3bf4c4198821df2729ce530edd422e0ae908aa2fb473c8be51198ce644628cdc3812335428e1c090a2a1db020c876511786ea445a8afd15f0ef9332e7948ccaa41b118c9064f6b8d7e3daa743ce870ec535ce80884f1093133662a88d269acb2fdc0098d8ea3471c2c709526395962b349318ac69d131df41048e88a0932b7456d8aaf155a15e42b38d0a9987330c7455161a2c21daa878c6bd239e3d42935c16f24d5483634a85432419309e55c8ab5159e2b2c5759150a5030e547f14f0da2963c343bb5147a05e451c8e792811dce0c5c7415281a28e4a043b484bf184e1dbc84f91cf04aa3d848ed832b21e23fc2613c4bb0ed13d8616a8f61184d4a068e79147205e4a043b28209040a1df474186830ee94a063b591cf25021db4824909fa13e309e087876ea0931da48179147239e412412a92790ed240bc8a391cf2092309c1288255234607d410182e30eea) (q (ReplayFast.packedGroup 6 0x3df6938893b1ef9389e938893b1c4d3c7649d8f1c9e3724ec78d4f6592763d926cbc93b1b2d34b67868d2c9a5f3c346974da7a3e6369a699cf0d1a6540ce8f990329edf24ec7b74f21927649c47904e37a4e224ec71b4f939e1a3e4a757d2711d5d36766ce92711b0d3c069388d9d1e014af693889f4a55f3c345525217a3e62c526a9cd53135d35166a2897c9f87354c4d84f59a4e227da6ddd27113f14ace7868aa6a19b3c345544e31a3e62c5a8c9d1f3163149de6a2897aa33f2b3c55a8aeb233d4476905911ca10323e484092769af300546bc4f4180fe3d028d6c46708ae343a913d1f3157e2aec56a8ae91f3e2fd491391ad162e341c8c94e9b838a4992627d1350ec935c646187b91189474655a919f959649468f992509c7f080c8178fc8a36735048d9525195ce49428ebc7670736400a766c2371d99468677791a10ed5352e6a5876aa29737542b48c5ea56f14e495b4d9d9aa626d46ce4d539a8a354c4bd914b0ed6475c768d08f1309452e6a28d531dd625ea786cf0d0eea452c76887769dc31d8c1bb854d1dc13c0e7818e3e9a8b24ec6a24ed19da2467c3b15151959e2ad45758acb17ea45428e0c5432381483e9078f66a1c318648709136a3471db429491a2981b45447b34d638d1a314638887309d8b073c0e2877707363b1270fcbf70032363a93bc4190ed9453655f8ad315aa2b148a68ab8a28f3a8c7318d0a9e3f34fc7918b691e3d396663a8d3b1e2e2f5285ac7130e1242d2750c3d11d45474e6ad91d2a40f153c90352b1854e0aac6864c47a492096a942c7670c324a12626cc4d188e36247b390911b1947ce58981cf1621300e6018db8a54b3ca47d78df8a56f3ca47f84d138c76190431b8d13256e1df4952825504a208143ba91f3256237ec3988e8d1d420b2c34190111b9a1cf47fb4ea19bf61cc43b4872d0efa1aec35c8683097640447298dff1d421cf48458e590ecd4ac69588d13256e4a9412a82050eea47cc2cc91470b2a094c128863b0c82190c31b909f05b20b5477392770ec6387c0ad81570ece1db43b483931b4a31443b584bb1d4d31463be86d72021387e773877d1fd2387c7418c511ac6303470a5277a4ee47447f452778ed20b5477382d90efa056c0ab876d24ee35c470a8c4f1d36355471890cd0ed64acc74150cd89763a9a6b8cd1f21be45bc3b58ea71ae245ca93bc1570eda056c3b3877d0e621cb46b0908b0d721aec72cc76d0e223a343be8e590ed645bc8088dd51a1e1b5c93b90cc9cb3059472c8dbaa3e716642ca87770efa18ec320815d23e63d647e1909f242e062a7acc6831eb139666e69010a54b1da49528e590eda4abc794851f213e3fc2957c6370c8619049588d13256e1df495781cf254a18ec31a92bd253639648bb8fc7180219e47258dd7200e1b84396815d1cad30063b6877d1d0640448b786b90d761b5c6008e4b1baa342c9308dd71b8a409c6459000a2ef1db47e391770d1a1a5c34e87671bae1ddc8c48f6b20123cdc6ac8ff3017a42647aa92909ed73ca428f909f1fe13966689815702c2427c0c5529b9a264a6c3b6815702c2427c0c5529b8ed218dc32186410c7618d49588d13256e4abc0e792a5257a4a6c72c816125363dac8bb869d22f61ddc62b92bb0216499a62bcf290efa3774735919b24960fcc1f78ee72396463c65592609ed73ca47b5909f1e521df416a82d718ae0cf470a82611a3e0cbc39891130e26374c9304f6b8efa3b9c7b58e831c8e40448b781330d721aec36b92b89cb318dc320863b25624adc9578e590efa427c25d8dff1d4205747d387669cb3427c6fd81cf0efa39648ed8e471ed604c295dcdfb246a3b9c7b0529b8976427c7f84fa79f6e3e9c09852bd82ca4af494d876d2576056c3b6907d1fe639ac0518c54a5371df40ab929b1ac613bc6f44c558ece1da43be8c550ec60e4c8b38da50dae3ff46f49011239e1ae47738cf50262375475a9023253337ec7b0507d8ed242643b18c550eda1d9c3b4877d20fa3b9c33c86830ce635a46ea877707361a748b8507d8eda1d9c3be8e831c8e40448b791cf0d721aec09886d709de13a42798dd51d6a472c79b907d24c131563be8ddd008e01243ba8683246a13cc80852bd8ed205947e381110226045409c813b0eda3fcc05e92bd1bf64aec0ae81210e6235847468c6d1b76315494c52bb9fce147c94d52bda57a4aec085804703163fc43b1815b24854af63b68ce10d1a392c388851f0e6205747f352bb9bba1df495d8e83246a1ae46eb52bb9dce3d82948cddd22ee1a5c84c8dd70ec648d402490d6a54b344c3b592a5213e3a9a94cc24d25313f4e0ca8fd2a54b12ec3b452af8d6a4adc3be86370c8218ec689867f255e45bc74190110dae131c72992a50d761ae494892b98eda05740ad908b0e621d9c3b4871121d14a96794909f1fe14abe3b584c71a26427c75352b3a0221b5c70d52b7a56e12fc3b45189843e08cc13052b78ed24adc84f84bb1fd142268e782e30e594ade84f864102ba18dc95b81570eda358439691cf0412390c3988e8d039e344c9588643211246243b584bb1fe23ca40b492b31bc20b5c3ba827f052616542cd85930eee428c87792af1ea20bbc60582610442087c684811d246a057439691cf02ae1db40ad87672142480c738813101c61d8a959c2c7066a0c8a8c4c16505e2) (ReplayFast.packedGroup 6 0x200c8dc52e9a3724852929d2530ed94b9e2f586831add4b9628f90249ecb36847b28f769b871ddc30c8dc2a5c707fc9244f178bd61dd28b1d1631bad3f7e3b1845b1fbd368e4d58fc29eb325dc6a24fdd83f23f7282ec4550efa37146e9905ca2f31b9c339867922f136ee1068fb8a42f1c4c397519f957a38b47cb8ad31ed64a6c7d08ab9233d36c66a08db0a1b31dac67290d89dbf1dac36786790ce645e43548edea2f31dac8bc8d0ea32346443bb513b958e2afc5698fa1157644ec90b4f4999963d22707c76b0132383a786d14b1ff534ce6998f0ca297452c2af8dd4a42f449490b52b386ee3f62907d20f0efd40d655f8abb15aa2b3c57590911f4243346c690351a3a4942866d0911a1a3c7c6c64e3189e248d28b7c77d0ce645ba6d8cdb31aba2da47bc8f6d98ae3db46d85193a51a342a7b9c161031536be70a8d0d05020b5a90bcd0922764b427b8c20105ce3d428c8d1910ec540ce8e78ee70dde3fb293ed27d2065369e6d38f70a06740cc7b84d5d9b4e35726d8cdb1242d3f0e7e18dae9aa7354c7b952af9f863dca6a2cd45132549de93b89929b1735144c84d9fa4ee26426cbcd971b3d3d967b28d8a9f1f3e3c9574db59b6a464a6d9cdb31c6134de69b90cc9a6b34d49594daf9b5e36ea7b9cf731b7536b66d68f589c5738ac7ac4d9b9b36368a8ead1d50efd439634b90e498ab03ac62a4e639952398a605cc3518154096812876e9e9b179c7a652cd986a4b328bbd1770ef94a960b292a4a28b45143b751158ea24452725cce11c95453e3a6914e9a7744141174e43a39e390a943d2870edd35fe8e78d7e9c0b1d94702910ea24b1dd45639125233d3c86502898d25b14b5e55f8ad315762b3c57592d723263c828d0cb5724922d62812c441204946ce3b291b31fb2176c76452dda5ba468295ecad3229a2b1a6d5cdab25793e2e7c58d3b1e2d439e36590e6a13b492c84e4f9f9f3e464a792cf2521994b8655d8ab5157a2b5456792b995964ae27b1cf630ec53c7e8889226a3673bcc3f88e84a49f493c8d98f1ea5bf0f7c68552dd9a423bee46188c518020f4c6854d43a58638ca76dcedb1a863bea76fc77f0e2e1dfc2948ede9a7334e48665047a08e1b2264cc3770809447e2eb911e97eb43d43b64fa19f422fd464c8ae8a5a31ddc57992d0a4a341b492852dba3a23632791d24f22363c8a886d10d1a16230c1f288c4a5b3269c8004f8b9a663c345688ae715c2493c7c58f1f9c62485c78f505987b2416288fc60921ed3d363b28f4d0bc6447a781cec91e0546963be85d5234934e67b48f24a2c71ae48b14d318e0e1cc2964cd1125914afe3b28c1b257d3c869138d8d173e36345ce906b0d523a1c8948f211c6e3e5469892af157634cc5678acb1a714b2e6cb8d311b164abc7198abb259544769278d2f1e4738c48d98f22a2c719e434a9162987b2bc461e911ca58f365c96352d79f3e36d464c8ae4a32301248c85197a32e1daa95fc1f9257d4b566858c831b1d4b4e3bb8af3225a489a6cccd991b454396346872121c945b63be867122d94b468699226a59f31747ae511d95b6489a965d2cb1f4d3e463ba8a3d24ee26447e1876d192a26ac6d78dbb141a38047b48f25219a40dc6cc8da312ee26344d38dad1eb228247148e2d1f224acc8a68d9d1c6a3e4c5628f1924e234c49578abb1f4e2b3c7cc8aeb1b422fd47578e331b16365c68888f911ee105c20a91d09917322c6c552cba5963e62928d251223a342a86ac8c3118a029486a4d518bfe3542966cc1718ba302a86ac8c3118a44348ec90d4a593365c9644e0f822a383a965ceaf1b414b267cc92c79b163ddc6d052c59b4636646cd8913228234427c6cf8d1c614b0e6cb8d8aa5831df41499240a57f443c3b252439f063daa78ec1971f9536a66ce90391b32368c6a289911f863dcc6dd8a0d1ef63e4c55f8f7f1a22365c6cf898d1b163dd46d492bd140a3e747cb8d31255e2aec9138ad515ba2b6c7d381a91f3241f46d08f1d1d5d31d65ea8c74a1c71dfc3a890e29a732b9c5708f8d1f1638c4791d2171a7f34fc7918d38a0c3418476b4cf59a624abc55d8fa6a2cf342475d81f304bd315607e80e11e2541f63b18d8f17ee003c00987809f4f34cc5688f0d25732bac95c4e1f9c3e1d8a83cc76b20f2342a95ccbf524a142b6856876a9c8f09545b252bb85221df262bcf8b242d4a4619a82d6a41f483c77f4d879b0e1e027aace2d1ed73e44959509b933e426c4ce51d18eea2b1478591d0a2a31dd4562920b22a14986930815b0ede12ec3b44d65808e35928e8cacf23a1497611e925ca3c707148f150019b524af2767ce2d1f2e3e4469892b31d9d322e6888d96a4c3427c7f484bb0ed1300646183df118945de1788e7aa53734c49574d87857606fc16b4d65809a3efc3ba8ea31d553b3e9579226a07749dc4c88fc31ee636ec5068e01206e36646d18977131a26b47158f59141238a47c08f25219a269c6d492bd140a3e747c18f9125662afc5698d9d1f0a3e4c78c87631a22365c6c5903b1a624abc55d8acf15d62fd49288acb156a34cc7678d651c6d420684088f69eef38cc7574deb9bae37aa793cf270ef9498e38986030e5d42b66858ec90dba3c1a938d27121593c3678692629b4724ec6d151f3a3e63dda81dd271207540d68f99034a23749c449d8f0d2235))) (q (q (ReplayFast.packedGroup 6 0x402669087650ed63bbc50a876711ba402490a838112221d9c775848d265d4bf63b4839325fa4a2283bc75d14ea28f44da876d0ed232546a98a0d1c023da47928d9d1c6a3e4c4888767228240e46cc88dd0eca3bbc6888d971a8a26ac7158a091c5238b47b58abf1efe4af43a6875923fe2f0c5e9920f0eb61dfc7128b651006135483b92631fd64854272896f2586263c938929b15763e9c7cc8da11d5e38cc2498984a4c71d743b79233100640bc2f085d520ce44dc90b8d0aa0ef0fac2738feaa3ff1d743b791ff20ee1da28ffd09f1fd141de0ae875d0e9a1dfc729876d0dea1bdc3b387590eb6200c9198d5b0eca41dc3b18ebd23fe49343bb8775213e18648eb9263236a4adc753872f0812143c83c50778eca1d9c1c99077213e1d943b38ea706ea1dac90a83db1e964c4c3ba933d840648c46f051ff838a48ac8ff9228a49b080c92651ad8ed20e4c8d690229a7f35046d98f6d1a7d399e6558ca90eca48f47ec52ef9f9e4bbc8178e669bdb3f646f68eaa9a63437c6988d0ea67718a43138782a6733e6471b9141147d419e2f590669b8749946248f129d831d9483f8ec0a403073c0e292011b85499e98d8e9b24ce48ac60f8c2322c23c4a66dccdb19ba37e28adcc9d02621db47e3870b22b54cde87680e519394cd62e685d92291432e865877ea667386c66e8e70a6633bac997c9852249487e90f8768a5134a243b44f1f8eee2bcc78f52fd9a16433c97e50b78c2242da857c8f9215e23da996c6bb0c2e1cb2995c6bb0c2e1cca77ed2b91b1943de2ee90f6a5732af455a8ad3257145de3be829322ed4bee5688acf1a0e2ad261ecc3d0ef9468671291a10efd486638c8e12a2571df489592191a19412e3be81f92095323e3b68c8f2396181c6854c8f8eda323c7988f2f25f53b8e10281c11dc54b2e3b69141192a4b2a707c765038a383a993c76b264e3bf43ae932aa3cb0abc8f2532b8ed61dbc0b2810b1fe14ca625f8768a64f4c9c149877ca64f427c3b5875d0ede05947f84efd9dfa1df2992cfc70269322e81c8d991b1626ac7158977131a269c8008a0b1c523e2450a8a071d5e44d46455323838e081477152cb947a40e46cc8d8b1b4626ac7158a0f12ee26344d3900114163e1c7b48f251e023dec7c98a051f1238b47b58abf1efe4af43b58a17226a49c468892caa6431df436b85d11fd54c7e8f9920ea63b1df4341877d1a0a41d2722ce450ef94c6e0e291fc99eb3e647ca8cf4a6331df489b8607205e41d2812c521204948f61db923ca32b0e048ca4d7f983e30a47654c6998d21d9a964cfc7099204c2892d0371b32362c4d58e2b141238a47168f6b12ee26344d39001140a3e747cb929b1576354c5068e011ed23c946ce8f7b1f262afc7bf92bd1f4244947d38e0b259141466c9873520a21cc28eed31123b931a67978c68993b32740965047a08e35fa98bc45d24a930ce882861104be3f446198c3f245149f625d8768990f0bc47f64cc58ba60f6c90a4cb588463a147ec8cb5198a321a75fcc591d7d43ce7c68d411b62315c5b28f7921e649f298ac79b02654c4e3b3900321ee3cba61ec29324814a063b386192501307660e8c252192087c61e51619e82342408e8130980b301409852dba5b63d9a846d119211948369069160a6231d9c30b83c11fc52ff67e087769c5f1d9c3038e2ea23f0f2488f4fa3a20a184430c8fa30eed3b8e3b28ee300ae2ff284bc767072a425a987c767195a32c41db91caa61b17742e891489e97185c7a5530b87260ef474a53098eca025c7f953078eda3cbc6858713203d4c166b88d10a60710242118ea31fad4af655f92bc9d3b1d8c22b8e9c98cf1dbc0ab90da98b3316463382d8a603416c6f2825ca5ff3cbc6f38cc11f9d4bf62ab8fb0a5f713447ff52f986ea01443b152c781ca040a910c7651e4e48443ba902f07023f627b2d29309c13e6e46e87651f3a3e6c50b8eaf1dde322e6458e329abb2b947198f8d1d5e35746d08b691f323d947bc4d6986ea0e043b1877500a235a28ddc9a72586263a78ec76301d63c727b2cc571a662b8282bd1d1241d37ae38887131bd5399e3ba804d031a399a769ced30ec5350e7ce8f9b142e3abc7758d429c1f383c8fe4fdf8ec60e5c7ef4d9b9b3e4abc5068e011ed23c946ce8f851f2626ac7158a091c5238b47b58abf1efe40e476d8d9b12ee26344d39001140a3e747cb929b1576489c56a8fa720ae3e648868f649a6f354c5068e011ed2362c4d58e2b141238a47168d371b3a38d46968f6b157e3dfc6cb898d134e40045028f9d1f2e4a6c55d922715aa3e9c8dd8f9924424b1a97bcbc5241d4bd681791e71de54bce81791e71fb1376e8af8d0ca3f737341788f0723f6376a978c76520b20dc477952efa5de1d926edcddb0ed54bbe7e787eb1d094bb604a809d1a1141fe83f876f02b6427c7f44dc78e16371a862c777072e4312975c777038a476a8dccfa72371316e80e8c5b1ea146e65e9920e9b6f123c2418d26a0ff12ec3b452cf9be23ccc96750a9a15236228a6c775229a3e845628abb244e2b3c83f8aeb23a1443e88787649adf1d346b7528f823a038c09751479a160f048a351838eda482c91791831a15383e74d8c250eca1dac707928f1d6603ec6244de38d76184c6f1520fa41e36da626cc4d1b6d3bfe77f8db69b1336246db4d739ae6) (ReplayFast.packedGroup 6 0x3fc48e6825b03fe49241a191d49c131c2c3b790970eee1af483f87670d721aec40191cf1bf6042c395869321da07147f891cd1c1249e41a0828d01fe3984788915aa6af12ec3b452818ed212ec86d4e598ed2427c25d93550edd38763b4815d09761dba84bd0971c3a1da2927d24f1cb1387625d876ea12f41fc3b386191006425c3b484bb0d3a387477c910118ce1db270ec7690976427c9aac15d1bfd425e84b876520fe1d9c30c935502ba38748768768a6ab425c35e8803239e41fc3b3861926aa1d8c1ca8e712502356c64e876d0ed21a7477c851122e14d563b2907f0ece18640438c9d0eda1da434e839b1df23f942889170a12f1af483f87670c32200c8e790970ec603943b4869d07364a147f28d5b23a632743b693550ede057477c851122e14d5625d87689b5b38ac6d689b7192a269a867c767219e186487b87670c320e548a450e984424922671cce31d5a4d3c3b450958eea080c14d909499c732c483f8767195a32cc6748ce319ce43a43b451ff83823b2c11091fea6a734947a04f639ec63b6a78ed07f0ece35541c98763010e011c78e5351931e3bac961534fa13e12ec7f851eba4c241fc3b38d5b077a47aa99cc50b1e0d42f66ea90bc9c4f49f43bf909f1d4d33d681791e724293c6e6a990391b3234446cb8d45135638ac5078f1b131e269c8008a0b1f0e3da47928f011ef63e4c7198eaf140e3e247168f6b157e3dfc95e8f2119ea3c6c7198eaf1b42389c7758a16984b307c612807f221d4aa6349875925521cb26a3cd47258638cc7578da126713a867ec8ea11d094ace1de92b2998b33143b2534d8efa404435c86d524a54d2e3b6870b1ac212bc80f5349a13e062a82ed05d04ad330e6618e82a68f12ec3b74c039eca40627e6c763010e08147e68c0301794d161458e16a53b081494e51ffa45647fa9a1d26109c14d066e6928ca67f49843b24e0392da380c4b7531399c633a4894526399be3394894532f95764bea955d2ab00923ce28dbc76d0a52491a647cc8f0ecd4c0e20f9302a6474c8c3b25025a04a1dba972d2e50edd3dc67b8877ca10332ac84052fd8c221cb282ed10504461cb27b7c70b055e37ec39850098efe1dac3b6852902e934563ba92ab00b937ae6f5876aa3e341fc8f8530399aa4c0a76fcedf0efd35ce6b9877ca0eb41d43be517f8cfe45fa771cee30ec93a7674e87689d533aa43b24f7382ae3dca722c2091c89321e643877c9fef12fc3b452f584124bd2979c20925e535be6b7877ca5cf4b9c3be50d999be4362873d0e70ef9398e6568e62996b107c65a52bf98424afa934d02f24d145ee919917aa58b40dc9625081995e4202787ceeb1eb1405e79485211fdd39be3b6841f239a384a7c7c4411d4d30ce7768ebaa5531da49548c331f1e18643bb8759038a44dc7378765202e3d2c90a867f23ce3a0a80bc75902ba1cd40ab876d0e161dfc3b584bb1d4d39be7c786190eee1d647ca82091cde1dd2619cf8f0c321ddc81781c5226d383670687630c3230cc7e54f8fa0fe1d9a7cac1c1040a44da6aed21f2222357289dc4bf0ed144961f483ed2031420684090af0ecd38c679481611e6d3efe83f8767076e1df491e85d520e949861df9260a2f31d9c308927ea4c349843b35117a05e3a0a8ddce291f12285c5028eeb23764002790cd971e42350a6c1c6b90d221cd28d9c7652366360c2e7923ca3ff3b346845077a13e1d343bf875d20ee3a9c3b550778eb641dc6ad8769250a1ddc0e2875d213e1d343bf87670eca3c148ff902f1d3e445c3b1839321323a541ba8cb4a22f17ac3ba85e10ede356c049808122ce4a0c3b6816102ae3fba8ffc7651dde356c83b8f050eb61d643b492850eee07143ae876f246626d43a691ff1786445c5e9920f213e1dfc7128a7516ca200c488876711ba3f647e78f4b23ba406484c872f1aaa1d8c7468cdd012602043cd8ebd22323ec40cc91790252055c4fe876d147a450464a8fbf23be370c77389851c623fac775912509ea28527dfcd53141a244446e87651dde40dc6cc8d111b2e35144d58e2b14123e1c7b48f251b3a3dec7c9877f0ece387c78d898f134e40045028f891c5a3dac55f8f7f1f7e26147188eeb1c4e3e6c89d8f951f1d3efe3b1877f092e3efc7f590171b9a3c3c008800d1fee05a40b582bb1a2945e684f9178a22f1da43b38d5b20ee1ca47f191e5222e39d47498774a0ef427c83b4e318eca17ac34183811fd638c490a50778eba41dc7f451798eba3fa28dac1c7038a1dd48da8776a0ef1d343bf875d0ede200c3b3876502ba055c3b4876d256e3fc475392330ed641dc37986e722f2491490a848b202549167a592171d9145e63ae876f10061d9c30b872f222645e283bc7650eba1d343bf875b0ede3a9c3b58a151fe205ac0b4876924661d648ff8bc302ba2f4c90792b702ae1db409489fd1c4a29d45b288031ab61d9c83b9245201210248138e130e3e12ac80150098ed61d947f586d50dae1d9c79b87691c9628f450a89b50eda32546a98a0d1c023da47928911228240e46cc88dd1dde34446cb8d45135638ac5048e291c5a3dac95e8d9d1c6a3e4c55f8f7f1f4210ec21f8d5b20f2185c80483d709e225bc961898f24e24a6c55d92fb1f4e2bac7cc8da11d5e3dbc82e92fd09721d8c5fb8d8f18f2007c00780131a3631ec3c091b723a1)) (q (ReplayFast.packedGroup 6 0xc3c83d8ef29ebb3ad40728f5d1dc234a494452b3a33e3c543b2810b216e18448828ed50eea0e0430c87771e66478c7d1902f0efe055c9598765070240bc090830f1e7641ee8cf86070c2e3d2c96f907a9e7748548cf52b3a33e1db438592b30ec603940988fc71c26108c7ec52b3a33e4acc3b250b78ed2042c25d8fe89d0b1d947648e8497fb37ec34e8bfca427467c90990b69d431d941c08ea0a223467c7918a3d0eda450481c8d991eb225dc4c689ad1b5a28247148e2d1ed64abc5068e011ed23c943bf9111189947a679491e91fe1379e8cf907f1e960f6c8e55223a446467a7b1d19f0eca0e0465a4f1f96ca3c7a8fbd1f7233d4586284850f1e0d43be10481c51d3e3bb49188df121de0c6407191609abb0a4c0238479258d46468cf8d5507364642963c10b258d36ae8008dab136e325471951e1a3c236ba90fc4bb0ed140c60ae9348a2233c8c579877722224af45748f9f2062487c81c8d9912ee26344d39001140a3e747cb929b265e3c7c6ae906d1ec64b0a6b2d02f239e0a4c378901ca66f47243bb52819bee1dda791d07f1221467e83f87669f37367c95789ab1c56283c5058f871ed23c947808f7b1f2636045028f891f36467a8fcd1f90ed144ae0af9348a0d33acc834912a9c47388c8488d891c3e3c8c7b350eb8a1a401a6a7c7c9066e1db46b0877e988f07f462352df87a64b7a93ad2750ec9425e15482c71a1a31747f64f1584123e8a873d09f20fe1d9c3b687650d76181c30c87770c221cac882877f0e161ae4401843b087e10a4873921520b21da48b881c51baa317c12d91cd0d961aac7af50e78ed244143bf876d22e20e046ea87751daa439a7a4cf291e913ac60ab8eb10f363c52985d30b0ecd4d1e3b491d5268e1d9484b87770d7a41fc35c86bb1006473c84c87631a9e43ac940933702ae47ac80c8d651f9e44646f3870924fa3cec7f74d658eee40bc2f59093052e1dd2940d07f0eca42643b180e5268e1dfc9408d5b1e0a474c0ab816109763fba940d3470efe41fc3b290990ec603948998131193a05747e3876d23a64c3c25d8d63195e17541ed86d720ea4a046b28e8d1c76301c6198e7320f2401493990c70626040a875cd4f0d7a1da483f91d50eca42643b180e5268e1aec40191cf0dda125c7ec8eab1ab60f6c64e91d29a9f200c35d86bd20fe1da48ea91cf212e1ddc3b290990ec603949a3876b1a9e4cdc3bf8ea709761da28e9c76d20fe1d9c79791cb247a356c8e9871321d54cde3b6907f0eca42643b180e5268e1d9c38584bb266e3cbc8e5923d1ab6474c875c13121163f1c87553378d9a4a063b285d5268e4a040ae87311bf61a4c8e4908320214a063b291eb1fde332c7e751d58ed2425c3bb86bd20fe1d9c35d8803239e475485c92811bf6042c39587210d2643b484c876301ca011c99b81311c761db47e38c1521d63cbc8e481c51e7a370c8d2877ea503200c35e907f0ed2475485c86bb239e427c94090ed21321d8c07292a7266e04c470e908b0eda3f1c6b0930f0efe12ec9a78ea71e5241e2940c80320fe1d9c3b491d52172427c94090970eee1ae435d91cf220a181c3918dd11f2a3dcc3ba876d0bd612ec7538ff10ed63ca47a5921d1e0e46bc96480e50ec60ef464c51af816246bc69150b989761dba6e8c77f20fe1d9c3b4877709763742691c767010e3d043b18d23217137466e89136a50347543b490970eee1af483f87670d76200c8e786111a5643b43b180e5008e4a9c99b81311c7638743b68fc7182a35843bf9281213e3542940c1c5250135466a8907f261e342c6958763008e03942f3876726ae35548278fcb0eea06642cc867d1fea331c3235357a0fe1d9c6b0877f261e35448b58fe50a1241e425d8ea6a503427c6e151d5a0fe1d9c3b491d50c2243b494093570ede055c84b87771006370472c8dfb02161a4c704877f1fe23ca40b2876b21ca471c8b74e099c121db272cd07f0ece1da48ea861121da37049ab92810ede055c3b688031cb2358c8b58d610efe3f6c880876b02ca4d3a7edc7690ece3f6c8588ddd008e1dd43b18393266639c47f18511204646b41ac86711c91440672c86bd20fe1d9c8ea861110064d5c3b7810b1fe23eac94081570ed243b48b5876d1ac21dfc8e7910102623b8c7e39329008e1d8c1c993330dae4a32994ce590d7a41fc3b391d50c22200c9ab876f02163fc47d586b9212e1ddc94081570ed243b48b5876d1ac21dfc8e791010262358c7718fc71b8239ac12a93291b86347c6878dd722ba45ba994c4bf0ed142e61c990b89dc71da4756934ea3ab1da48ea877f1dc63ab49a74ee3a6ae1dbc84b87770d7a47543bf928102ae39645e98803239e3b8c3b687690ede042c0e2931b24564ca43498c4924cd4ca63b4907f1846307c398910122c24ca46e14ee38ede1ddc35e877f1dc62b143ba8e2516ca29d451e89fd1b3a26d43b4876d192a354c5068f7b1f2641fc4888767228240e46cc88df0d721aec40186070e46460c6c08f11221a3c3c68889ab0216071498d90e11b2e4d447158ea71a3a08245048a1517863e1c71492711ed238b494d8d351e4a4cbc95c920f0cfa4c62788c76b02ca4d3a8ead3570ede4a040ab876d1cb21da484b877720fe1d9c35c86bb10061c2c70491370e614b8e12b92e304b544de882876d0e161dbc08581c5226e) (ReplayFast.packedGroup 6 0x1ddc1c08d190e5a35947ec52219daa1da4085829317fa49f491093550e59488626f86bd2582488276ac76902160a4c5fe8ed525261cb493e92869dab1da49a7876902160a4c5fe8ed502c205943b6876b24fa4a1c3968d931aca431410482030eca1dd4605914d0702305c97a8fed265a3b2490a52f58ed2080c149833505ae37c476292f50eed43163968d6502c21db46c981650ed63ca4149810b0ed20c8c9088335265a0b5c6f88de1039e1dd486287631b920e0484e8ec91aba485276acf290ed2042c1498bfd0efe3b5482290b69dab1da4085829317fa1dfc76a92b324221d3490490b782164a1c7f48d6124494ace9598ed5216e356c3b48777250a475c648900502160a4c5fe902f0412080c3b284bb0eea45341c08fe91dca055c97a876c9e473c8c7cd4d479e46351c8cf50e1a1c2467a83fd07f22f13c5678a919e9c3b3c548cf4f1b9e463c6a67accf5233d49d693a919e980741fc6015331a33e3c8c99853519e464d4284ad095233d388e7918e22998b33148cf530ba0fe4c2a867d07f219d3c867918f209ccf399c8cf51b3a366467a706ce0d233d3d2e7a5919e9f2b3e548cf5077a0fe41da7c7cf8f233d449683f9124a3bb41fc8ee530da0fe4c328d6d1ad233d46ee79191ba9c6338c48cf5201a402467a97ed2fd233d4cd683f9334a48b49148cf523da47a467a8f2d1e5233d447e88f919e9a7b34f48cf530fa0fe4c3a988d07f26214cae995919e991f41fc6474fa39f46467a828d051233d4cb6996919e98d341fc6344e2fa0fe38ba981d303233d32d665a919e99173c8c6455307a60e467a97fd2ff233d4b2e79192cb233d42be857919ea04b40948cf4d439e46350a69bcf231a6d4b96972919ea5d34ba48cf52c39e464b0a6cbcf231b2d36667918d98a5af3c8c96b4f919e463e4281dcf23207536a67918da8a2d745ac8cf4d939b26467a71cce39233d4a1683f92849d8b3b148cf5147a28e467a8ebd07f23ad413e827919ea24341fc8904e639cc6467a67cccf9233d4ab683f92aca4ff41fc93f528ba516467a941d07f25053cde79b919ea42b48548cf4d2ba0fe34aa705ce0b233d452683f91489b4b41fc6d251cba0fe472a7f1d07f1fc5470e8e1919ea28345048cf5169a0fe45a289ed13d233d442e83f910aa187430c8cf5099a0fe4262850d0a1233d42fe85f919ea2373c8c88d4f7d9e463df271bcf231c6d3cb6796919e9df33be48cf4e759cea467a797cf2f233d3a96752919e9c9f393c8cf4e5f9cbe467a63cd07f18f1396e72d919e9c3338648cf4e1ba0fe386a708ce11233d4a9e1c8919ea34b0e3c8cf50c78c2a467a80cd07f203137f66fe919ea00741fc80152738fda467a802c39b233d30ce30b919e980f183c8cf4f3b8c0e467a694c619233d3bce308919e9cdf0e4c8cf514d887e467a605c43b233d4b3e215919e98970f048cf4f5d879a467a843c43d233d2fee3f9919ea07f110c8cf5045888a467a814c429233d305e3f7919ea4b30eec8cf5069876e467a5ffc3c9233d33c61de919e9a7741fc69d4c3f8822467a6dec407233d3ace20e919e98bb10848cf502d884a467a618c41f233d3bc6211919ea2cb106c8cf5097881e467a623c409233d3a5683f8e949fcb41fc7f24f33a0fe3f8a653cf9f1a7d4bd68cf87750ed20e6c8b892f5094212747da925b194e31c48fc50b79daa1da4085829317fa1dfc95990b723c637c48e48f33038a3464623927d24223c9c84b92c10eea1d941c091650eda1c2c3978ef1023e1db43ba8fed1b9a30c4816877f0ed2317475981031b7a087c12d8235187e406c7308ceb19e22ffc3b18023004a006c7e8906924b2305a5ffd19f1ab6009c1c98ee09b7b467c3b48dbd24522ffc3b190290726116c60bc4a3204531768cf8c5d182e356c9668d7d04b60c24822821f207e05e491490090ec62fec1c9845b1dc2421a8b2c7c922c9311e149810b1a321da45fe874d1ac21db43e484bb1de13b568cf876902160a4c5fe877f256642dc88286191e2a185c3bb84bb23c637c48e48f33038a346477881570eda3e8c76a8c2d04b61c2c8178c470eea3d74625919f0efe1db43858c170c321ddc88292cf1fda37346058df920363acc3938e610206117433d8d270a9a481c3b192290046305661f8fd0a59f41fc3bf876d0e16356c83b8e9321ce1cd27aed07f1abe425c83b8ec2a16f048c85b52b38526042c3b48bfd233e4acc3bf90b702ae1db4385817f14ea05745e9829302161da43978d61239e1d444018b65178a48447f68f2725821d9446e8f5d1aaa0e6c1c9877723c637c48e481c5259e425c0988113182a4b3480a81b304b53d7683f919f239e1db43bf8f5d077a0f041db87ef0ec638bc07281311f8e04dc8564f5da0fe467c3ba91cf0eda3f8c801843b087e10347ae877505262e9c3bf8f33189a1ddc578914d02623ad40728e54a29b467c7918ac50eea28f44fe8d9d136a1da43b68c951aa628347bd8f93228240e46cc8fc7026e491c3b58a1509363bbc7878e011e1634444d58f691b02365c9a88e2b1e4a49c4504929b1c5238b47b5914d16ae093c96682d69ebb37348e7876d1eba04c47e3813709123ae2959d19f216e055c3b6877f0e161da4149810b220a186478a86111f463b543bb8765205e1dd48f18bfd1e660e0495984271cde10a47e38f5d0262))))) (q (q (q (ReplayFast.packedGroup 6 0x48f436b85d51fd6200c7df4e858eca3a142f08fd8a50f1cbc40187309a3738bc2588db6a5cf41443bf876525ca042c3b484bb25ce3ab47f852e7a0a21dfc3b292e525ce1da425d810b1cba346c943923d1a7a17542499214a50f4a1c3b292e502161da497390510efe12ec72e8d1b250a3a4c78287770eea3de40e182970ec649e497780e523ba3b24827907726594a1e3b484bb250d346e6598caf195638bc2559306a5cf1da425d876525ca042c828877f1816453460b92871fe239747c78f2925ce35548148eb3200a46947378777038a346c9258de3196632ac98384af1b6f485c4018d929a371d8c072816b02d23ca48bd84771dd2494c68d86b91b6e4aa439681991b8641dc6bd8fcb202a010c6794de38eca305c3b490510efe4b9425d928702163fc47c792e71cde1d8c07290050eee07148148d5502d605a4794909d1bc61aec2f0875920ee3ec46e181991af63f2c80a8043020200446c352e7a5ca3ca42448fff213a378c61986bb2466400c736872e9fff3cec84b90029bc74b94085909d195a1aec2f08de3265a4aa43bb8dfb2106472483a52e58ede1d7497252179e76485a828d0511ffe487c97391db0eea427c9a551dba43e071c148909f23b54b9e3b28fff20a21d3490f92e71ade1dd477390a5213e476a828cfff0eca1d3438586cf0a5241447828fd91f9e3d2c8ee91cb0d763ec49958de90e6e1c142b783570b0233b48f282e31dce1acc3ba87630eee1da48ce8f45038e1a34730917f1dad41463b28fff20a238bc69e9215229e409491d8e770eed40962488d6ea29f38bc69e8cf10ec61d34385914f204a3be43bb923b22de30dc8b850258e9a4094367852902ba44cc2488704a2674c942428502a0a31d943a692cf20a244cc6b087691b964632899c4b10ed141467ff8765242a41442588768a0a30f6c69e92cf18ba33c43b192611ab61d34812870b0a52422c8288737239e1da484f9133210612ac91a84e30a393ffe3b28fff0e9a179c2f09067205e487c367825921c24c3c82d8c9e9fff1d342f385d50bc23cbc833902f243e1c2c3678c0b229a305c1f582591ffe327e8298343213e3fc27ffc52920b618b426a8fff0a3a327c281534b8e9a1b3c294876507021a0c66292150e0a3d2c35d8f2f2695476e3b2903f229e1d34385852923b6371c6b7867f21060b5c7af825b220a0cbc6b04f5fa1061b3c2948f5f067e398476f82ab1e7e36aa6e3c76f0406371c7f48fa3249a3fc419192f31a9d476e3678dfb23b6420c16f8e3d0d4e3d7c9265051a0d248f482891e51c5d4d2e3b78c171fd2400c979815726961da26d5c77f0e161d943a690f50e62441461590e69cbb39743b74f79a1324c2c6198f2e9bcf379c8fb84049edb15047974c0d8efe3bfc7128c0c9b6736cc7b68f789ccb2d6411a8b56a0db3894836877ea63f4c7c3bf510b9de6442a6c1cd831cc932063b68f2f1a16320480150a9974e483c835833f215142867fd8ca121413dd67ba8daaa14f12ec3b44f779b423b6c7bb5199a58638ca7bccf79233138167028c1b214d43a66fb90e904ad372e80287771b960abc73a505d838a41727bbd2c31eed46668cc8da6a5e705743b484bb0edd3eee3bb90051a521a747dd520d9e76483299fc209267e4bca652cca5240936c668892c31c663abc6d08fa11f3234cc7d38ae71b62432491f911a98af2b8462b8f7916d2369c6c68f671b1231d47128f8a9a6f34dc6cd8d1120fa230c04f88c4a41b1c4c3994d4b9e0e1dac6a5920d1e5a1ddc7de931a9cbf157c2b48e5e980b01fc6028ff29e47427c29e8fe8a5b3263496c8f22a5274a4c35e877ca407073c6898256a5834a4c35e877c9c9b1b2c366928aa4331db484b9218a5271da494984ab1c9a1da496092031e5232e43b290f11b9a137c26d84dd0d8a47ec79d8e3119b6300a8fdcf291b9a47ec3bf924702be1dac78383d12159480e9a7876899734a4c8788e4d0ed24b0426d82091c864d3c7378763010e08247948cb91bba011c91a909f097612c49aa8f15240532e66e68e6b017a04fc3db8f06a5274a4c26f8f331e2a1da426e929309be3ccc26d8e4d21e21cac25d909f20461c8c3618e9519aa32e4960876519963fbc0ab876d093a4bfc28291fb1e69332e3b2876909ba4a4c26f8f3309b63934878872b0976427c81187230d863a5466a8cb91b9a4b047948ccb23f641847e78f531e7e323a665cccb255943c694984df25e643c2960c4bb0edd39363b48e4d09761dba726c7691c9a1dac94984df0e4e3ccc26d871b269e3ca40af84ab2019393694984df0e4e3ccc26d871b0d861af48e78e4d0efe1da489184ab02ae46da726c77d25e63d446e68fa90ed239340ab8161269139367268f290a72043c7f84dbb9b761d92910ce6f0ec54c968e784db264a3f1c98a4e5d82ae397276ac76902160a4c5fe8ed524424b049a3872d09764a1a910d22113fa367476a876902160a4c5fe89b50eca237425d909914ea1d8c0728d191ab6312c8f58c9d23a605743b68a3d18022f4c3969141192a35849628d11268e354c3bf8eff1b2e2f149088fed1e4e28347128c871ece35143ba8ac51ef61dac50a89ab24163e4c9a88e011c5636049388f6914124a6c7928e29157a38b45698f6b1f42309c5b2825505ae0cd47f84d198ed21d9476a810b05262ff47999285212a) (q (ReplayFast.packedGroup 6 0x40bc90a8c891e5245346058dd52526057490b872f1866342c82c8d6718bd435e25f8768a22f11b423b90dea0bb356c9308e6aa5fb427c25d8dce982330440a74d0797ea1da278ccbf50ed1337666e90189d430e047504f7f9efe3c646838abca1eb2fd43b44e399e5e3a525facbf5214e38e43bf90f518ce1db271cce390eee2fd484f92fd0efa071439690a720ba1dac88b8ed31cba1db288bd1171f2a435a82ed09f214e3a9a97ecbf525fa1cb46198f1520b92fd68538bf5213e38e43bb8dfb0d261a5c3468c4f0efa39443ba8bfd23923b9c9068765244a1dac7108f3f0eda43043858f63095a473480f4f8d8d2e455c6fd869305b22e9c5e98d3315ce3e3462b8adb18b2347c86f922f1a5e43cc6c690a91ece2d5c92752259bae4452906cc4f0efa427c6fd86931c721ddc90681c505b2429c104922524621dfa88ac381246948965fa8c4f0efa429c84f8f151bfe4304912520d97ea429c906877f222a436a906d09f214e3fa48538bf5189e1df484f8e5d0eda1a3434b8ef3218238846eb920d0e6638e43bb8dfb0d2639443ba81c517fa47248f182d91dce385468f90df1fe23ca47d783351e7a175c93a8209214648d279ec775038a1db43be8f3d207e18fc321876504123b648c490a3024e3f247f9856319fe356468584d520153cf63ba877d1e7a082485192349e7b1d941c091b2989f313c6fd909f1e7a1a4c6fd90a717ea427c25891b10eca445c6ff81570eda4834860877f05aa0b6493782b3266a1c147418e2120de1b548c55335a66a3d343b151b189622fd43fa86931bf6429c84f8e390eee0b548d88e831d16330c8f685e10eea43e41458d0109320dd41f883f50ec63ccc74a91051e5e3afc3b68d1f1e7e437c87d876a9a033734349868d0d2e37ec8bd8dd71a021dac86f8f3f1a3e325c632928b18d946c65fa86931bf638e43bb91b1247648d48bd934ea4df49bc91851179de6445a750cea1198a48f2627ce39038a1dda5fad0a70edd41763b28e390eee1cb482e8f3b17ea1dac7648cf497eb49f47138bf522871dbc0ab91429df744a4961510da21a3bec627876aa40f481c8ba5117a20a3c5488b825698d340146344eab8eca3f647558cd124793b061048ec1267d3a5e4b7896d1c063a5a603d005180e3f928efc2091fe54b6e5e28ddb25b5413e619876d0efe1c2c37290e71bda3b1a8f0c1570eda1da40ae8ee723c2427c3fa84bf25de413c6ea928923be1dfc6b0870b205a473480f504f8cf6413c3ba51df82ba055c3b6909f0ed2477c6ea928918a21c44816901f1e524d3a977cee70ce619d46ed8774a3bf1da46ea8d0f251246b468f90050ec61ddc6f891df18d60b2470b51e18ed21a4c773909f17f9413e77386791bb71df4101901ca0a334a48288e38a3eb473c8fa51918ec61df48c8820d01c6376a6bcc76301c635e28fad1f520a3201c3974ed78efe3b5c400901aa5cf17847334ed39da61dd497390510efe1d942f58381242a331490f868307021da491a84e309d63d2c2f58e531e6e48f476486bb1f6215246eb8e4b0ed13dd627384ed1e6d3b4e3b484bf0eca3c1481f81c71d8241443bf8ed31786427c99e4ed39da63c147608a7511ba1d9477790371b323c3c8a08d111b2e4d444d68fc31b5a283c77592c325ce26147ba8a0b1f0e413c8f092c113fa28147c48f811e4a3c047c28f930ed232544da8f211f063dac55f8f7f257a38cc75792ef207e071c828877f1c4a2d94972908320c63b2c75e909f1fe205840b2833d147a28548c282d71f2e3684140929b1f322aec8dc815d25620cac9475083936a26148a08d1125861da464a8e331d5e40dc6cc8f2116ca427c3b4877f1c4a29d47f8816102ca28f450a8f971b424a6c7cc8abb1f4e483c5e98dcb04460cbc7ff877721061a7486c4ed39e0a3b0453a88dd0eca3bbc81b8d991e1e45046888d9726a226b47e18dad141e3bac96192e7130a3dd45058f87209e478496089fd140a3e247c08f251e023e147c98769192a26d47908f831ed62afc7bf92bd1c663abc977903f038e41443bf8e2516ca4b943b183751fee427c7f8816102ca28f450a8ed31f2e368419e929b1f320964831924d15763e9c8178bc3241e48545e98d73065e420a960c4c925824d0a86cd0d922e13b4e3b487650ec60dd47378fff1fee3b4c6f0918505ae37ec77391710932128486c8dd70eee1ae42ab91ff25d2347482650d98ed234a48eb8c470a1641e486c86bb19b24a228eec10902d23fc2782c765209e3a4c78291dd220a34a479d8c330eee3a1479791190ed2070c1ba92f91d2a40bc3b18d551cea35a40c68c63055a0a0486e8e0ca3bb1da482790191e0a472c8ee8f78a3c31fd43b4504f8eca305c625904f23c23f949428768a3c31d9460b8769200a1ddc8f0923d1b96346a8f0c765195e17541ed9215092248ec7df504f8eca34a479d8f4b0eee48f42ea9215247612447df4f798eca4b94828877f195232ac9888c4b18661aec2f08fb11ef235548028e850ec61ddc97c81930386413c3ac90771f96038c0768e15021e4782827cdcb26594a168ee92ef0eca425c7648c471a16175490a8f0518ba1b5c24285030a1645c28eed097188e1d946fd869d0eee47747648d0b1e0a175490a909f250947763b284b126214bbe828877f243e3ab484f8ff0a50b070c79e923b1f7f) (ReplayFast.packedGroup 6 0x42cc8e791df02ae28f47bd8f9318d22f4c6fe8af30eee420481c8d99196632ac8368131252a1d8c91f917301da039476d89852682365c8478d8b1f2e26b46d6929b14123e1c8dd8f691c5a3c947b58f7f097e4d3c7b88ba702ca3ca45b28d8921762f1490d8e04a52b3bb495f87691e7631a47378e8f19e21d941048c249ee3429c3b787691dda4afc08a91451e76425c38990b3239e477c0ab8cab195e32cc9a781651e521dfc98384ad25dd3bb671391450ed2429c3b791430eda32ac6578cb31dda36dc08791cd095a4c1a776c7691dda1d8c7378c691e763a3c6ad8cf10eca08047b88ff3027e4d3a776cc691bfa3bb43bb4e05a19a3d9a95fc769214e1dbc63491451e76349468492bf0ec638140b2815f1e521dfc3b691f521764a5295fc769214e1dbc73792bf0eda055c8954e0598d20bdc8a28f3b214e1dbc3b48e050eda055c0888eb1239e0b948fa90b31d1a3bd473c8e7324d6310c6084e058ed2381425892bfa12e3cec6348e8f1fca356c60b92be9c0b429c3b78769228a3cec38990b3239e36dc94a51458ed231a417191450eda425c853876f02ba3cec8ef81131f8e38149519219021e405a951c28904fe34343bf82f102ca4a8a702d0a70ede31a479d8769228a1db484b82e302ba38140998fc718fa31bc7f287131c9d31be6558caf1e76472a63ed145214e1dbc0ae8c7d2432389a702c769228a1db463482e31a4a356c7ff8e6f0ec648a417b81f506454516853876f02ba44aa634d0a718d245143b651c39e761d343848730a2fb1b2c3528ec698d31df4634917d214e42ec3b78f29269e1da285dc7691b6e1dfc82e91cf214e1dbc79d8719212e42ec8ef8157095a407a8efc133026a356c3cd9221200545f6853876f02ba427c7f44e91a14e1dbc3b48db72466341a8a2c76f02ae44aa634d0a70ed21dbc0b2934e9bdf1d64683505d8e9a341a97bcbd30ebe1d6c3a892f69d1f425c8014dfda4fa1dbc3b49005195e32cc6fe869d1d1e41746ad8def0eda38bc634815d0ede1db43898d252692451463e877f1e6e3a443a6917d0e6d3a463b2877d1d22477a82ec769200a3ffc82e4e8fa4fa1dbc74790970eda057c8e14e8f8ed21a7493e876f200a32bc6598dfd1fca400c6ad8c170eca470c7d792870e5e1df48e782091fe604fc7a84ea98eca3aa473f8e8f1bba1e4c04c80a11f663ce47029107032a18f463791cf1a0d470e853909f1fe131a684b8c689d2304fc7484e818efe05947404defa14e450a82ed0a722861db29a0c9851e41423e4c6898f130a423c9614c69a00a32bc6598dfd195631a4891cc1720053846171877c9f53429c7f752c1a52627f2786c775196e32ec3608f0ca1672fd4791d2330e5d372e37886f717e935b63b684a10e2246fa823ccef208e35b28fad1cf23ea48cc5fa50a58e2638bc25591bea5df1d448b54f198e9e3c6299fd33f214e427c7f4533fa526055c99f529f866e37da87ac5e11e5d44264c689aca67f1db499f91091dce1da487a929f203a4bbc341867f214a19e43ba8dd51b9543d68848487214e43d479186e70e9a1dfc84f90b31fe13c8e87a8ee7267e40740958f22a2131db4884877d267e1da422c92c121ea48cc90b8fa909c2356c9308e110eca3c547f9872f021e448c9a792b702563ebc9a08f509f531da487a9233267e13243b5912302563ea43bf870b1f461cba960c76902ba395a66accd51d2944268539109213e1d943b6876908b24b043b590a720ba057487a874d1d4e1dfa82ed0a71fd144263b484590eda4cfc87091090efe41746f791c30ed605949a751c389924b048e184e10ec649647dc810f0eea3fc47188d04a0bb1db499f90e122121dfc3b484bf20b944263a69109021e4d5282ed05d0ed6427c753505da67e43843b484590eda132496091c309c21d8c82e8dbb1bba1dd4087934f1d4e4d545fe8f291f6e40c47258d4a9bdf1da422c8e831bde3fac919877f20621dac0b2934ea0631b5c26484e12062384299fd33f1eba1da299fc76d267e1df485c8ddf214e055c84f8f089ebb3d74264876b267e1df4817921f0d7a42e46f7877f02ca4d3a7aed33f205e487c3be86bd1d0642e491984591bde1dfc85384e124c249647ae8765040a1dd48188d0b26421dac84f8ea6a063485c71890309a8335046d95049a65e4ae48249226a173429c3b7521f8ed24cfc3be921f2172435c0ab810f1bbe3c226e5cdcb253245c286bd33f0efa1a0c3ba82050eca498485c902f0eda435c33c86731a1e437c0878ec11e52429c7f850d788b2133c94984e09d8319cc33c876d1baa12447ec871123914cfe1018209267e3b043ba8765182e1dbc86b867b0cea41643b484591eca427c6e78ff10eda3ca46ea84c9099e47243b58fb50e2e3d0a82cc7691bf61a0433a867b1dce1dbc84f8dcf1fe241647e08f290eee1a3c83250d79d821dbc8f390d7021e3fc46b3876908b22ff65fe917b0526126282cc76f1fe2373c3b68769182e11647b284c91f5e1daa6b3cec1267e1dbc101877523ce043c7f88dcf0eda08243b28c171fd21da422c8f6509921dac0b2902f242a3224794914d18163ebc8e48d670d86349c2a4815d242e342c82c8cd1199e317c6528e3ea39345c4627ceb3203d359e760933f0ede479c0878ff11b9e1db41048765182e3fa43b484591eca13243b581651f5e))) (q (ReplayFast.packedGroup 6 0x3bc43b5927d22853bc63b58eed0eda429c3b78ef1205e082418a8fc30efe41743a686b90d761b943778cfd1ac2439c65a92a523ce37b265ad0a70ede1dfc82e874d062a1ae435d86e50dde33f47768cb5212a1dfc3a6876d0e163be43bb8d6120ba1ae4104902f214e1dbc8f39171209e042c94b4cb58eda429c3b78209205e1dfc82e874d062a1ae435d86e50dde33f46b090e70e163bb48f39215246a413c65a90d11ccd33f6104876503fa40bc77686930d1a4cdc8f38cfd242a48d47348d6b1e053f0e7e18ef18ed63bc4853909f1d4d3bc677884bf214e1dac3b7877f20ba1d3437286ef1f463944734934e9ca31a743bb8dfb214e1dbc67e90a30eea427c7284cfd8d3a1ddc0e28dfb246a33f486f810f1c82347c8f18d5e9f471dfc3b6874d1f463582778c76b214e3bc43b7876b02ca042c7f853379bf61a4c34e93369de3429c3b7877f20ba1d348e78ef10e561a4c76a4ef18efe417435e86f10d72473c3b6870b0e9a429c3b78eed1ac23be43bb909509263bc4618876521ce413c74a930b1ab61d8c08580e51be642f40984c318eda1dfc3a68e1d1ac13bc67788c3123aa355a84ac76d0e9a358482e909520524b3c8ea8e92a3bf1db43888d6d205a4a1a787c76b03ee07fc70590391b323c3c1028ac50eea08245e1877d142a477c5e9902f1c4a427c25d876f14ea394c99f876d147a4d3c4fe8c951d5a36744da89ab1b4645b471a8e2b141a36dc7c98a091c0238a47b48e2d1e4a3dac7bf905f016602c40578d3d2552261434184b9097a1fd477583811f7e35bc88a89771ae6483c23a898d080a49c470c8c0b25362d9455d92fb25722abc5568f0b0ac246948fc505f897629d47298a3d142a1dbc99f89fd136a1dac0fb81ff1c1640e46cc8f0f0eda32544d58e2b141238a47168f6b1b4628347008f691e4a477c104877d205e4d3c756916d1b6e08143ba8bc317a6389446f905f130a1a0c25c84bd097e3bac4bb898d24e24a6c55d92fb1f222fd498e8c4726993e463b58eeb147a28546ce8e351f263dfc4da876d158a1dd43ad874d16ca483c95c8f91155e2ab446188c50ac215b41f18e5b23f1417e46f84bb14ea394c51e8a150ede4cfc4fe876b03ee07fc70590391b323c3c3b68c951b4628347008f691e4a26d44d58e2b141238a47168f6b1b3a38d47c98f7f23be08243be902f269e3ab48b68db702d205ac1028ac50eea2f0c5e98e2520be011c056803d00a61d8c4618d111b2e4d44938929b15764bec99087590eb61d34401920f16ca4ae4969920b219d4c8625d876f0ed6394c9a78ead22da1db43be8bf523aa1ae49908dd524a646b46188d62a0bf12ec729876f0ed61df49a78ead22da1dd482f8bf523aa45bc5fa86b9265a1db43b5925318623cbc8b28eb3250e358c36b92890a1e343c6498e9d2016021c87f5321a2de1daa82fc7750efa1dac401905f0ed61dd425d8e530ede427c7f4934f1d5a45b43be875910061d6c3b68db709761dbc84f86830fea4c848388d0b18664a1c38891bd19a64a2468787771e3a347c0e292651e2541c63b68d1d188e4c6c92990710eed34f681791df09761dbc96f876b1f86394c9a78f291a7a45b6919916f21ca341a69ec76b0efa12ec3b7909f1a7a4d3c7948e530eda36dc954916d10061d6c82f909d1a3a311c26a8ce3263635b492990270eee41cc25491c0a13b1dac3be909d0cee4c847df91819a1640ce6199032a13b1dac3be905f213e42746258c33236a398c94387770e2246046e1509d8efa122484e516d8eda1df46db876b1a0e4cb48b691d50d72494c6238c3120f2143c94352a98eda1df495487590cfa4d3462390749a7b1df472e8ed30ed93f0e25f8fc3062212ec1018775213e397496f876b04121d948178381198a34f2948d291269d34f63b68765213e34f460b934f066a0b5c6f881cf0eee3eec6948f6d23ad34f63b290a5247a3f627e1c4bb25be1dac104909f1cba40bc7e191e71a7a33d27e1d1e71f854c1e3b68cb3195e32ac7ff84ab260d40ce36085491f613f0e1048765207e2d94605914d182e12ec53a876f0406427c72e8a3d25be28543b581fd03ea382c81c8d991e1e23747778d111b2e4d444d68fc3267e27f45068e011ed23c943b68dad141238a47168f6b257a40cc4da927125364cbc5758abb269e3c0471a8f931efe3e848ef8bd31c4a12fc3fa84b919ea12547a583d717fa0a4c7698c791fda2f1463d91f520ad40ce25d876f269e3ca41018775213e39743b6933f13fa4b7c3b582090eca3bbc46e8a1514ea477c5e98e25205e261425f91e7097a1fd425c8cf51dd63d2c1e883d51da62f1469e903f16ca26d47c8920f0e163c8c8198bfd222a47242718f0d1e6e42b269ecd3d214b1db484b90a4a5bf12ec3b7909f02ca3fc269ec7651a7a3f62733c7651fb2399c69e92df1cf931a686f9170a3bf429c3b7815d1cad49a67fc834f0e9a49a286ad13521aa1daa747d0a726aa1dba692ce6f1b49403e8e782e3201d45163898f229e67126c296901e9ddb3bb4853876ea2fb45f43bf4cd599aa3cca776d33f1dd94afe3a786930e613c8e7918d069ddb429c77691430ed93c7e5e9877f189a4bbc78f4eed9dda4afc3b48f3b184645146928d5b245248847475145a14e29d44fe89b50ed232546a98a0d1b3a1dbc77692bf022a451479d90970e26) (q (ReplayFast.packedGroup 6 0x40e46c58da3141a380469c8977131a49c494d8f82a1eb175487a5315a13e3fa2992cf2925264c9480681512629431e3bb90c71fa93a9e74c8256a62b4c5409a53538baa1b3493e52d99d3239aa7e1cfc325b142268449352a01340249a95145a28a4d4a853d0a71d4d480e90193529e933d249a94f239e464d4a859d0b326a53a067409352a5a34b447c652fda5fa4d4a8a1d0a722853c7e9688f1ea67f4cfc9a94f479e8e4d4a8f0d1e126a539768538e5ca63f4b4498f4c0da5a230326d8cfc31b6134de7e18d369fe3429c7f851dda6a6429c8ee52c7a58e4d4a909d21326a544469688fc322214d269a49352a1df4d249a94f1b9f863c6a998cfc32661388e9688fc31c45319e8538c66a5973f0c965520fa5a2483a94dcfc325354b5e7e192d6a0773f0c81d4da99f8636a2689cd1326a531369688c4ca16b42d49a952a5a54a4d4a95bd2b726a549ee93d9352a46748cc9a94e53a14e394a918d0a72461422e84593529aeb35d49a95139a2724d4a8c7d18f26a545ee8bd93529e533ca49a94fe7a14e3f9a889d11326a537fe8538dfea1b7429c86d4faf9f5e4d4a88dcfc322353d9e9688f669c6f3f0c71b4f999f863e627d5cfab26a539a67349352a24b429c7535007a14e37fa98bc16126a53876086935297eb04249a94ed582ae4d4a8e1c16b26a54cde0be9352a22f05949a94ca7a14e3fc27f7d0a71fdd3fa68538fe89b03042c9a94e359f862ae45678ab515962b9c6ce8e351b0226148848eaf1a72368495e92b91f322bac6978ca69b97175436b927ca1271dd476e90929aef429c6ff533d8d9e49f2808c6cf24fb49f48084e83a4fa3a0a7f5d27d1fd537a693e8de89eef0b9c3be528185ca1df28a3c2f50ef9351e17b877c985f0bb43be533585de1df2861c1f50ef93b16188877c99af0bc43be4cc185261df2893c30f0ef9366618b877c9f2707f43be50f7841a1df294ec2890ef941268369048a45b48b494e4c05980a1d9290dd21b0ef931a66348768a68b0ab49a25303a6061d92823ccbb208d4b9e9738764984b30943b24bff97fe43da8ebcd2923ad3e167e18f851f253dee7e18f7b1f2538d67e18e351f2540de81b8d98a07340e46cc4f819f863e0269ccfc31a71490e7e192429eab3f0c7aa50278ebe341a857cd290e613dae0ae93529c5b3f0c7168f6b215e387c7cb929b21994a7e853929f1fe147a69a9877d04124bf48f490269c87390c89387689c87429c721909f1fd1390e9a98d2902ae1da43b6869d200a3c8c6b0928725de473c39c877d203a390c1488775214633046408cd70c4a3b1412c4cc1998e330492d5127a6a6057472b51a79cde469a8b6ca1702822852767cfc31d9d4a766858d050baa1dd494e876497f72fec9a9876d0e16417440187691ac23d3478a927d213e4d3c8e6901f22da449c8615103a4fa440a910cbfb1e9a488499a4fdd9fba1df26c8c6bb23954b465e1927d17893e0e7e18af31ed240e46cc8d8b135638ac5048e2912ee26344d39001140a3e747c18f6b257a4cbc5758f9f1576354c5068d9d1f0e3e147c98f7f1b624b7473292d09c7348f471c4f25a69e1da2824c77715e241227b4d353267e27f26cfcfc31b3e4abc5068e011ed23c9495e8d911b3225dc4c68d9d1ef63e4c7bf8ac50eea2d9471289a7200228147ce8f9725364cbc55d92b91f4e2ab47cc8da11d5e38cc9618edb1c1608dc6178c391186351c46f9147250142be7e18d53141a38047b48f251b3e26ac7158a091c5238b47b592bd1b3a38d47c98f7f1b2236644bb898d134e40045028f9d1f2e4a6c9978abb25723e9c9058f99215e3dda6d2d14917f63692847cd97211d3f0e8538a74a6a7429c3b750fd9dda44d496e8764a027404c87e80a526a543f687e876a9e2b1aec82e4d259a4a1d8a6c2c1cf220a40140d8869b1b09479e7979252a5b340e46cc91291a1e25dc91792d8a11330cc79150099de63c8a81ecd7d207a40227bec70b25dd34b66ce8e351b3e4abc5068e011ed234b47bf9141156a4ae45658d8d15ce2e7c5ce906b1b6a34fc3568e871a5e426c7be4f819f023c92884cd8b255e28347008f87142e28247758e2b12ee4422778cd0b19123f3a9aac769200a1a7460391710a2245aa93ec76924fa429c3b7909f26a949f693e876f267e49f43b78ef125fa1db2778cef11da612fc844875b23ce49f478a92870e161dfc7e1820921461dd40e3909f267942268f38f15250e1c2c3bf82091f86422485187750522071c1919291a13e4a428f3cfc31bf61a4c8f390a3213e35da7e1cef11f86372c769876c9b97372c90a876524fa445c82e8e530efd445e93e876f1de23d2c35c86bb0dde3b2488b93372386394c3bf5117a46a445c6eb870f250d3f0e93e876f1f864bf43b64fc3a4fa1dbc7788fc3239e1ae440186ef097e3b527e1d27d0ede08247e18ef117ea37bc82e86eb24661d6c3bf8e1d1ca61cbc3b687130e224c5c08592b70912401c809850f0a1a44948b88dc924414c5e3b78e530eda1bd43759235262e11dc6eb810f1a4e4adc87785110a1a12ac7839003224a31fc6ad8cbd23263fca877d171235a40143b187772636308c8774fc39f8641747134fc3a4fa1dbc77891430eda3b4c8e786b910061bbc7e18ed59c3a3b546b192549f87200c93e876f1de2450c3b68ed30d2638747d5934e9de3) (ReplayFast.packedGroup 6 0x3f5495c4c1ba62a49ec69487770ec606347e791cf1a0e3b743ad8f69136a32546a98a0d1b3a44146518f05142e38047c288dd1e7630cc88690370ed645046888d971da2423c4d68dad141238a47c08f7f134e40045028f9d20ba1dfc88b81c7183641dc6aa92cf1cea318c7e88c5324ae35e460f91fea4af4c546948af30eee3f3c8e78d071dba41743bf875b1c4a2d945e9920f0466434c92b8c451d9e49a451e82cb1c5d35e688b8d091a3a35e408a922d1a1a0bec8464c1b983630846119166a4f74c547e791cf1a0e48cc76e875b038e41743bf90991e461d8c746927b256a46446aa8777031a30a478290090ed60bf47404c298ec6081412b804918523f32804d3151dba3f3c8e7905d0efe341c0e392331e4649ec8c88777201245fc95a8d55136a32549878e9122823a3484c88dd20ee3c143b58a17222e36fc5fa8fa9024a46549738d0b0baa3aac7f54bf5852e261498a8fcf239e3b7482e877f222e341c3ad8e251ed22d945e9920f059e2fd470e8ff9046608ec11e92dd20fa394c51e8f1a9b7f4c547e791cf1dba41743bf91171aaa26d464a8e912282071c7f88dbf1cea0b748838d791c2936fe6c089851c3a2fd498a8fcf239e3b7482e877f222e341c3ad8e251ed22d945e9920f05523a5c1658dbf1ff23734119823d1fd64b742f58ac7207545fe388917f1ba60aa468f909f1b5d40267e781c718a60a2c7b0527b9f9e3b7498a91cf20ba1dfc3b6909f1cb93b7676e8769262a3f3c8e78d0724f640243bf8807227a1cba804d2bb262a3f3c8e78d072012071c93d8b651bb6498473d8dcd13fa36749408f7720d2312c8368cf10ec6305c6ad8bd322be335c99a876b142a382c7778eeb20723d644bb89b5255e28347008f85180e1db451e8c95242e491469c89ab247a3dfc7158a091c523d548c8877715e6466c74f8d09247e3b6c9a89271253645848828f9504be2374662833921264cc49075161974e341c5e9872f100e458477f8fe51ece35546bc90cca323341c69490050e5e4ad695a9170980f427c72e50099f9e4c548e78d070ea21dfc8048e530ed940267e791cf262a376c95d8e7b1b9a341c3a8877f19ae1dac3b4900924663bcc9408cf11896305c6ad9217248a45847f28c070eee466c0e191b323220aa47b04ddb8ed24c547e791cf1a0e376c3a8877f1de649fc81f92bb2242337484c92811cf61ddc3b18cd72336070c3b591b3010e464415482b305b9376e84f93151f9e473c683927b1bb61dfc403913d0e5d376e0e392bb24620b5a7e7cfcf2576376a82ad1731a19495e0e08e9e9f9f1da47e785d5213e495c6fd869320aa461c7738cd51c360fd47f8917b2469386e98a92331a0e1cac2588e1a99ab1a3434b8eed0ed6375c91a83f107ea12c466a5257a4ae3f3c84f85e10baa4c5489e928718563fc479490b522263ebc91e8d0b0ed64a0c3b68f47262e42ac3bf8dd70d724172941c5e10baa4a0c1fb8ed299bb3cec66e8f229c5f3b548034fcf9f9e427c8034fcf8ed212fc76a876d24ae4c540e38fcf1a0e478435d927d1c5e4d1483f910520063f8c7978dcb0ed541fe83f82569fc74c5468386bb1daa1db47f190031e5e1b343bf909f1f1d4d163b484b10ed239bc3b190050eee06349a28d551f9e478493e8dcd038e3b543b69257262a43d481f8e83205209641108d61250e47f43bf8e8d1da647fc75e876b1af23eac63650f58ed240143bb8ed51f9e478493e8e2f262a341c35d876d21ea3b4c36b8f95239543d63b48e6f0ec640143bb93451daa3f3c8f0927d1c5e37343b6933f24ae4c543b590f521c21cc287ad3151a0e3a34391870b1f5e43d487691c49c5f37343b68769267e4c546ad8cf10ec638bc96790050eee4d142588d611b6e4a1c3bf923d1d1a372c3b59117238b45cc6364e2f99e21d8c60b8d5b262a341c35c8769267e38bc91e86cd1b961b4c3bf876b1baa45cc8b88dfb0d3a1ddc84f934523893f3e0e387691daa1db44da9257262a1d6c40192331d223f3c60b8cf1189644349939171256a42cc8828256a56b1c7c2888fe4a64f2f4c3a6920f1daa1db464a8a3d1aaa40143bb8763031a1d343bf8e250eb62d940e391411ed2095c8ff8221247e47f446e8ed31e364c9c4c251fd8ec601247e64fcfa62a1d343bf876924661d6c0e3876d24ae3f3c3b58ed304ae44f48ee82591d9a4a1c61d8f4124ba1ddc7368e6f0ec647f495a4e6d9cda400a92ec769200a39b48eb51fd809247f40c68221012e3f34032806324b93f3e3a6877f0ed2445c9a752579dba495c3b6902f262a3f3c3b1876924ee1dfc82e8f150e9a1c2c35c932524fa4d4c6e68e4d0d963cbc7e38dd51de24cf480f80af1e5239f2778c77f262a1d3493e86cb1e2a417435c8e4d26a61db4769876b1dda3bc468590e709b234c2992c6b923c219cc6ea909f264a3fba778d31520ba1ae43a68f1524fa4d4c726923d1de149de92b876d0ed2081496f8ed30ed53b466c58ed124ed3f3e92b902f040a3d2667893150ed239bc3b68fff06ea4854769876b213e4494653877f1f5e3c543a68f48a4af4bf43b44c2f8ea21dfc61792569d0740fc12b4fc99b1e3c6a652cca51f9143d680c90f524fa3a0c7e78cd11b213f56938929a989f313c8114fc5a03a316c7e253159ed64c527c1cf29269d4b8694d92e0a247448c7f24da3947a)))) (q (q (ReplayFast.packedGroup 6 0x3c8c8b8849d09423ed492d8c4f0ec642446c68f0d1f861b046408cb119893c365ab8b59234218bc988914d1e1942463b4876d0d3a40148b8849b239e34a48ab90910d82038c64091f1097a3a92730cf9325be388c90993371e52310498a8bd31b123d9c46e8ed5147a26d43b4876d192a354c7808fe9130a450481c8d8b135638ac5078f7b1ed2442469c8f7f14123fdc7d78eed187a2e9c7e7877507022b143bb8af3038a39848618c331e9644348d08a171a2238a48478f5524e24a6c78f912f1d2e41a46238c8d1e624b0c799849f1fae38cc8a68c0b1e1638d2861cff70ed24c547d78fe91daa26d461e88dd25be3104711933724263e4c3bb81c51cc24bbc8618f2917a636247b3933f1ed23bb45d38fcf158a1db464a9141147a261479191cf24363fb462787632006363487e82a91d2e34346d18e1f22e6285c9148d711cca3c6a87ec7631f26430c99f8f691fd226148f790fd1a1248a491f91731e363afc1258b56a0072e7484882c722e647bc9144c4f8ed24c547918f691dda1dd41c08ac50eda26d422d8e6f19e242646279003097a12e46058c471e1a46846858cc51d4a36347fd8cef22ad3986794931517a636247b38f691dda2e9c7e7877507022b143b68c95228226146fd92330d2e1a3416c8d07227e455c9128e610e56363450b8ec31cd2368c664845b1cde33c48a484ad197640347fd83631936340c86f5213a66e3ca4620933f1fee3ebc61e8fcf0eea0e0476a876d0ed24c545b28ef3207e179490987511a563df48e7935523c21d8c8238dfb1ea23fec72382531a06462c75f4cc591ba28f43b68c951aa63c044c291412072362c4d58e2b141e3dec8848d391efe2824776910d1a163444662920b1b2e423c9a08a17237649c492192e0a3af312c360931123ae37548a68e5ea25f23746a98f01130a40e46c589ab1c56283c7bd8f69221234e47bf910d2342342c6889035198a482c7018a172333466471a4e23a69e1da27d3ce031f4d3d2e1c091a31e963a8c90a4fa79a224b0c7198eaf1aa63c0481c8d8b135638ac5078f7b221234e47bf8da11f323e9c6998d8d15ce455c71184650cf644ba96fd2df0ed13fde3b492df0efd3ad674c8ed91def43848e78f229f5f3ebc9a78768987b12fc3b44fe99b023fa461e87651f9e1dd43b48ef71d6a049407280e701fa037c07f8fed0ec639bc6788ff71caa1ddc9008df1210a0b5277bcef7024e3304817921099831da46c08cc11a7a1a4c34e92ea9a7b3bdc0938c3d0eca1da476a876d1a7a1dfc98a8fcf0eea36646608fed1b9a36048e68c0b229a1c2c6ad8381239212742508fb5260e4854798908925e2342c62f8ccf1949422678690889b333bdc6ad8c3d0eca3f3c3ba83811fb134f63b48127187a1d947e787751a7a484277bc769187a1d947e787751dee34f43bf8d99267e04c47e38ed50eda30f43b2870b0ed23f3c3ba83811b0233047f891cd1fda04dc79b8e4b1c2637343b58c471d7233148c08dd69b333bdc8178ed50eda1da461e87651f9e1dd41c09315239e4a040908d99224e341c9198e7b0efe3c64828870b0eee1cbc6c081c51be20b54630907b242939ee61e87650ed23bdc7e78d3d0ee93bde3b493152422473c77b92331a0d3bde61e8765262a473c77b877f1daa1db490b8d071f9e1dd41c08e7b0c8a46cc8bb876a9cf730f43b29315239e3bdc3bf8d071daa1db43b490e11e4639b480287771b02330494f8e7a9def3b543b6870b1ded30f661e91cf1c22341c74c8769246635dc76a90270eda427c7f890eb0efe1c2c77bd0e10e5d43ae84f8e99214e43ac6608ef6a1d7341c95b87692466373419b929f04ba1ddc88290051e4645c424490ea9aef427c6bb5027987a38448e7902719824a0409381251cba1dd476e805721ee39aa72ecd0724663bcc79190271b021d443bf8e5d0eda408c3b18047258e38ec3bb900524ba45c428685952322431c2838fbb2446150c9098dea9c7738ec6098c6aa0473bcc8a28d0724663c8c6c0845b1cde447c8a49023256a1224283850d2446484c67b5181a47a3a8c8c04da59cde36928d1c76d188e13548d153398a0a4ce2736d2b5182e39b27e7d3151f9e473c76e86b71a0d3b763b493151f9e473c76e905d0efe341c3ad8e25038e3da45e98b65241e49ec7668c2b1afe382c8ff91051e7630cc6518ecb221a237491f89b51ca61db451e8c95228547fe98a8fcf239e3b7482e877f1a0e1d6c0e38ecd1c16394c98a8fcf239e3c8c615876324f6305c68392331dba41743bf875b1c4a071c7b48b6517a6483c3b68a3d1d2232544da925d1cda1ddc6aa91ff2456063491f92dd185223748a1ced31e361dac4c28d811f1d30ae98a8fcf239e3b7482e877f1a0e49ec60b92331cde30ac7918e531cda1db2615c3751dba4c547e791cf1a0e1d6c8828ca3185648547a5876b22863d2293dcfcf239e3b7493d876d262a41743bf93171daa43ba93dd3151f9e473c6838edd0eb649ec8828ca311ba3cec619910d206e3da45e9905d241e450464a8f051a2226d46a9876b142e365c8478a0d1c023b444d689a71b5a40045048a051c523e747c092431f0a39bc60d4f85a62a341c3ad8f69136a32546a98a0d1b3a38047c28f7f246641743bf8e2516ca45c4250849d1ba638e42ea8feb1d5633341c08aaf158e2ae484f8acf1cba) (q (ReplayFast.packedGroup 6 0x31dc78592db1a5a4c4c8354e65a67e3da43b18e651fd2261481c8d8b135638ac5048e291eaa385c6a98f01141e3dec8848d391efe38b470190cca2e7388c6a39003220a4c546198d290eee399470b81c515e63bb48868ef316ca2f4c66b8d891ece451c76a8a3d136a1da43b68c951aa63c047f48985228240e46c589ab1c56283c7bd8f69221234e47bf8a09267e3fdc61e8ba71f9e1dd49858e8304b63a6446e8f4b1a22285c6cb908f268246ec9389243253643348b99229005200ac60a4e659cca46849148f931fa538b681c8fe9130a442469c8d8b135638ac5048e291eaa4af49978aeb1f3e25dc4c689a7200228147ce8e171dda44346a98f01141e3dec7bf90cd1c5a387c8b98087245223748698e3722362b946998d3e9c2f4a7470b501da62a400c6948af30eee3bb4619910d1de62d945e98e2319ae36247b389b50ed23b543b68c951fd226148a090391b1626ac7158f6914123fdc7d78c3d174e3f3c3ba8381158a28f477384870cf619d48f09241203a25bc6ea923311ba3d2c8178f9312ee45c46888a17251226347379029259e4d048dd927120421d8c7eb92432536385c644912ea007388c8018ec50ed236f489190050eee071461e8f610ed24c547d78f23239e388c8018ec51b7a448c7378763200a1ddc70b8af3254e469476a876d1fee3ccc5e98cd71b123d9c6a39147147a26d464a8d531e023fa44c291412072362c4d58e2b141e3dec7b491091a723dfc504933f187a2e9c7e78ac50eea37ec15492ef1d2e34345b289771c3e45cc76d8d5b24524d048dd92c3203239948698f9724863b3c7198c0b253636347858e35173e2e748ab8a170d5e33ac77491149b7b388c8018ec51d3240bc3b493151f5e3c8c8e7933f1dda30f47e7877507023b543b68dbd188e34ac9448c7124b61ddc82381c51ff649e46fd9171093612f47529181229549e67b0876898e34c547e7877507021da47d78f23239e400c8178e99251234ac3b18e231d8a335c6e6933f1fee30f45d389b51daa3fa44c290050eee411c6388e17855a385a944ced50eda1da433d867523c2375491991711d6631747ec4d2b9c46400c7628f931d3240bc3b493151f5e3c8c8e78cd71fee30f47e787751daa1db47f4845b1cde34ac33d867523c248cc9444d2ba62a1da46958b651f9e1dd49008e6f17a636247b38eed174e1db492d8777213e3d848e69279055a313a801c769262a3ebc79191cf1c46351c8a38cd71daa28f44da876d192a354c7808fe9130a450481c8d8b135638ac5078f7b1ed2442469c8f7f267e3bb461e8ba71f9e1dd41c08bd3203a3b9c801923d224636f461f91f724b61ddc0e291ef1a5642645b28df704ae453461d8221220e48d47a08fb3022a4d3c8158131027a45b48bd8021181e3f144b69171211244428f7d1cf203a4a7499f876323de021c82a525b8eea1db489191f70ed24c5479183810d3a496c8b8849b0a0a475c64084bd1d4947be3b18087239e4074773933f0eee411c0e282a923dd48f68018769262a3ebc79191cf203a4a747738e231a8e451c99f8ff71dda3f3c3ba83811daa1db47f48e6f200a1d8c8238777010e07148b98d0d055248f461f91f723df3ce4689920323de08848838fb3022a44c4815801d026148f695391a50eda3ccc91e8c0b07ee48d479c8ffb18e6328472d523d8eea4c3c80c8ea3247a3ce47fd8ccf0aca331c65087830a5e345a638ce6f11ba4c545e98d891ece3da4776877507022b143b68c95228236f48fb8c471d66317479c8ffb1d423f5c6508a1718e2333c72d91811e5e14b489f91571a4236346d18b650ea218d46fc50038ed2400c9a751d7893640148eb500391ba1da498a8faf1e46473c80e929d1dce2f4c7118cd71b123d9c76a8a3d136a1db464a8d531e023fa44c291412072362c4d58e2b141e3dec7b491091a723dfc5048ff71dda30f45d38fcf158a1dd4794813d027e45b44b688c31c5225dc6888f55131a4b0c95e92711c663e8494d8eaf265e2aec6d08aeb1f3234cc5738db520061a748028d9516ca4b4488e8d210d82313c6d89158a23b34cc5738db51902390c658920b16b2494488e52d18ba6177c64050039c46351c7768fcf0eea1ddc0e290030bca3a8c12b8d1d220d400e3bb81c515e63b5451e876d228240e44da8fe9130a3da48848d390ed232546c589ab1c562824711916d1c523d5495e813d12da25dc4c6927125364cbc57588dd027e230c68892c31c663abc6d08f991a662b9c6da8abb1aa63c045078f7b1efe3e8499b8f29262a3ebc79191cf203a4a747738bd319ae36247b38d471b9a3fdc61e8ba71f9e1dd41c08ac5200634ac5b2825725a208846275003a39e4074773933f158a411c79c90030ea218d495250038ec61ddc0e290391fd226147b491091a72362c4d58e2b141238a47aa92bd265e2bac68892c31c663abc6d08f991a662b9c6da8abb203a4a746a98f01141e3dec7bf933f16ca095c80182211b623632711cfaf0ed24c547118ef71ea1388e98a87691f5e3ad471193371e523f3c3ba8ed50eda40bc96f87771cc20714773867b0cea3fb493c8dd5239e407c8b8902d1e454b7e7c9902f262a2f4c3b48faf1d6a4b7c6c48f671c46484c7948c41267e3da47fb8eed187a2e9c7e7877507022b1476a876d192a450451e89b51fd22614694869d200a) (ReplayFast.packedGroup 6 0x473c98a87651e9e1dd474c91532146316c3b5904b184a44d46908cb71976342479c81cf2406344c61d8258a26b3b5451e87690eda32547f489851ed634a461e92c1228240e44da931511be1d9462d876b226a34447908f9725363a6461291cf20963bb450b870b257e3d3c3ba91531db2442469c8ba725263734658916b220e1ddc8028c811e523c92883c1c5220e3a9a8b5d1cf0eca412c7768e990e16344c3a8916b1b4a37ec34e87630eee411c0e2910704c23eb47544dcda39e412c6e692411e9e2b143ba92c1136a1da45e9906d0ea23794952934ea0db3bb4685920b20da28f43b68c95130a450481c8d8b135638ac5048e291eaa4af49978aeb1aa63c045078f7b1efe3e84847929d1b123d9c5b28ca724a23a9c62691071d2e2bc48cc4c5ba62a1d947b587691a5230f48e78ed91b9a3b543b6870b257e3d3c3ba8e9922a6316c9208bd31b123d9c5628a3d136a32546a98f011fd226148a090391b1626ac7158a0f1ef64b048848d391efe2e9c46f8eeb234614a464589771eaa263476b8b651eae41b4721901b22da30d46538ea718763d047f98143181228546be927106164a6c821932f048a0afc60c8b9d155a3bf2653c1c5194d45b65b282591bee329e16882cd194e2e748b68d8d24e24a6c8244e439c864c0482d8df50eed3d5e98a87651ed63b543b48d29187a473c3b6870b257e3d3c3ba8e9922a63b646e68ed70a52490494e90a318b64a4c7f48d21196e32ec79c81cf1eae48dc12c8c3b186a3d04684910f1fe6301498480951afa0c2418190411a92427c9a78d3b207a4b345fc82d91a2a0aa486e4ed78eda14a48d1870b1a261d448b58ed721c6439465b8cbb1bb134a688293150eca3bcc6948ea7038a1dda61ecd07100e3c8a98ad315213e37fa98ad31517a63fa44c28ed50ed226d43b68a3d2282325481c8d531b163c044d58e2b141e3dec7e78775158a0e0461e8ff70ed628547758e0112ee34e44c68f7f134e40045058e291eaa4af47d08f6924e24a6c9978aeb1ada489434b867b0972445425e8475234a45c424f9311207e305c6058b651ffe47e47858ab51596303438591a321123a8c6858ec90aba1b7499d8ffca6234c543b48fe91daa30f47fb876b1ada489434b91a522e23f3c3ba876d214a4c447648ea11d32438489185112672373475a51a58ed23fa47fb876b1f9e1dd476a8c3d1ada489433d838108ba12f425c93150d2e28f44da876d192a354c4c291412072362c4d58e2b141e28547008d391dd625dc4c689a72002282c7148f55257a3da4938929b265e2bac55d8f011ef63dfc7d08ac517a6355473791a5200a12ac3b1877715e63acc8e78f77024e04946839217237a349c8d08c5d240e46fc6bd8fcb0e161c7c3bf920f23a24c3c7508d0b0082482c9a791dd156a470c565912d263d3ace3b490050eee071473787631fd23fdc3b58fcf0eea3b5461e8d6d244a19ec1c0845d0956469425e84b9213e4c5434b8a3d136a1db464a8d53130a450481c8d8b135638ac5078a151c0234e47758977131a269c8008a0b1c523d5495e8f6924e24a6c9978aeb15763c047bd8f7f1f422f4c7598d07242e46f462e91bf0e161dfc9078e2523a23a8474c80871db247a49a7929f25920cd40718c2f05b13ace3b490050eee3fa47fb876b1f9e1dd476a8c3d1ada48941c084ab234a39bc25e84b9147a26d43b68c951aa626148a090391b1626ac7158a0f142a380469c8eeb12ee26344d39001141638a47aa92bd1ed249c494d932f15d62aec99f8f011ef63dfc7d0931517a6411c3608c5d237e1c2c38987230efe483c7128eb323a340fc6058b6523a13ace7e787751fee1dac7f48ed5187a35b4912909f0cf60e043b6930f1d423a8c74c8ed91e72344c94f4c5d98ba3acc6f34d6d9fee1dac7e7877507023b543b68769262a3fa46748ce509421c446b68c6923ee317473792a7205a3acc7ec8de7080a1d8c7918e9919761edc8e7913122a64aac8509114a44b3f3c3ba876d0ed2489477386751f6a375468f84d3213e46dc3bf926d0eee1a7480291709fef3fdc7768c3d174e3f3c56287751daa28f44da87690eda32546a98f011fd226148a090391b1626ac7158a0f1ef64c545e98f692212282469c8f7f1c46335c6c48f67200644147798c331a522d94886877715e6071475388dd1e96344450b8d97211e4d048dd927124864a6c95e932f15762bac7cf8d47239e3ddc9408d07234240d49198fa69a8f3b5451e876d228240e44da8fe9130a3da48848d390ed232547769315200630cc88691051de634a43bb81c51d4e23746888d971b1626ac7158a0923764d0492192bd1f9e1dd47fb8f4b142e423c938929b265e2bac6a98f01141e3dec7bf8fa115e62d945e98e2319ae36247b38d47228e30f45d38381158a40747328cf123ee311c9818f2f24a241b49058ccf1b1a38d47fd8b9f173a38cc2a686a91df533c64da8ed5147a1db48a08769192a3f3c3ba8ac5187a2e9c71191471a8e4c545e98cd71b123d9c801910518663bcc5b28d290eee2bcc7768ff7038a3a9c7a58a171ed240e488688dd1a22423c938929b1cca33c4737845b1fd226148848d391b2e362c4d58e2b141246ec9a09243257a4cbc5758d531e02283c7bd8f7f1f422aec7d783811e664c2c8b9914d18163a0c7708fe11f263b148d092d715ba))) (q (q (ReplayFast.packedGroup 6 0x34963bf8ed51a4a37fc7b591e1239e4172692cd25038a4bf43b687690efe3b547788c8d0ed61b3c8088529220639146fc8cb721d13bc63b28ef11e2f3f3c78b4c8d9a4a071499f877f1daa32343658f011ed6088c9a48fa504b630b4952902f03fe08d4684900f1d6d3c0697e8a3d136a354c7808d251ed228347bd876d228240e49318f59135638ac5048f871a723dfc4bb877f19be339c8358ed50d962d943b491cd1b0226144c689a7200228147c48f5525c62d648be8ec720a62e9c67d8a171b1a2abc93892cb15724a6c46f92fb1f9e2b1495c52e39daa1dfc78a8d25038a4b8c11092491c8a37da8e6ced50efe3c543658ce519ce34940e292fd0eda3fc48e68e69254a360c35692e305b244147b74c8d9dda1da497e876d0efe3b5484f8e8f239a3c5482e86b91baa323468586cd1ea649f2692d2fd1a4a1dfc76a8757195a32c46548caf0d9a432c794927d1daa37a48e791e11fcd32b697e8ed50ed232b46f28f6b1bfd37963bf87570eda3c5482e86b91a1637947768f2b19f132b63bf8ed525fa1db43b48cad196636943b18ef31aea4bbc2568bfa9aeb3bcc7b58d749de74bf43b68cad0ed23bcc8b491cb190a393a692c7690eda3b542f385e30eea173431f92a11a494bf697e87689bff427c6ff5011a0223b5676a909f200d3b5676a8a3d0ed21db464a89b51fd2261498a88df0eca45047b58d29197e3c8c3888eff25761dd496091bd2252322c7aa8e99142a447a74cd3150eca3a646948f6b0ed232fc7918e8d1dfe348461e877f19ae445c612925ea23f447c76a8a3d136a1da43b68fe9130a450481c8f69187a1dfc98a87651d323dac6948cbf1e461c4477f92bb0eea4b048de912912ee26347f98bd324e24a6c99784bf241d4cbe99789b50ed232546a98f01228240e46c589ab1c56283c7bd8f69221234e47bf8e250eca1c443ba91bd22522b146908cab195232b46cf92b9245e343c6ea91ad1d0e48fc6dc8e7ea37b19ec22e91bc9b73348498d8db90eee073c80290c6a23f3b5451e876d228240e44da8fe9130a3da48848d390ed232546c589ab1c56282461e877f1c4a4c543b28e991fe63dac65f8d0725824aec3ba8eff1a4232ac69488df223e4bdc32291dd0ec643b48c88e7f25b21ddc5798041038a46247ad910f1a223c6c3b58a151e4248fc7758e292486342404e8da89fe73dac65f8d0725824aec3ba8eff1a4232ac61e877f1daa28f44da87690eda32546a98f011fd226148a090391b1626ac7158a0f1ef634a498a88df0eca2d947b48e990c8a447c97b9109141243b48c891dd0ec634e496c8ff30eee2bcc7bf803b008207148c48f5b221e34443b58a151e423bac71492431f2e4b0c95e929b1c664cbc7578da11f3234cc8f992ed225932fe98a87690eca4aec3ba8eff197e32ec8d38087196e473c61e877f1d323b6496c91532556344c0e78259066e4d3a960d2c10ed23dac9198d07239e478477f8cbb196e4aec68951a78ec6116c8d352c19daa28f44da87690eda32546a98f011fd226148a090391b1626ac7158a0f1ef63dac9198d072582442469c8f7f262a237c7448f9d187a1dfc3b291cf1fba1a3434b912919161a74579877717a61a4c9078eff1a422d948838e991c4a3b6403f91dd1bee3b3c94f8ff3047a38748aa52bb8ed212fc95d4effa62a1d947b58eff1a0e473c7a7877524823dac77f8d07239e4c543b28f4f158a1dd461e877f1a86335c50a8ed5147a1db48a09039136a3fa44c292c1221234e43b48c9511be3a247758c8b1f3a490c95e8f9725364cbc5758d531e02362c4d58e2b141e3dec7bf8fa11a52358c5e99097221a34449618e331d5e36847cc8d3315ce36d46978d41097e483a697c9b50ed232544c28eeb2282443468892c31c663abc6d08f991a5e446c5578aad241648bc2b0856d1b4a342c6e28bf71b1e0d5464184bd0972437c8e5908718f1425e76a876d0ed2422c3899097095a46fa6a1d3150eca3dac77f8d07239e3b62744cc3d0efe4c543b291cf1d121daa7ced0391dd625dc4c689a7200228147ce8d43260a285277fcf6b1dfe4bdc3af8769187a1dfc76a8a3d136a1db464a8d531e023fa44c291412072362c4d58e2b141e3dec694931511be3da43229109141234e47bf92bb0eea2b1484f91250ed6285477590a51c5225dc8868f55131a344495e927125863e8494d8e33265e3abc5758da11f3234cc5738db51a8234bc88d920b1b4a4b548e552bba62a1d9461e877f0ed24aec8d581c725213bfe3b48c3d0efe4c543b28e991dfe1dd425f909f2576071c91882d69dff3b5451e89b50ed21db464a8d531e023fa44c291412072362c4d58e2b141e3dec7b491091a723dfc50493150eca3a647b58bd3187a3bfc7b3877f1a52237c92091cf1eee049c8a290d525b23fcc6888d971e4246ec9218f9725361adc90791512576068c94891aaa2a32aec95e8fa11c4a2d945629151184e342c5568d1d18723aec6848c1d04b9490698a8765187a1dfc744876b1dd6285474c92411db238947b48b651daa1db48a090390ed2325451e89b51ed62f4c46f8fe9130a477462d9337066e4a7c12c825d0eee2bc40e681bf24020b4c6c28d37241d316e9a78768987b34a47b58769187a473c62d93150eca3b6419d934e9a271dd498a87651d32344c8518f3898b73dac3b48d29187a) (ReplayFast.packedGroup 5 0x347498d87771fbe433c92e8dc91905341e3b487651b123d347298a3d0eda3f248178ed51a0e32dc67292351b921d8c25f8e6f254243846c08775200e4c34900908b246237ec16c52359daa341c35c8f4d1b12394c7e48cb719ca1bb43718769205e48d489c934e99cb1d943b68ce519c148d63b28d89246a427c9a78ddd2352429c79490131cd53d367e48ed50eb63d343b191170eda42fc885876924423bb43898d930ed612b48df51179ca636227e4cd891f921dac88b934f0ed13f266c48e531daa3f243ad8d070d76319c8e786d71e5e1b5435c87691f06494a8e7d1cf24fa3b528e7ced51f921d6c68391cf23c2436a7e4ced51f92348489e87651f9e1dd43418381242a49f47ba909f1d913dd67768f750ed53b263b28d891f9e1dd41c092151d923aac7c7876aa4fb49f44018feaa27b348476a8d8918ce3f2489e8fcf0eea1a0c95b8d0724fa1ae484f91251fe21dac79487691b961b548f352b79daa44f47e787751a42319c7e488031d224ada89ecd211daa319c7e4913d0eea426c4018e91256f1da49198ed510061a0c6c4909f0fea449495b876b1fd61b5436b90711a15426e76a8d8918ce1da489e87750d0634847e48d070d72427c9a791251e521dac93e86d50dae479a672c4bf0ed133866708ce521361c4467488df147a3b546c48e2516ca450499f89fd17a61da44da8dd50d1a31a49438db724e639bc81691df220a44343bb901f1c0e4c6c7078f29232e48fc4c283391e36483a89eced518ce081489e913b0e224a1c3468768a277319c7e48a3d22764a866c492a10ec6081446f9141038e4c8c3b49237192a00fc02a9039222e4d3a81cd039267e27f44da8985221234e46ce8d53141a3dec7bf8d8b135638ac5048d8904b208f491c876923ba38945b28bd31daa1dac50a8f9d1c52427c7cb8f551fe248c494d834305ae483c77392d322c648d2690ced51b12319c7e48a3d1c4a2d9499f89fd17a6348478a8c330d76341c6f7920f1da61da44da8f23246632543888e930ed6285462588df237a1dd410281c72646096499891d91d7546f63b48ed50ed6362434191bd17fe3fac6eb87630daa343c9a78f0f231e39fc7de8db898971c4476a8d890ed248cc35d8c331f9e312c73687751cc640cc7d891b51aaa39bc3bb9225240e1d8c98d8e9b18aa011c6a64e939b121da488b934e9da73b546c48c670eca3b4c7e78c4b0ed61dd4749909f1f1d319e3b68fc99ca63622641cc83130a3f226c4cd890efe319c385876c9b131da46c48c9525fa1db26c4c7690efe3b546c48777215e3dac72b50af8e9a1a748574d899b121dfc76a874d1a4a3d9c5e98f6b1bfd)) (q (ReplayFast.packedGroup 1 0x394c3b69141147a38945b28fc9205e4cfc4fe8bd31daa1da44da8c951a0e1d3440187592466483c74890e121661c4495087750ba217748518d05221a) (ReplayFast.packedGroup 0 0x7e4909f1d1d3f267e48ed51e2e237c3b28d891e9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000110202000000000100020002000000000120100100000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000110202000000000100020002000000000120100100000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000110202000000000100020002000000000120100100000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [32, 44, 53, 56, 97, 113, 128, 169, 177, 184, 188, 253] 0x2000000000000000110202000000000100020002000000000120100100000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
