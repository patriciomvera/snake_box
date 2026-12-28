import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd0d9a244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd212414809)) (.fork (leaf 0x17627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x15a2744688b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xe65c5250)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11b886)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x10a16d) (leaf 0x1358ba)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e21441803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb035e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1d232454889)) (.fork (leaf 0x15a29451825) (leaf 0x2b5))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x108609264)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf25dd3b8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xc257d23c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11ee36270)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 15 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 5 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd65a5246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a32c2684b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1015fb260)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xecdd23a2)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbc5712e0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x117e2826c)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x14e25c47887) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb155b2b4)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10ce12266)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13225c43817) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf6de625a)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc958b240)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x124e42482)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 17 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x123896)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744d88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xfddf425e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe9dcc252)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xba56d2d8)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x114e2226a)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x14a25444885) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2374688cd)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10a60d418)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x64048)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf4de2258)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc5d84306)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x121e3c272)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 2 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 25 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1021f43c875)) (.fork (leaf 0x1c629c51883) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x104e02262)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf05d9256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xbf57723a)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11b62f26e)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15226448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424847) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb4561234)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134838)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x10a20c02803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf8dea3d2)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xccd92242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x128649490)) (leaf 0x1e23bc768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 24 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1fa2043e875) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd259d338)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xfcdf225c)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x129822)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb85692d0)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x113e2026a)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x12a23442883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdcdb2362)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x10960b414)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x13225442815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf3de0258)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 2 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 25 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd7da8248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19431825) (leaf 0x1035ff260)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1a626c4a893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeedd63aa)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1378be)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13224444885) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12781e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb355f2bc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10de14266)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e25c49887) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf7de83ce)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcb58f240)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x126e46274)) (leaf 0x1131ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 20 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 33 7 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd4da2246)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1021fc2083f)) (.fork (leaf 0x1ba2744681d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10115f) (leaf 0xffdf825e)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x11518d) (leaf 0x14685c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12a824)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbb56f238)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13683c)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x18a2944a885) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x119802)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1338b6)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0xf3)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf5de4258)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13a844)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3e879) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18220420821) (leaf 0xdadae24a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x19231444885)) (.fork (leaf 0x15a2a4528a3) (leaf 0x158880))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x106605262)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x13a25449885) (leaf 0x156ea654a))) (.fork (.fork (leaf 0x109151) (leaf 0xf15db256)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xc157b2f4)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11d633270)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10ea1b)) (.fork (leaf 0x19226444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1288a0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xb5d642c6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x110e1a268)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x3a05406805)) (.fork (leaf 0x1b62744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfadee25c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xced96242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x102a03) (leaf 0x12964b494)) (leaf 0x1e23bc688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 1 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1021f43a86d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd1d9c244)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfc5f125c)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x15a24446885) (leaf 0x148689288))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xe75c7250)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb7d68236)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11361f26a)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1141f7)) (.fork (leaf 0x12621441803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4588a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x108e0a412)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5a034)) (.fork (leaf 0x16a2644a885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12c8a8)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x11f63746c)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x10613f) (leaf 0x124818)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c629c528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1025fd260)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x340580a012223044010) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeddd4254)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xbd5732e4)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x118e2a26c)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15226444887) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe0dba24c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10d613266)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16e2644b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xf75e73cc)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xca58d240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x125e44274)) (leaf 0x1e23bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 20 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1c628c31823)) (.fork (leaf 0x13a2544681d) (leaf 0x154878))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xfedf625e)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xeadce252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x11c888)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11562326a)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18a25446885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b46e8cd)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x10ae0e41a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x78070)) (.fork (leaf 0x16e2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf55e3258)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc6d8630a)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x122e3e272)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 6 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x13225444885)) (.fork (leaf 0x1c62ac51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x105603404)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13225449885) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xc057923a)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1922a44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424845) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xb4d622c2)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10fe18268)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x9211404805)) (.fork (leaf 0x13a26c4981b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12e82c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xcdd94242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x128e4a492)) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 4 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 1 3 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd2d9e33a)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ba2744d895) (leaf 0x153876))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12f82e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b446885) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe8dca252)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb956b2d4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x11462126a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f23dc74879)) (.fork (leaf 0x14a25442883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x109e0c416)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x43)) (.fork (leaf 0x16a2744a885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf45e1258)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x120e3a272)) (leaf 0x1e23b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 2 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd85a9248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ce38c33863)) (.fork (leaf 0x1c62ac538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea19431825) (leaf 0x131832)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12b8a6)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xbe57523a)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11a62d26e)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x19226444885) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe1dbc24e)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11a884)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1201c02803)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf85e93d0)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x121812)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13b8c6)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 4 1 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3344)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x19231c24847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x130830)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1622444788d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xec5d1254)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbbd702de)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x116e2626c)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x12e23c44887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x105145) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xb0559232)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10c611266)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x7e07c)) (.fork (leaf 0x16e2644b887) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d82a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x120810)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x124641274)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc3c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xdb5af35c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x15a29446885)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x107607262)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x42004)) (.fork (leaf 0x13a2644a885) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11e88c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11de34466)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15623c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb6d662ca)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x111e1c268)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x6a0940a805)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfb5ef25c)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x122814)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x129e4c496)) (leaf 0x1e23b4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 1 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd159b244)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11e22c0780b)) (.fork (leaf 0x17626c4981b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfbdf03de)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xe6dc6250)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb7567236)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x112e1e26a)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x11621441803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1622b4548a5)) (.fork (leaf 0x16a29451885) (leaf 0x2b7))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x54028)) (.fork (leaf 0x13a2644a815) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc2d7e23c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11f637270)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 15 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 2 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3d45a875)) (.fork (leaf 0xfe1ec3783f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd65a5348)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xfa1b42e84d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x101dfc260)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1a22c44888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xed5d3254)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbcd722e2)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11862926c)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13222443885) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe05b9370)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xb1d5c2b6)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10ce12422)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf75e725a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xc9d8c240)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x125643274)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd3da0246)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xfe5f525e)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2744680d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xea5cd252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x11c808)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x114e22442)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x14a25446885) (leaf 0x140850))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xde5b524c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1e23b4688cd)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x10ae0e264)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6604c)) (.fork (leaf 0x13225c49887) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf4de23c2)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc6585308)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12263d272)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 6 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd9dac248)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x105603262)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf05d93b0)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xbfd7823a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x11be3026e)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x19226448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb45612c0)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10f617268)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5209404805)) (.fork (leaf 0x1762744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf95eb3d4)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xcd593242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x128e4a276)) (leaf 0x1e23bc768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 24 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 4 4 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 1 2 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 20 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd2d9e244)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xfcdf23e2)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a27446885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1298a2)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a2d2)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x113e2043e)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x18a23442883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xdd5b324a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x15a2a452825) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x109e0c264)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x60040)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf3de03be)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc458123c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x139842)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 2 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd7da834e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c629451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea19431845) (leaf 0x103e00260)) (leaf 0x3b83f06e8da1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12b826)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x11d88a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x119e2c26e)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15226444885) (leaf 0x142854))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12789e)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x11a804)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10de14426)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13225c4a889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf85e925a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcbd90240)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13b846)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 7 (by decide))⟩,(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23d45a875)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd4da2342)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xa213424845)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1005f925e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x11718d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12a8a4)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbbd70238)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11662526c)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xdf5b736c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x119882)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x10be10266)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x7c078)) (.fork (leaf 0x13e2644b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf5de43c6)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc8589310)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13a8c4)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(filled h 59 (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 19 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3e841) (leaf 0x133e604be))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a25446885)) (.fork (leaf 0x16a2a4528a3) (leaf 0x158900))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x106e06262)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf15db3b4)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11e80c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11de34270)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15623c4688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19216424809) (leaf 0xe55c3250)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb65652c8)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x11161b268)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x9a11406805)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfadee3da)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xcf597242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x129e4c276)) (leaf 0x1e23b4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 1 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021f43a85d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd1d9c336)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x12223c0880f)) (.fork (leaf 0x17626c4581b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfc5f13e0)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc8250)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb8569236)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11361f43c)) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1181f7)) (.fork (leaf 0x14621441803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdcdb224a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b4588ad)) (.fork (leaf 0x15a2a452885) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10960b264)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x1aa2644a885) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf35df258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc3d8023c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x11fe38270)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1141f5)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xd75a7248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c62ac528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x102dfe260)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1a625c4a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee5d5254)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbdd742e6)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13783e)) (leaf 0x1e23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19226444887) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe0dba372)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb2d5e2ba)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10d613424)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ae2644b817) (leaf 0x14e86c))) (.fork (.fork (leaf 0x105159) (leaf 0xf7de825a)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcad8e240)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x126645274)) (leaf 0x3dc3f8778ea1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 33 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd45a1340)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x15229c14827)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xff5f725e)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x10e18d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda13425845) (leaf 0xeb5cf252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbad6e238)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x115623444)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x18a23442805) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422805) (leaf 0xdedb636a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6e8db)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x105169) (leaf 0x133836)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x73)) (.fork (leaf 0x13225c49817) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf55e33c4)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xc758730c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12363f272)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 3 1 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18220420831) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15229444885)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x18c711620))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x105e04262)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xf0dda3b2)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xc0d7a2f2)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1388c0)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10d1fb)) (.fork (leaf 0x15226444809) (leaf 0x143856))) (.fork (.fork (leaf 0xd216428849) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb55632c4)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110619268)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11221404805)) (.fork (leaf 0x1762744d88b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfa5ed25c)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xce595242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12964b276)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x123816)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a624c29813)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f8ae)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2344280d) (leaf 0x1458da))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe95cb252)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xb9d6c2d6)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x114621440)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1f23d474879)) (.fork (leaf 0x12a23444885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x12681c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1e23a4688c9)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xd219424829) (leaf 0x10a60d264)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc3)) (.fork (leaf 0x1aa2744a885) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf45e13c0)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc4d82302)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x12163b272)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 25 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd8daa248)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d638c35863)) (.fork (leaf 0x1c62cc538a3) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1318b2)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1a626c4b893) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xefdd8256)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xbed7623a)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x11ae2e26e)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13222442809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212423845) (leaf 0xe25bd24e)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb3d60234)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615428)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2a04c02803)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf8dea25a)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x121892)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x128649276)) (leaf 0x1181ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 4 2 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd5da4346)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf21a42c849)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1308b0)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1a22444788d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xecdd2254)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbc571238)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11762726c)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x14e23c44887) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10c611420)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x7f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x14d86a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12d8aa)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x120890)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x124e42274)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1021f43c841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x19a31446885)) (.fork (leaf 0x15a29451885) (leaf 0x2b3))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1328b4)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4c018)) (.fork (leaf 0x16a2744c895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xc1d7c23c)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x11e635270)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x15a23445885) (leaf 0x145e84286))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xe5dc4386)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x11b806)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x10616d) (leaf 0x13583a)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11e21c07807)) (.fork (leaf 0x1b62744d81b) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd0599244)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x12a64d276)) (leaf 0x1e23a4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c45e4f0b9e1e3c2c54b4f0f95123b6c5454f0b9e1629e45434f0b9aae3c2c53b4d5794d23b4c5354f0b9e163c147848a6514ce293c5288d57140a287c7838a471e1b28d44898a369e0f28945184d5794a2293c48889fc9e133c147848a089e0b3c1477d89f69e0b3c146ae89e69e0b3c0478289d69e173bf47854f019dfa3c044e24efd9dfa3bfc4d84efd9dfa3c0c77c899b133a264c4ca898512e225ac47b896c9e173c2c7808f051e123bec6ae8a4d144a28c45258a37146a27144eb89e713ee282450f8a05140e27f44fa89e513aa270c4dd89bd016e142c4604f099e123bec4fc4f099e1235744f44f099e0a3c244ec4f059e023c144e44f019e023bfc4d94f019dfa3c044d04efd9e063bf44c34f0392fe3b344c04f0b9e1628945194f0b9e163c147848efb1aba3bfc77e8a211446283c5088f03136627244ec89e913f228244fb89e713ae27144d88d57130e266c4ca84eb117d355e4bf8d5713013c0e7808efd133e26844ca89871c3a2602785cf0b1df635747848f051dfe3c0477e8ef9141628344fe89f913d227644e389c9137626cc4cf89a11326262400b896b12e13c1677f8f0513693bfe4d48ecf13553c2e77d8f0b13f53bee4f68ed913dd3c2e6ae8f0b13d535764ee8ed113bd3c2e7848f0b13b53c267848f05139627344dd89b5135235744d54f0b9e163c244e74f0b9e163bec4dc4f0b9e163bfc4d34f0b9e163c0c4c84f0b9e163c1c4be4f0b9a9635244b44f099df63c144db4efb9dfe3bec4d24eff9e063bfc4c74f039e0e3c0c4bd4f079a92351c4b34f059df63c044d14efb9dfe3bec4c64eff9e063bfc4bc4f039a8e35144b24f019df63bf44c54efb9dfe3bec4bb4eff9a8a350c4b14efd9df63be44ba4efb9a8635044b04ef99a8234fc4af4ef59dea340a77bcd011deb235c67f4ee99dd22f5a779cee917a93bc67748bd29ddf3ba45e84eed9dd22f3a775cbcd1dd323345e54ee7801224bc0054ee5801224b40054ee3801224ac0054ee1800a24a40034edf800a249c0034edd800a24940034edb801224540054ed9800a243c0034ed7800224340014ed58002242c0014ed3800224240014ed18002241c0014ecf8002240c0014ecd800223fc0014ecb91b2233c4754ec991ae23344744ec7919e23644734ec5919a235c4724ec38f6e002a760c7b500153afe3d9800a9d7b1ec40054ebb8f5e002a75cc7ad00153ade3c2800a9d6b1e0c0054eb38f02002a758c77f00153abe3be800a9d5b1dec0054eab8ef2002a754c77700153a9e3ba800a9d4b1dc40054ea38ede002a750c76d00153a7e3b5800a9d3b1da40054e9b8ece002a74cc00b0eca002274bc00b0ec6002274ac00b0ec20022749c00b0ebe0022748c00b0eba0022747c00b0eb60022746c707000d3a2e38280069d131c0c0034e878e02001a742c6ff000d3a0e37e80069d031bec0034e7f8dee001a73ec6f5000d39ee37980069cf31bc40034e778dde001a73ac6ed000d39ce37580069ce31ba40034e6f8dce001a736c6e5000d39ae00386e3000939a600386e10009399e00386df0009399600386dd0009398e00386db0009398636480029cbf1b1c0014e5d8d8a000a72dc5d7000539662ea80029caf174c0014e558ba2000a729c5cf0005394629a800a9c9f14cc0054e4d8a62002a725c52f00153926296800a9c8f14ac0054e458a52002a721c52700153906292800a9c7f14840014e3d8a3e000a71dc51d000538e625880069c6f12bc0034e35895a001a719c4ab000d38c625480069c5f129c0034e2d8946000a715c4a1000538a624f80029c4f12740014e2588fa000a711c47b0005388623080029c3f117c0014e1d88ba000a70dc36b001138661b480089c2f0d9c0044e1586ca0022709c363001138461b080089c1f0d7c0044e0d86ba0022705c35b001138261ac80089c0f0d040044e05867e0022701c33d0011380619d80089bff0ce40044dfd866e00226fdc335001137e619980089bef0cc40044df5865a00226f9c32b001137c619480089bdf0c9c0044ded864a00226f5c323001137a619080089bcf002418f800a9bcb002418e800a9bc70bdc0024de185ea00126efc2f30009377617880049bb70bbc0024dd985da00126ebc2eb0009375617480049ba70b7c0024dd185ba00126e7c2db0009373616c80049b970b5c0024dc985aa00126e3c2d30009371616880049b870b3c0024dc1859600126dfc2c9000936f616380049b770b140024db9858600126dbc2c1000936d600282bf000d36ce00282bd000d36c600282bb000d36be15880009b5b0abc0004dab855a00026d4c2ab0001369e0bf80009b4b05f40004da382f600026d0c1790001367e0bb80009b3b05d40004d9b81de00226ccc0ed0011365e07580089b2b03a40044d9381ce00226c8c0e50011363e07180089b1b03840044d8b81be00226c4c0dd0011361e06880009b0b033c0004d83819a00026c0c0cb000135fe03e80049afb01ec0024d7b80f200126bcc077000935de03a80049aeb01cc0024d7380e200126b8c06f000935be03680009adb000403580029ad7000403480029ad3014c0004d6780a200026b2c04f0001358e02680009ac3012c0004d5f809200026aec0470001356e02280009ab300c40004d57805e00026aac02d0001354e01580009aa300a40004d4f804e) (ReplayFast.packedGroup 6 0x42962f088d4a147237421d83e72143105c4918414a13f10ec84ec20f0479426e3ee87d71d9542663d087a321253f7646388c90be23f742ce8658a12f086c1079053212b17c44645093829a230a848c0ff099a22f2847c7cb0bc617027eec8c71fba18da82ec8dd05f24172846c8db10262142845c1e5118d40ae3d0902b11853ca679488daa113230c2b285db0b19421e45e88fb2105421620c88dca107007c45e4f4b91a6234434a8f4aa0eb41d463e5081a0ea31ea839d07319a541fe83a8c7ea0fb41d4640507ba0e6335283cc8c10e1a41de27d851aa0eb31dc76f8c78a0e7333c7728cd0a0e3231c10b81e4a0df23741f784149ffb16747fe506d842e231c10b820f043623242f88634a0334064649506ba0323242834d0191929419e80c8c96a0cb236c428906390262054830c1c51189417e460851b1cea38c4763505d87ca104a82dc43b1e56237a82ccee3065d415e6f18ec4a0ab17a440050538cae2322828c4bb09a23b1a827c1eb118d4136394872711ba0c14469504b9dba0e3c16650498b82172c75e8ffca08f23141c881c4a08b1b6436a9043850a2342820c3bf036540fe0a788c2a07b13f405488c8a077230438e851aa0731a24465503790a2214c4078eaf1d9540d6409881b2067103c46e503185062342817c6cf0e9940b614088d0a0571e843d1814ea0533e644288ea9204f1e4c765502591be370c6e38430a047105446e5021882223727a4c8c9118e18047a4501f8ad604b4463501d8e161c54763501b918a065c7a15019991a3b8464750178732405641188c4a0270d2c1975011842e090a708c42d1c2210c2807c3530f52230a806c85711b53ae640188011d5e3ae4765500b91ba1c643e8888aa0131cf476350078e1e1c847635005918603d408c8f2ea007062c2f588c2a00339fc2718e7b118e085c7ffc8b711bd3ff62ca8eca9e6f17c4464820f1e6d3fee46285f10c2d3fe602f88bc9fef17c430b4ff580b601544704fe7871e103a7f6cee30f863fb27f4c20f04163fa47f34ff39186052c0a68d891fe338047644fef8bde23527f6c69b0ee53f963c988d49fd3237c40988c7105a23543c9885c9fcf0844105820f1fce3fa47f288c31fda1e8446a4fed91be231c416881310b93f8640188d49fcb231c46f8fe51fc23b2c409882d10ba1e1c46a4fe191be204c463882d1f4a3f847f68151029a23cc45e84c5117d3fb61a9885c9fd739ec7efce2f1d8d3f9646f88c7105a217c45c87d311a93fa646f88c7105a3fa40c4819111aa1f247d88fe510be1f4c45c4fe59fca231a7f4c8df1026231c41688c31fd23f7c42e4fe991be217c45c87d311a93f9e46f8813118e20b442b4fe59f8a3b2c2e485f31c9218da7f1c7311d8d3f8646385f30ade18da7efcfa50f1e3b2a7eecfa51fb715a47654fd990c222da7ebc78f0f363b2a7eac20b043e3cfa7e9c5970b423b2a7e8c7310e1a1d4a7e7c837105e231c1dd88de9f9b0f9c20a4fcb91aa1e9c36a88009f9311d42c34fc7860a1c742074fc58aa614f47654fc391ba204c4494fc187220e647dfc89311b93ef62a485391d953eee1f4887311bd3ee6464886b0a12195a7dbc8c10e3e1c64061806711a53ed621988de9f673b947644fb191aa1f643c388089f5f166429e85c89f5b072c4624fab917e00f426288bc9f53234445f8edf105e20b446381e71b92024c2768935008612dc45e8f211e893e9e21888de9f4b231c2af85f30c6d3e8e36a86d911a20b841318f969f431b5479082e111a13e7e463812503d13e7634488ca9f371a244654f9990ae236a7cbc28711a13e5640d83a111893e4e25b84cb1e8e3b1c39887529f2334f46a64ed79dae31427c7ced7189d3e3676b8c4c9f173b5c6254f899dae3122783cf0716353e1e7838b189f0b3c1c58b4f839e0e2c527c0cf0716253dfe7838b109e173c2c5544f0f9e1e2a527becf0f15253dee7878a909ef33c3c5474f779e1e2a326abcd5714e93dd66ab8a729ee7355c5384f719aae29ba7b7cd5714d93c267848a629edb3c245304f059e0a29127b5cf0514853c067808a1a9ed33c0450c4f199e3228027b3cf1913fd3bee77d89f29ecb3bec4f84d5d9aba278a7b1cd5d13c13bf677e89d29e273c4c4e04f619e2626fa77fceff135d3d7e77f89ac9e073c0c4c24f5d9e06260a77ccef912e53d6e77c89709eb334fc4ae4f5791b221d27aac8d910853d4e46c88249ea3233c3514f4f919e1a827a6c8d90c093d2e466825a9e93235c0d84f479cde1c247634f458e9a1d3c73789571d8d3d0e0e788c49e8322f400d88ed00393cfe34788ca9e7b11ac23b8f3b804a22f279cc5f11e6a0ea44634f3791920f9c0aa81af040d3cd62f885fb1e6707a44634f31841607a2797c15311853cb646d881310a13cae46d8f29905a214a793c23d11953c962b1856d1d953c8e39e86f89e43234436986d911a6092413e4f1f91ba1c744454f1d91aa1b4c3e588009e37204c40a81ca9e2b218c4474ed7988a3b5c6234f07961a3b545874f099e0a29247848f069e0b3c047828f149e133c147848a1e9e033c647808a029e0b3c047828a069e3327f478bcf171182130c45f4f17810a22f426488be9e2b28745128a2e9e033c0477d89f49e033c046ae89e49e033bf478089d49dfb3c4c77e89c29e2726ec4de8f119e22124c4604f1180c6)) (q (ReplayFast.packedGroup 6 0x483c0e25247a17a466291fcf17247d4916238846511c5490e41688dea4831784400523f8c2204540e2523d9d663b2a91dcf110916443c45e4f319e62231a91cc3ad07c148de105823ea46b082c10888df118e20b445b52339c923b2a918c4fb20a548be7608ecaa45b1e5c85e522b91be0f9c46450f7a1ee108445d5229883e237c9049186a44f38d48295225918e17fc26a8634a447151c24585c0a42f485c4695221a08e36347d6521fa1aa230a90ec6d311a60184887521b80fe3b1290cc41f11be43dc90488b6a42f0a8c13a82a0a21f1b4c88792158492234a909c4f309f63b1a908c54d0a7642f2907c10b1179483608588c4a41717bc2f4823ea413086433f88c6a40f236c1a883d6a40b179c46a52038a96151483052018e3245828ffc289051e23827fdc8c3118a3fec2c6881f1fb547f623f85c50b82155c7e951fb917a006c47780209edb11ac23788c301fa3db28fcc91f23ef3f2c46851f589da22fa8f9c5950b9147c645f912d23df13048b851ed8f42403c4618f6d8312052a784c0a51d893d6e0cb81a3118e20b477ccfdb0c6d355e5128a2c9e173c2c787cf0f1aae29e45424f039e063be47ac895b12b23d6c4b588f112d9355e6ab8f091ed628dc51a8f6d149e244c52851eb91aa2c7c2f38b1ca3d347a446491eb11962ea41088ba6a3d347a446f8ba90cf62e9a8f5cba922622e9a8f4cba9225e2e9a8f2cc6b1dba31b28f3d1e711a6479446e8719193547968f288c119320c2464d51e7a3ca230464d83071931479664d904d1931478e6638ee31991478666c88d5201e335a8efccdf1dce33828d9d1b31192477c46e8d211f76347a8efcd1f1a4246cc8eec86d119146ce69091011a3d476e68291db11b646cc46e90171a0d476e6828d072366205446e51b59a1a343c8da91bba1ee237a8dad1b52376236a8ecc1970395475e0cf81c6a3ab12d476351c19f2a47028e9c8d50f3e202a8e8c02111f2007a8e7cfcf105a3e9a8e6c129024223828e5cbd90d2a2f6a8e4cbeb17da1ab435488e2a38f15142c351c5a276424a8e1c635118d4706444840ea36f232432e91b6a37f3b8476351bd8bea06a446351bb9a1a0eac68751b99a6634d28dbc5f120a5424607e9091118946d66868fcf1a1d46ce6828f951a0d46c62f8913ea35f208c2068fbea35b081c46451ab8236045c47051a984ce23828d3c8c301fa0e7489d8150a34b04740958ec8a347458c8d0c9451015467e1ba8ec8a33b23140e28f43073e466e0cd8ec4a33323543d09182a313462446f5197941e1394508519581120b328c9caab0ad62ab28c8c56711c5463e46a900f23054636471856708ca163a8c5c20f0416084446f88c7231320b48c0518791be43dc8c051858f42230a789c89511b93e5e13f88f51f2d403e3d1900f11b53bfe77f8f12a307202446a516b9182017c8b551819172237a8bfc8c5032e44828becbd90d3a2f6a8bdcbeb17da098413588e0a2f3060c4705109a21223528bbc1971e85459e8b3915ea2eb23240d08099041145ce46090c90186021c8a2517189aa138c763516f87ea3b128b6c06122d7020c86451699176237a801c18d2006232a8b3c8d3127e1b0a8b2c8df116a252c45d5163900a23528b0c88f11b9457e35f88d2a2bb22d446f515ba192456604188bca25b13b445f5131a26244b28abc3990722455644888dca2a71b543a6515191a60a8c47d82a8a29f198c33588c9032e231a8a6c5e70bc608fa8a5c637118d45260e688c4a28f230c23a87ab0b0d451604c80a11d89450e46d8fcf10ad45063e586d3100944fe463865d0c6d44f646482031afa081a89dc12502323b2289cc5c50b823b047e251378f921f3489ac41311b944ce4628197039944c610f8665119144be10d8221119644b633688c6a257019c05f512991b620ac42d512790b6236a892c7c91115448e053903d1d89448607e8f429ab7234c14f8d5b0551447e08f812311c14476331868ca1ef43dc41f88c6a237202c4a38802a2331f342f08800a22f230403080c0a22b231c0d481e8a227235485e8803100a1e1c888c7bd1d95443e36986d9221b0a7c469510b917a00848188d951c0e3b22884c809129e20127dbc71d1f6d441e0988ec8a20b0e341289012a2071f341bc90d91001425684a88c6a20343fc1fb88dea1ff219443988dd07e2232287ec2a111a543ee6b988f51e7543e642c88daa1ef3f3c1d988da9ae722f46b98d7b003943d606388c09e7b35cc6bd8f3d117d43ce46390e90bf606a446450f190a2236a877c7a50f422344876c2e111b543ae85e909b1f6943a60f388c6a1cf19ac33188c7119206a40f350e58f521e84871c3d911b543864638d751ae2079a86fc20511913f9e7f388dca1bb3c44030908f11a5436e18483030e9a436636988d2a1af230c085810f117a43562358586a1a7178c3484f9587263e5446d50d184920a7a867c8df042e0ea47d350cd918224ec28d50cb91b61e7c42850c9817e2302863c2170416086446f88c910c622e2862c43f11aa1f2446e50c3856a200a860c27d11a142fe21f823aa17b1f643e98ecaa1771d343a787170e723b1a85cc6730aca18ea85bc8c9118213dc28d8e230ca542d627784f711c542ce107823e9fb7157c7ed50b18902121c47150af91ba0e4420a50ad892242ae3e885c0a153232c853c5e30d11) (ReplayFast.packedGroup 6 0x4ab2957cb61255941a683492aea5572d749574f639ec64aaa834cb5f1ec73d8c5a05067968a3d8e7b18b30a53b3d8c59a4f0796123c1a8f3cb0b1e0d3e1e5838f86a5072c147c34f8596063e12940cb011f093e0e57f8f829f032bf47c15073a0e63e028f5caf91f013d8e7b191eaa0e72bec7b1cf6315c141ee5728f639ec62b1a8f0cacb1ec73d8c557527d95663d8e7b18a9c9ef33d8c5504f7d95063df27bdca811ef5477e8ef8f789eef29f47bc4f639ec63dda8efcf6314fd3dd652f8f74a4f729747ba4f7394b63dca7b8ca591ee5476e8ed8f709edf29547b84f639ec63dba8edca571ec73d8c51c4d579ec628f2780cf011aad3da67b48d569ec73d8c513527394563d8e7b18a129dff3d8c50b4f039e063bfa7c8cd391f2146d669d8f909ebb25647ae527192b63d7277acef524e13bde77b91b49deb3bd49394ef79dee476a93fd27f24f5478e8f191dea4ff49fc93e51e3a3c6478293fd27f20f5478e8f19072a4ff331493f51e39986478a942d28525014a1e9439282a3cb47948f3529fa53e4a72942d28520cd4a1e9439068a3cb479480c529fa53e41aa942d28519154a1e9438c88a3cb4794643529fa53e3212942d28520f94a1e943907ea3cb479483a529fa53e4202942cc6925094a1e6339286a3cb31948f2529f98c64a7a775cbb91dd54a369469276a51f4a3c9445291a5224a2a953d2a725454aa695491e8a5434a845c192a4a5572d6c9554f079e0e49e27c3cf8725313e167c2929a9f073e0c9584f819f024aca8f5d1eb15ee3dfa7bbca7b1eed3dbe5298f6e9dfb3bf478c4f639ec63d9a77ecefd1df53d8e7b18f649dfb3bf46ae4f639ec627447b089971ebd3d767ae8f5912dd477688091dca6eb20549b9cf9511b94dc669b8d3b1f214dbe3489310a06f40dc46d52c7a58e2372933c55724cd495692a88d49d733ae446a50bb9fa242ea814d02911b5465676e9194a2b712448ad5249897e49229b6c4bf117d4dae8ec88c4a46b083c91a5201a402237282ad05511a944167719104a1af03f486b50dd80be437288ed11d1195448689088c4a283450446a50e7a262439a85fd0bf1195404e7719012a6d31a24465505b887e416a7fbcff711894d9e42b88daa6cb3c5446e4f218daa3c829b1d00f06a943de78884949e473b7c79151d1a3a222f287fd0ff21ed4d860e588c4a237446c46a509fa13e232a843d0871e75384670888de9d9b3b34019535f841223229aec20311914d6e76d80f0a6b310b446f53578cb623229aac68d11953b5676a85d8a6a7202c46a53518d16232a769ced30a454d3e32888c8a69b194c464534b8caa23229a4c2a511a54d1e13f88d0a68b0f5c46d53439166237a9a0c02111794cfe00e88bca67b0544461533b8296230a99cc631118d4cde42988daa66b216c46d53338cb22322998c62f118d4cbe31c88c6a65b18dc463532b8c66231a994c61711894c9e44588dca64b3b6c29b53238d6e2342990c42f11bd4c7e21a88dea63b1b04469531b8d76234298ccee30ee54c5e44688dca62b07244624f559f9e3d52989c24111954c4611f88caa61f1634461530d87be236a985c3dd11b54c2642888daa60f215446d53058476232a981c23d11954c0620b88dca5ff162446152fd8b1e230a97dc58711854be62c588c2a5ef146c46052f588b622f2979c0c311814bc606288c0a5df0a8c46952ed9dba0b32975c2a911a54ba615388d2a5cf030446052e5804622f2971c01b11794b8640388d49da33b4425252df8d72234296ec6b511a14b6e35988d0a57f3b0495f52d9833a180446352d7919239247258658a5ab11bc45f50f991b620643c990f8a5a71af446952d18daa2032967c43b087e237c46d882910a53eee8808fbb11914b363ce87911d9548b646a8801245a2012965c20b042e4b26464886311bd4b1e105821711923c5446f52c58fbe1f8447152c391aa1b543d28800a583236c21e83a924b14afe7599232a377230c7ed858c9f9f3f3c8dd52bd897e231295dcee506854ae646e88151e3d4ade76a8180a56b3c44246829e9e073c0c4cc51eba3d62c82959d1eb16454ac68f58b24a55f2dc45ba52ad96e22dda955cb7116e54aa65cc8b9ca54f2e645cf52a597322e6a8f4d1e917594a8e8f48baea54347a45d551e5a3ca31c294fd1e518dd479e8f38c9ea53b479c64e51e3a3c6332a8f0d1e119b5477e8ef8ce2a3b7476c68451b5a36a34428d9d1b31a454a6e8f58b26a53347ac594529796e22de294acb7116f54a4e5b88b7ca5232e645d0528f97322e8a946cb9917494a2e8f48bb0a51347a45d95287a3ca31ca942d1e518e94a0e8f38ca0a503479c651527fa3c6333293ed1e119b949ee8ef8ce4a4f347ac5955277a3d22ed293ad1b31a493c3e7878aa6a4e7476c6855271a36a344a785cf0b15813f267e488c2a4df16942cc8ecaa4db03cc0818ec89f9f0eac7e788daa4d7215c46d526987060e2476452678d2e1f143b95265a28a0812931cf9507222142930c8c5038a411c7ca8850a4bf23543e485e31001497692a88d4a4b723140438faca4b30f6c46d52578ab6150c765500fa01e235292ac7c9240a200282ac7a120a9400e46a900303124614400525391861e84928c5e90b0d493e40088d4a49b17042e28e43245d456e4608f11091a456a925c101117949264628f17097a))) (q (q (ReplayFast.packedGroup 6 0x13d4763544191864c3c49b92fea71f49a49c787e6a87f3e0459b543d9ece4de2a1dc4f109f2238aa1ccbd904962f6aa1bcadf02b22b72a1ac8d50bda1b5c92754338492019497154319c6a50c28c8c565232150c671791c2a85f15942b390b4a22b4a9465d8c5b1e313cd679a9115119150b610f9114a85723048a292f0a853231c8b88ec70bfe4cba6c2c24720b1355679890e91aaa361447054278b52169c765542591b61704824879b1d4243c2a11c24525d93e5e7cb88d0a8433f8c9f7541f897a2302a0ec6cd0e99506e7f187529b8b40c46e290c0a80f1e84a03541991be44bc9ac54179cf63d12873d0f321ce505689788dea8272b7c9378adca38b23cc08391c49ba712d42638fe29ae3231446383ef032e44cc7a1839d073e44ec8278f331ae2374c7625411846a3e6aa07c6d327393fe625f84c51ff22302a06c99325aa2652a05cb2d237a2cbaa04ccf1213633baa03d00f0f3e4cec7d588d0a4571984338922aa80b2ab40938aaaa80703fc26288bca80346a46ff92b6a7ff0e6c1269058a353097c8d44fe38e723f8a9fec093011e3b12883c6cd0e9e3984406501fa03e441a9fdcf95101e40ca9fcd23f0b814fde469806521a14ef62e491f327794fd646188db0f1e4cdc75b930ea7e728dc0518a34a7e32fb41348beaa7df1d4c4a8874ea1a3434446953eda17a461a9f5c53f0aae42f2923c5490a72491a722ce451c824cb29e2d3c523054fa63e4837b20654e7e9cf88bca2f31e8480780fd223e40ac99e803922f14f9e89d908aa7cb20b48e153e39fb64bfa9f0c8c925b24cca9edd171106a470a721ce430b3a4f6a9efcf43267a364c7f852db91a211b434992daa7b71e349ed53dd83323d0a9edc7991d954f6646288c100fe4bc46be9360a7af06648a451d5898e47529eac8c30f4a3f229e9c7bb1d9542ae24690aa9d5343c4754900ca7a33b2c85e882923014f3e246908ea79b374c82753cb918611ac92953c9869e0d2476453c799e21f8c67753c592a63f829e1c6d111a54f0685e915ca39b3f9c762539f91a21a4c3cf846d273d46ae8d591cd1d914efe02d91ab1d9204a40908ff4a77b167476553bb849e3b129dccd5f001a23829dbcdbd1d894ed62698ec6a75f2ff45fc8f59275d4ece27088e2a7631e1c414885ca75f30446068c27184649e49528c5d18b64ddc78c8cbb25614eb632e866b24554eae46a878723063abc99b53a987c60fb49d3c8df0cc623229d2c66f0cbe48aa9d1cfcf24b14e8601e88bca73f1b4496d52d5807e4b5445e539d8e9e39e47a2539b917e11d489653999186153c90f4f899f12315a77ecc071841477e6038c1ca55b2f7c5f74f639ec62fd2775cbdf17e941fe83f8eeaa5434a847755067a0ce4ab28f0cb4325594aae5a192aaa0e741cc59951eba3d62cca83dcac915c54a765648ae89ef33de45585289953e2ac27bbca9f156d476e8ed8f769edf3dbc7bb52a3a5463d8e7b1928920ff41fc834d06920cf419c94e9073a0e641ec8f0927da4fa3de67bc91db23bd499e3ca9266a3b7355c8ed5237a46e232a892d12511b93c0e7818efc9ed33c0c7b44f019e063c029bdcf0326f54a8e78192a29ec73c0c7b152899e064a2283fcf0320fd41a67819068a0cf3c0c833529d9e064a72839cf0320e541ee781907aa3c33c0c8f0527d9e0649f27bccf031ef1477e78191dea3b73c0c8ed4eff9e063bfa939cf0324e5355e7818d56a6fb3c0c9be53978d0e211a9cac6870fdd4e4e34386a6a7231d2424c538f8fd61fa29c6c7eb0d494e2e18d82b8a7130c6c0575387877e0d5a9c2c3bf05cd4e0e1df825ca70321e443b537f90f2181a782c3f906313c067808f04a6f73c0451f537d9e024df27b4cf6926f53bfe77f8a3aa4e749cc51d4efd9dfa28ea9beceff14814dee77e8a409aaf3bf46ab52b3a56634ba93ad2751a594de69598d2c9deb33dc77a4f6799ea3bd293fd27f19d94ac69588ceca50b4a147b35377a50a32c294dd29b19613b5e6168ed6a53330b494c4f5998564a627afcc0118293d865ff8c14a51b300460b4ee99dd22fa2945d28b17d14a4e949928ca4ef4a4c93b507da0fa49da6aecb3d16a549ee59e8b549e0f2bcc78351e795e6479a785cf0b15b53dd67858ad89ed73dac7ba4f059e0a49ea77fceff14513bf677e8a28a4e73bf49394f659a6234d27aec96b1eb93bee4b68f5ca4e325ac9384f7f92da49c28f1d1e319d54a1e9438f7e9ecf4a1c6594f19a50e32b28f2d1e519553dfe8f28caea53f4a7c6544efd9dfa2852780cefd1e013bfe77e8efea4eb347493a52b39a3649d28d9cd1923653bd667e8ef49def33ec77b527f998249fa958ccbf24fd4a166309284a537317c9424ed798863b5a94ccc411dad3e3e61f8f8ea4f330f47c74f8d98763e32952cc391f193e2e61b8f8aa3d330d47c54f8998663e22951d2a317e13d8e7b18be0a5473d8c5ee4ee997923ba2945cbc71dd13bce5e28ef29ddb2f0c7794ef197823bc2777cbbf1ddd4a269448eec9dd72eec7764f639ec63baa944cf6317794a365cb928ca4ef2e54946528f97264a3a840cb91251d4a465c79290a0eb2e3494852a797164a9a954cb89254d41fe83f92a8a5432e149544f639ec64a8283fcf63170d4a4e5b79292a0fb2db4949529596d64a52835cb6925294a5e5b39296a0332d9494b52ad96c6) (ReplayFast.packedGroup 6 0x53d47f7949911ba10fc0c4843b032208a496788d52abe1f2c46988dd0606553c45e95811e22122c78b90c8ab032354aaf87cb11a6236c46e83032a9e22f4ac09544a71b4e344138f52ab032354aaf88df2a9e22f43de87c51d9614fc99b8fcf1e56231c0998f33032e41244644d8582060d3c6c2557fa0f647aaaa2cf17098a49827f7c8d511863fbc3d090c511b555f60419060a41f019c235920f2ae93fbea7a88c31fde22fc46a955f2afa10ec21f88df266e551446983032a9e22f4235854725f555f646a87c911b955ee4698ec5294a0a34977557588ea23442359574aaf329442459048a6fb28949be55779aee43a2abac8bd010655ce23b846b2adf22f412492e2a7bb03dc9ee5571a1fa246c97754f5a9ea2354aaf87c911ba55c41c8956eaae353d446d88d50f922374aaf956f24c61fec3a6556f91ba436c81954f188ea23429b3c81110b953d646a87c911ba10ec21f88df128e53d498987530e9a1fec99b88a70d2153d645f88d50f922374aaf843b11be10fc3e588d306064824a7a88db11ba557c7dd90211f2a498c9b387fb29e153d646f954f117a53d439c873123a9553e8a9954f0e9955b699a88a322354f469e888deaad728dc2818a349c734d2c71c9332a5b7234436792daaa6754cc8965569a5b217c47a152cf91aa10fc46d8787259d5596ab288c8aacf019c0b955659ffa4ccaab1d4592659558644d900caabf1f3446a555d81e64f72aadc7cf209214fca3555599f7648a2aabc19d0c1a3eb2aaac3c103723ccaaa9c5471179554618188d2a41344bc904554fa43a2342aa6c24b11a1552e46e87cd11b6237c4168f291f321fc47ca91892a933eec8105547860644aaaa2c8d512a64f14aa1c8a30ead55061d78f32aa7f03ec0cc9314aa7b170c4a185c4aa77236c4199336aa7317242e2854b1e224b8aa9bce7920d953961a694e4aa6b4b0c2f088d4aa6738bc73a941aaa63067ca97c0fb1e85534646194d1261d54b671892f6aa5723048668e8d28c554a695f930eaa4b230491195252a4f05a48305525899a2302a91c15d26b954869348fb4aa3f458c44f8750a22b03dc9eb550197fa304494c9485196a2fe4a808c0d18363064614829324f23b2462e93f122295476425932caa331e6ca8c551b9f9e438a9bbcbfd1822309c93c929918ba4ddc9d792b117c632ec7778f192552316c95792a5168e308c59b8c0d1f022fdc5738bed17d61aaca09523da596082c91e5501996a5402a8cc82d101e2172a8bc15723595456860951384964c62a82c3772a0954465f6891d17d5543e5ec825917b55436465843d2a17085c981550984164c0aa83cb2d25b22cba88acbf326ee30249588c25222953fe51b84fd146950fe9548ae7287e4abaa81cb2d033a2cbaa1fd43f168d431e6528ca725af0c441858ec4a47b48f496b90c71d6e3b2aa70d48529c232d45fe8c112532540ca2d8c1b29fe3062a82c34b072a04346c25503996a5384a80d485275d53fe1498ec8a9fb13a499851a3a3462352a7dcc1b124230628d0c8d51d321f4c8d0922ca9f33f8c3a854f791be3b2c85e883b230153d68ae87f30ead53ce93884451eb953c644d8756a9df23140809060a8af234c2469456a9db1f4c8c354eb97b21a645ed54e98d2e4c629a3d347123640b278acf1511b9539e60d8c19052a0a2c47054e5868e3b22a71c8c501fa4182a70cc550db2314aa6fd15d1d5e3ffaa6ec78b0f2e3b2aa6dd0bd107245a2a6ccbed04ca2faaa6bcedf22895356788871f2985534e3099326a9a3250497e54cf9e2a2372a66c74b22c9532e1cb9422a99349c42238f5ca98f4514a5b54c5a8fe1704a61c5192191530644f8756a97f3ecc93754bd9c2a3b22a5dd0c912260322a5cd0f5219235f4a5254b7a1ea241497854b5868a3b22a59cecb217a1e2c8c154b191864bf497d87971fb552be97e894525f152b685e9182a95706847d654a98e3e1c6438e912b11a5529e96188d0a94b0bec1808ec4a94721a442f9448a9434b2c10c9450a47b4b5c91e549f91ba5264993549d98360a4c60c50b5a44622f2726ce491c9a42d2a4dcedb24d137ee8608dfb1d9152663e488d4a92f2ce45a554959c0e424aa2bc8d30d9e515a7adc86310be3d6c46454939e4a3b9c80f54919bc24ba2a47c4cf2835523676f8ec6a9173b949365475820a0404a3a85c0a4cf3b8c933548980b20174470548791ba218c7df5485994a1d146535483a4de2324a40c1972359383670692e8a8ff3c440b585c0a8fb4c3ca3dd2bf0b9151e67de930ea8ef23749658fbea8e751cc97b5475891622f2a39c5b7269951c67fe85fd266551be7f18ffea8db49bc2e5546b8f7e1f3c76554699fb620cc996546790524cd2904d20911bd51662b89458a72b1a0c3f393950d09519660d8291183142d69a693250ac242d29cbc685272e3d52a31c4b9099e3b1aa30c8c924263b1c3019356a8bf237c829934b1c9e4f42a2ac8df09e65154909545d955a4694555545b97f23034614927918ba4ddc9588cbb1e32316c9528c23184a306c60c8c0905222fcc7628bed04da2faaa2cc56f1d95515e34992d2a8ab3f8c4158ffea897512c46e5453833a065c9a65451833a065c8294e139c264bbaa27ccf124d233baa26c8df11b620ac806544ba5964552a24c8df288f083c4645445a66e39e43a9544389fe)) (q (ReplayFast.packedGroup 6 0x376e6ed93589baf375c9a44f35918a151479a9328ac7b096445e563b8d961d52a4bcadf0b3e2b72a83d081251e2e0480c9507292d4ac662e92851e324ac2b1cc4c11d8d4be697f894325f151c6a388ecaac6f1f2446a4f5191a2234c1258f50ac6b54ac45e5633918a0404abe543983323ccaa87d50f287222f2b18c0811d8958be9429287256332ec958562d955a5164555562b91be218ca3756298606106a9c2d38501b5586646296191d95589e418885cac4b3f8c46f5623a82e44b2b10ce2f2259587e38e874ca8172cb4597940b0bf62322b0ecadf15ba586e2cf8161119158667e296178bee4ca2b0ac8c9106a20cc9098ffd2b65584e463932f12964caab08d01d22c138ee71d8e3f28a1583e36a88d4ac1b0de4819560b86f2106ab04c86111bd535ea6b8ec69c5b407c5554e299c5238b42e05607a5964c42b02d2fb0b921e743c88ec32465580e8b093272946207c91e5601897e22fa9e1c37927862352affc6d511a946fe26b91be9f7323242f88fb8abfb0e9c87155fbaba20e4499353fd9e2e152c3089060a37f139c8df93fcabf31b5446a55f78db22352afacf17097e3eb2af9d4ef117957c646495ef8cba198c46395ed8752237a8cfc36f233d57ae78b854b2bd318447a155e7918e06647a18d891e65579645f8475225a578c46a5007a00e4bdaa0bce2f282d578e71786d5282f505c3a74e159b223852a31d07928c62302af0d00f07a243c286ad0d511853df646f88dd07c63ed47049300a10b23741f1836d21093c1e2f188d4a547218c7ff540d8f9242f44079486aa032314085957ca9d7320ca759500a75f53ac64193aea6ef320ca759376a9c353ac64194e0a8b7320ca75945aa50f320c943529f99064a7aaccd599281a4a8a834d599281a41a293ed599281a49f27bacf751e0d479e7ba91e69e0750347814f69a81a3da277fd40d1dfd49cea0692729aaf50346ab537da81a4df27bbd5991eed476ea0691da9e033c047be537ba81a4dea7b1d599281a3d8a833d599281a419a942cc83250949fea75927e9ef350347bc5289ab324a22958d4eb2561478ea7591e2a537320c94d4f1999063c628f2cc8323c941fea06959920fd41cea06959920e5577eacc8aa2abbb56645524f0f9e1e2afaaedcf0f157955f6abe88c4abb34ca432585c8a8f74c3c86b947aabaf010497d5159a2b2151446255d59b1e4b9291ed2091fb648f44634e379c6e574e7438ec6a05f1c6481755d1a6ea0e6446d55cf9e2e133483055cd91aa1e8478e4fd5a25e237c3358663118e3f5446455cb9ffa2322a56c8d50f9252b2792cfdb1e4a3cc2ae4c8c7075e380479955c7a40a1722ae2cf9510fe3eec81155c391b620d47cc512791b61e1c4189126a00348249659000ab5356a446e55c18da62352adfc59b0b26238aadec06106064322aa8cf11091a554486455bb9f9e20b47da55b990c6563a7f8c8df105a4d0a70ace151fe156de4628391229156d625e88beab6723249a58949269956c68b88ec7106a41b2ad7c3e31d91457e3aa915f1cf63a24763545f9cf638f4763872f11c55186310912ca7c3232c9888f4324124f82ab4d5690be22312ad6d1e91f16552ea7d91dea89b362c764558d91b6481c171958caa933c5c788851325cd3dae3888f0d90d64582785cf170c2a538a96cc1a325b223227bacf0f1eea2b145618f0b1556245c5564f01a81a3c045288a4f1e1a3daaa7dcc2f29f630c2a75cce92abe339a787cf0f2b33566445e94eb11862a6c0848a98ab332a6c2ac8a98a9d72a642a58a9aa81b22fc4ca8993281a11dc4614f0b957a3c2a7b5d37b1ed550e6a1c94eb11a153d62a0853d1e85444e46d88d50f9223743e588d32abe1f143de920922263d4caca94f5118e56643f8878723163b2c4648ffd0bfa4ccaa7ac8d50f9223743e588d32abe444ca7a83092b2a470490488db0f8a1ef410b820b27a2232474b8ffd2a921fc48ae944d1d0238e47378ec6aa9323543e588d32abe1f248898f5311ba498c46d5113a412236ca7a88d50f92237418487c50f7a251c21d88df22263b2caa487fb2a96231c10588c91ffa56b485d8e6928c156b63e488dd0f96234c46487c50f7a3b2c4a38f172b59552646a87c50f7a53d44a388db24121f2446e843b2226237c184955f2a923cac463820b11923ff493190f1204239b47dd945f1c723b1aa2fce851d0e517aad6c3092986551c864904900c214fc45e4d85873a3612a30c70d0e2e5182aa4c8df11b6237439c882b22523ffc9ba9548a227237c74b87d91052444c3a59342a9873c44a6155ab918611acad54fef8f7e51ac7de8feeab57151c97d55a9872240caad3c82d1f31569699e89011e5d568e05285031d8a3b7c80e55a191461d3aacfc6630d2156764159336ab3720b493555998722498c46d5597923e4c2aacac8dd1f760c0c89a54f591aa557ca7a87c90f9623744698f5307223e5487887fb0e99564e49a912cab23283c9fe8a10ab1f23747dd9300a1a34344469510582264412ac6c2e11d8945662a391592405562e5ec825317b55106461930f25fe51042a59588a4cb49944645589917a561e0309574ab0b4ff48965483a092520c2e55583811a024476250d180c243427a9c8dd060640caaa2c15d1191560632e8690aa9f0f4c8784fef9c92172aa7ac8d529ea1fec3a654f5917e) (q (ReplayFast.packedGroup 6 0x5a0c46a56efadde23441c88f9521962352b77c39111b65bbca0881c1073a3e5488e96f3118e505434893a91faa23543d090f0a82b178c46a511dadde5044b7583fb11be0f9c464911d275a59e4348914d11a950469029410a23b231c1f1839111b607041ce8f951faa23543d090f0add75bac88e9414addf5bbc46a4fd5918644ecad256efadde178c7ea86909f57236c8788fab23095bde7d5933aaddf0e441fd96f527524eb446381bd073a3e54b7788c32276450c79956ef87225bbab7ac69126aa481412156f391b620b480656f1843e44bc463867f11bd5bbe46d8f9521e21e8446a56d1ada2408ab5ac8c3007a5ad2aadc06100ce22f4788955b29a23ff42e2511d845e4474b7588c90cfe087c46356d5adaa469279fc22b240a3f5479f56ed897e22fab75c22f26a95ba646f901d10561ce48b452c98752065c96456e788de11e445e96e5807a2342ab1c1dd2ac539ee8968e7b23a94f4e46a87d9217a4f4c3c9924eadc723743e48fbea87b237c7b293c728795b86462819726d65b7e92d921aadbb12d425b9645118955c64698e0f1c3655c281ed03d11955a863e285c8a09b4134b5088c0adb7003400788e0ada75b4c46f56d989ba136485856d78e3a454ab6acee728b15b4eab287d9230d5b4620f930aa11f124484756cfac8a234aab1d563118d5b3690281891f355b2e9af8e1921bd5b268d68de326bd5b1e602951118055ae6b5c88c8ad8b493cb61cea722c55b068b888c7237e44ec82756bfa92652bab5ec8dd0e1621848b056bb91923a544349564a98f557c3e48f52a2e723048b994a5060201fca6353d591864bec9ea96a6a46323244359230ad73218c3319052ad6f230c236846f11a25ad61a8933aac630224b1856b391864bec90285e926095ac617e90229deb557c77a53a787ca0fbc9d356af9bbe4bba992cfd3264955462459550ad5b237c96288e30e7e4d0aa85c43b2a15400e9379692ab83570480155298fea54a2b55c8dd2b8a408cb54c3e72ac95a9eab988d09deb235436990549c9b1e7c92755afa6b24c841db95aea6ef472c9bb54dfa9be2322a92d2052a494f869f088c4a8f7152ca3d4e419c823932a62d6a12989580eb0188dca3c7478c77a4f0f9e1e2b5aaeecf0f15a93c0678095dcad4b1cdc39d88e2ad47156445e81150aaa2312b50c71f06122372a47c4b9291d500670394009ae30fb46b853bf80aa4efa923c943248d4f169e288d4a81b503446e55e7abce2312b03d6071195568e04d95a2aaa35544460547581fa51d28e2d1c511854eae9d588daad3f12fc460569d8bc6235284ed09d1195429e85388caaaaf12f445f55d1aba2555a7b5cf6b11b95576aae88c4ab7b56f446055e1897e23129eed3dd118954fea9f88c4aa6354c44625535a18a54d288ad1151189532e17194caa85b1864a165375a6ea57826c2c3731b095696ad288c2a8ff4814a3f54b7a96e2302a64d4c911795a6e1f5841aad3346f48d656978f425a56416885cad27232410783e7235952bea5788c2ad230ebc764568f87da4c02b46c7a126114f4e3e193d2a78b1b4c91687c30f7642f4a6e93c4ad173bec0088f7ead13218c82952ad9812302c9568c04ad0f20ac42e56859ac62382b41d6831195402639a9008ad0717a47cd51cbaa1e472c46956818e361d32b3fc125069240fab3ed015080247747df567ba02a4774b3b9675078a403280ad5d1202959e6465865d26a959de7e791dd113a59d2a01c8c30312500c99d549ba936426ab3ac8df225e3e9ab39c8cb0cd64d52a2bc8d30e32515ab38d26f0b8d566eacd88daacdf237480e93269fbf2cb496c8b2ea98f531c46053e7a7ce231a7bccf791fbe4cba97cd2f9118559b647992e4acd740948a256699f9e0f24806566788da11e484352ad980654449565665918e598e8b8932aacc322f47a092e3267e00ec6af88e0aaef35f4abb565f9e22019c2e055d398b64ac2913ce31244d537ea6f8fff1ffa20acae9565d81363c229a5cffd26964d5c43485fd1d95596e7c792b118b659669528f8d29f6307ab2bd3f5277959569c1837ea157040408280fd215622f2b29c101022a4c3ab28ce411c921722b27d171265d59364349618ac9705747d95649a2e24ce29f2d3e5118d574e9a58e392ba5591e4648863266545b68b688c0ac8b22f40808061007a092404192e29e175744785557f9aee3b1294dd0bb11bd3de69968e7f265d577e922912c9ef7237438e9160a07b06249824e059c0a38047da54d19e22019c03085c10aae22f26e3d3451b8e4c2ab02c8c308ea5814a6855db8f92235280bd01710264c2a93fc71d0ea54a1e38e88c0a50b3d64613927918ba308c9528c5b250a307c8f48c59250e49fc65a8cbaaa07525ca8195db1e02577455c8ad715a22bc49418b3b169e3dd46ae906b25264a2c4608a4f207a3dc47bd95df156a2b3457692811672541c5a58eed20322f9c7af94ff20ea2b9c7bc95991de23e045f28b3717fa2d1c60892af25324a9c7778be317f23d8c6068c091852309477e9279254a47a462e8c5b18b24a6c78c91e5197a49fa81ed37b1ed240f4ac8519584aa46526eccdd91bbe433a891ca37146a53fc89188c89f67504cb0e8fb2a54f4aa49538b812556525cabf503d946e40f451a5643996e59068f18cf2ac7f3decaef534982c24d72a38d4711191) (ReplayFast.packedGroup 6 0x3e0459b8b47252e41d47788be517ee303461492792562316c9528c2518122fcc5f18eef25523dd695791e116ae47aca02928920f54d1e9a388d0a3cf3c3c8f38f75292e23227bacf0f23ce3dd4a1b8af49e1f3c047878ab91fbe231caee940515853f7e7808f0f157257748c98ac4a817502c7ef88c4a397472c468950f22fa234a8f3caef23cd401699d900529c9422e8df908aae7f1ce47a2573d887a460c45088de9e0329e4780573b9ed23dc47b98a4f27e63c0a9ddc0411e7a4eec9715739918a15147fb558b917e45c4896517da2fa562c45e5737a5ca5cd66bd8ec4a86750cc45e5733a9ba4c3a816c8d104920d148d48f97205a0acc01b88e0ae6357dc7cb4fc391ba58dc7e1572f897e2312b44c8c90cee5a22b96c8dd0f7e593ab95c8dd118e4584b27886b1d8e3f6c73c932aae5339e4763572790fe563ab27c8dd10d24582b01c8dd118e4824b0194492c9d457e46984e31e8e457a77dcefb00263dfab92cca52012329ab91c50911915c869408f8515ea50dc573551197fa30446098c032a222fdab21cf1923ca32ecb21571f874e3e9a9c9d39309355836b0688dcae3b0de47a9544990d62184a244fc991861e942f085451f913c1e1a888d111aa403cb7f9153209a497c819955f1e0e3f2ab83cf172e0d486e043921aae374b2c43191dd2a43548446f563d8d3258f2ae9d55f06da170424688d29f1b308c60f8f8f1f1a574ab8cc48b2e2f155c2e04e47a87a2352728ce511c8e1722b8ac8dd0e462074993571398aa57dc62953b782c246b2870d0e1276d5c462f085c0adff0d44b7f570fa66e419431196a3261d5c36981865d2de95c2e0e894151e855c2680a8391264d47de902835123ed5c1e25f9060ae0b0db4764570381f63b22b80d55f1102563aa69d6a329a64182a89d51325d15bfe8c288d4a547237c33b92a2a25744ac46056fd8bd21a42b24c8c7106a399c7319648adf70ea47e092c12616247c8fb56f991864cec46a8351230b1b5446855439f9e403c426930aa12b2304069809525e53836706910cade74ec449e93bca76317142e08ea51ff951b646e915512aa3efab73c8bf2dce588a801c479117d3ea690285e326095bbe5f992a5181e308ab7bc3e7260140a6807884f2689501e33190d2aa13542446553738bc61a4280ad01526e53e5646e96371e3d50fe4648b7f292e50fab42c8d3221a43f41599684a82b50547ca83910382501aad8c2172b62231aa03d4072052230ab41c8cb246e4c44463820f2b36237aa0ad4152d06232cb7b839111b606f40e0839f03863e5490282270466235487893750f42230c0c488d50c22236c87887a111861e4c46090db21963aa47cc8fcf2dde237cacd8fa921d2400c9738f11209251b2801d1451aee232476293bd1bc644dab77c8db219623447d590f10f263aa4b7790031e221f2c3fd88d32c46113cab75003a77a400c2e456f787223e54b7b88c311aa236c3d090f0adef5bdc90294152d06232c1c888db03863e540c488d51f324ec4b79882d11be10ec84e90952606232490495430aa63f142a89565117a3afcade914111a5550e90288c121e2236c3c9911327795bce7ca839111b65a0c46588d51f324ec4b7b8189240a505446081c103860e74463950b11be4c2486587932de62344aa188d32c8a55442e0911326060feca41554391aa1f2c2e0915b209a1b4caa19140adef0e4446d81c11f2a235498490cb0f425bdc4685415897e22fab79c79f11a23f142a88ee7117a44ec01e902aa12b232c21d909d2a164252a7acfbb07ce414a92bc4bf117d3e4e788848b27434e84ab756a99f765aa2a03c8db11aa501c984556daada1d3ab75c71b1d254ec646593b110665bac46f4e938da61d32814c8db11aa1e84984546da8da4d7ab77c5cb2092400ab75d50b118d490e105820f2486231a79fc8c71e6644ec80f930ea8233cec47a933e9d7b170475e85caad070e4446d8f9521e25a0c3d088d4ad073e541c888db21e25a0c468879f11a95a0e4619683118e0e740de8f95072240347e794111e7e3ccc89d8ee7026e4814b758ea92dde07040e190291d263e4cb668fc5290648567889551092222f490a92e29f273e541c881c32dd6230ca0881bd2d0640347e78f3f1e66231c1ce913b1dce40a474992051d525bbc7c9925729ea5544a4154f5ad9a230a7c9c8c11f2a0e440e188c3282206f4b41900d1f9e3cfc79988c7073a44ec77390291d26481475496ef117a3e4c788805f29ea520a7c9c8c3118259144699411037a3e541c888db201a3f3cb418f3f1e66231c1ce913b21d25bac1cf81c321ea4324abf84071c2222fc4158f92a05340a446a54118722236c0e094112dee2342a08c39111b63e54878879f11a95bae7ca839111b640347e793752d06231c0de81c1073e5baca0890e92de6230c99d88bf2dce132c8df912cade73e541c888db21e21e8446a4e15a35a437c70a957f086d5a0e46a968311a20e447ca90caa23b557c3e39134ad072354b4181bd2dde4474b7992090bc61a42b79d1ad0cba1a442f188d4a23b44741ce8e15072207047ca88d521e2236c7d5902aa23b5a0cb77839103823e5488e86912de6177c46156f3a40a236c87885832ded447646d92090cd6237c21d95bb20195a0e1c888db03823e6c90296832def230c9ba96f6aaff37746e6957ead07))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c46486d32e1a4b9c6f184c5117a231c1d490a9087a38449ac8e130e323d1c76f874f2c461cdc39d95c90f96453480288c325aa47342e085c9091256fc23388d12eba4f9c6bb8ec520970b8c82551cd8aa614f484d9140a00b119423885452b7e1722ae4c43d118e22f4ae488c3031203fc96a9004ab9322f423a88d120b24eec07c8ec924d257248d18d7d2abe4732709c6d30e9946de46e8719236d5b6e46f88bd26164d64807813d29ca05149708f3b07165b6a8dbc8dd23ba1f1c8b05597ab2e49626fecdfd07ce46daaf8d04d0da61d32b91ca3727e65c8a82cc38d069609441ba811120b1535e46e8f1510c2535c4644d998da650843a688df0e3210ec46e4f379d165ca2b86d0090e9d43ee45e8d7b21f5412e127904a9bfb237436987190e993d2e8b18f4b249d447646f88c707523ed47d38e092afe4f9ab61d2052d8649527a5cea7227135ce25b8d731e8e3b7c38c88dd209a3d2c36984c5117a12fc2658f1728424fbc9ce941711be4024854843b223a44d48118d971f4e4c847049015282a37f47cc8ec9219e0e3c463970d1e6e4534ac08d8b1b313cde463805f1e6e4b9c8e191452be15c36a15970d11915da68078f1ca97b0e341c791451d8a437c9ae81ad297935ce369874c9f2f373c7cb4f4b9e963a4c46584cb096e1c6446e843b2842237ab2ad20529893d2e46584c5117a12fc26584b71e2e4c0c98892050da63a4c82687190e123d1c89a911d1b2e23748118edf202a5054a108f4b22e2562cae1838f2caa403c6b9976911864b547098f3d210623247fb85f12ec6154c81f97652daa4d6a79ed04d204623741c788df282a405446593031b2e44d4988920501a655242e28f3d1fea3ed47e795231e463b9cb0d8eab26ba3f147fb4ff59e2e12fc97388dd098a22f4bb388cb1186061c7048ff52d4603d47fb938a9e7b237c7d393211c12548a709c8c320464054ae188df11ba505489a93112606232c26288bd097e0ea48678fb51c12384cb5180f51fee4e2c84188c89ae74054ae1838f1dbe22f40c4805f02ce35cc46192e71e7a15f48418ec5119237742f8935b9f4e3f3cb325769a09a5ce446491452a925da42e24f4b896e132ca10904d0e32408c80a86d3118e4fbc9ce9009219e3e626b9c8bd0312017c0b388c325ce1e943d088d111b60e3c86797651bba23d46b98ec4acab413488e86d3240a493a99fcbfd251a4ac28e3d1c71185365e8118def226936666f288bd1b32365c6cd935d01664cfa6cccde5117a437c8d680b31b324cfe99f8f3b11ea0a746e0837d2caa3d2a6c5d6a31bea3fdc7648d8b1b1a46b28d8c43b087e566c46f50839dbe570c1c79144a717232c46a813d031e05a49028f1725ce4bc49ae8f11046622fc8119137226a131425b84cb1bea171445e8ec90b32169488b80191dca3b2c469837d1d261b4c1c08f472716570ca1088df074a3ed47d395211b5e37fc97082b70f2a40c2a91c38d074a3b241d488c707224054a918ff72d460e4446283a9118e40541c683a51d92548c7fb8551117a0f0c7e788c3071e420c8d88f1726b5548ea9188c8a6b74b5446288bf26b6365c9ae96ed096e132c7fb91170b6a457c896535ba1be167caf0935b002a4b9a8d8c8c7026e46946c98d91262246c4b495083918e230c462903f234a364c6c88d952d263fdc2f885b50aa24cac45e8f17210e420c1be837f27063d2c129931d25a63a0c73796c1117d3fd646188bd00be36bc7048ff5277e0df481f837f06a253949c1800d1e964742bb4c8df2e72232486f935d02c2365c2cc85a51d9253741d2952125c15d9e18191169c271cf41c68daf1b42360c46188d527de436c3a788d32bee5bfc81f8123227652247048e12aecb02cc6ee97351e755d8eb51810126515d864648e230a0e4d32bafc8dd23ba1f247df575d917a094408392e2aeb722f47f194210e9e234c7908fa104920b8cb9b56ef91be19dc41e8ffea75f155c29f8ecaa5635c4c5fe8bf91826309c93c8ed725624ebc62d96c72ddd5d6689d93ccaeaf234460293f11f19494692888c2adbf5b7c7d65755a2624d42888c7c522215d4e36a874ea79b4f347995751a28a5294973574f996a5214b2d4e2d9c5a2ab2ba6cbf32e973024b2dd7132cb556b6465818926253bf677e95acae9322fc38e84b328355d1e46388df254619dc9128fe2ae8b3c0453c940b23965c4c55c8ad115d64a0459c8b4b20323da47b8963f156a2b345738f81166e2d1c95792911de22f944648b8127e64aa47818eef1ede2f8c9448bf920f630348f58c2925563b5c9508eeb1812596e612965aae8723240d0917cae834ef44348fbca2fb232404c90dea31b4634461550f9fc622c4a1851739e2212348b988d2abbb465cac888c6a4374fc4a6c926d243641827c6cf0123ce3c3ca0591cb2e262bbc9418b3b169e49ec93b928b158a2aec5688aeb25022ce45a5929521023bb45f38f5f1eee2b345738f81166e2d1c94b90751de22f945fe8c1111863dd49548eef17c62fe46068c291dae3d845f994fb18123e327bad40b1ee93f7e3e48f7aa86f10f499b4ef99df2231a784cd571e063d7451b8a35224635ec78488c09ec33c0478791e72e26472ca058d5d15de4a0c59d8b4f24ee4a2c7b08ac515762b44575928116722d2c94a90811dda2f9c5fd8c112532230c7bb8acd15ce) (ReplayFast.packedGroup 6 0x1b54b7f90c0a9b7237c2ca94db1ff9447646e904d05f60c048b08f1523ba5e02bcbd7972f16237426288bd1ae6234c03084bf099612dc78b9311293223548fb911d2f323f8ca0d874f209a1b5488788d0af33231c46e88df07525b047918dbb264e5d7c82690cf204a55dc88b511d91ba5e5c988949911aa47dc26288bd1ae6234c03084bf099612dc78b911d1fc6506c3a7904d2bee1b5488b90c191a2092401e92e91bc25d6a88ec8c711ba237c1d496c1261636ec993975f1bde413488e9116af2f5e2c26288bd1ae6234c03084bf099612dc78b9797047210f486290c0af2f237446388bd00c223542f187c926e637f4bcb959f2bde405c98590e31f7e18fcb3d976320124e848c2874eaaef3774abb8ec4af2f23743e49796a183237c86494b7209a0c04a6b9160af2f178c6fe88c92f2e445cb358fe32d7a3b1c76f91450e9e57dc36a88d1007a4302b35c8dd11be0ea4b608f231b765d7cb35579791ba413417d8301224a458480a91dd1b8e5e026fed6ff1bf936ee9858dbb21c54306468825505c64302bcac7e3086d3a9e75388d4af27386c87e577d9862234c6f3949d289e5df2bc8ca0f237e2842bc7c1c126515e368a29116af17232c7cd85e311a935ce6b988d4af032324bc09264aef3502c83d8eef23d641649558bf925425de2bc4d47f21915e1e97383a9219e5e16abf90e8af070ec417090e2af03069c762577fa1323bbc5fb9059181a2fcc614977e9f2f23441708f9721c55dfe604974ea97b232446f83e71f4e4c841d283a729795df69588f66aef73f3c79957799826596e7758c0f239630a4b2d4efb9df622f29edc8c727b63b1abbbcab520b22b34a058eeeacb73b5cb2d57759d6e470abb9ca351d065c8ca465771ae463b1abb7cd911b2646b2bb6c09d11c15dae60491e5183e47468f490b8a6ef41d49699376a77f41d4969cef12131509e56f942715b947264688c0323924b4ab60c81311b60ea480b4e83946e597451a52d3981a5d3299fcac511862b9c7c093bb168e4a5c7ba907525523bc4777909920b24cfa83fceef20fd4c7646e8719264d4e0e7c093baa2bf58747b08e46a7173c0c7b756178a76585aa36c8dd10c651b2b25cadf2c962b72755ca0f09ce2842b3acddd1bc659d2791c3a921c5548e9548ff59dde416298fc3a5263d4d6e96a912cae07044cb814f3d89d64caa83fd05925615a2e8db8ad12df64a0c89f8b4f20d63da47b8963f156a2b345769281239a2d2c80c928f1dda572c5738f8127762d1c95792911de242645fe8c1123ce4a4c9458f5f117a3c0c7b79289254e3bbc82c8bf9181a30a476b965b18122fcc775917b2d1641fa802d723146935de1d49016a823504445e4dfda01e493a767c5c90c7a4ca26aec8c3238e15143cb878b27794a1646391711082470a956ceeb181e472c6119659183e43e48f48f19217232ec8f28cb723c5503e7ed8590a3c733e48f14f47918e236c4168f98a25f14047695537842e231c76391712a6d35ce6b984cb096e508446f912f26aa083c4648217118e17c489786d3096e1d347a384e3281e470aa1fc8db0f4243c2a05d40b287d472e8e592acac7f29e4b1f5713ae264a12953d40b254d540e53c91cb2e26540aa75d71329d54ddea05971326ed516eb89945aab33502c53c91cb2b3141a6a058a7920d149f653c927c9f135c4c7c451db94f2476a7b7ca791edd3ba68e58ee89ec7502c53c8f629dd7472c7755067a81629e4833507fa81629e483f528ba3964a2a839ca79281641ca8f5d40b23d5479e8f3940b1ab949eea0591e724f54eeea058b36a0b3472c5f150b9ae263162787cf0f15dd3c067808abaadf73c3c57851cda8162ce289fd40b167542668e58be4ab97472c5f350f9ae26316a6ccd71318b946de7808ab89ff340541c893289d4f33e4a1e570d807a40fa6b9cd732e1a3a9c7888ff921521f2c46d91b7099612dca108d99281e237c8a690f9266e0f9c2e287872b953a9e6b9970d11b646dc25b84cb2842237c1f388c907c624cc26288bd1e2e436ca078f9921f24cdc307860b206a1e843cf87872abe230c468803d2eba3a9c9889099234a44ec89f4ea7a40a5b349de55c997da1abc5f5570dae1a57246b9574b981a2fcc614974aab9342a47fc87cb1e221b4c8db843f229a3d2a6dcc0f5020e3b22b6dd2051b024c2cb6d9259027a370c9718db92ec943ee45e803d2eba563476480f521f557c609f81470292384c9718f3b1b8e4d146dc97349c2740541c89738ae67231c46185451e6a17248f9901f0b3a5ccab86c6d31ae6132c25b94212e1a237c8db83e71f76232470989330be259e4af887cb229a3d2c8a08f1d09061224ae48f470e12138cac5874f281e3a9c9ac83a92cca387c72c96a49d4f3a9c3e587e5239a5a949de8e1f1fca3a7499596fb26515726369874cabe335cc25b84cb2842237c8db83e71192384cb3c89332be2062498893ad26e557c678b84bf2be243246b984b70996508446f91b707ce2324709967901aa17c41f189331f761b4cb8692e71b02378c26288bd1186572438c8f470e123b7c271958b27361d3ca07846508e2234439b873b2172238c82c804127763b3c28380f91bfa3b2498883a5030a059c9ac91a91fce0e147008ec511c235ec6bb8eccab931b4c3a64e139ae612dc2658f17097e57c4a1088df236e)) (q (ReplayFast.packedGroup 6 0xe3ca5e91451b8657f2bcdc3e70142026421f8303117a018478b841b2616371cac6836d074a45144688db904aa578c97192d5225936ee46f88c707523c8c8678dbb2f3543ce45e88d306063f24468904b0492230c2f0854511be10fc03090f31c264214819960d20460dcc6ae85c923e6378c02095730b3a4b94a6e8d8f1af64c3c9708ec91d8a15ac93483a5068a098c95d50f3917a234c181904b118617842a288df087e231c1d493112b2e4054a0a838d1ff217ec879957f219e38441fe8f3f2e664344872816904f250ca6d2c8d111be10fc18188c9013a0f9c8519145226a44dc6cb8ff905c20e9c1b683790b9246f47da91ad02ba3694b6dd02d1d914ee65128f691ee258fc780818915ea22f406980d5030e4ee4a4b8f0f250644fc93d8cf91a2e34a421f8f9123724de446f8cb506060184842903320465b6c1b98de3074a0ea420e945d2be243ec6dc8ec916ae33bc55a8ac518063bec83e8f6715a62b346ab928b15d62b9c7b792811f024a248e693bb20f62d445a691eb20d640645a4908120ea4abc7768ef12552572c84c8eef1ebe41649588c1929ce0a5c7a04ecda51a5df2b6dc8df117a0184842930b028a5b6a9dcc8df087e0c0c464809d01420f9c85191351b2e0e3ca5e836d228a55fc1868dcb1b8646ac1d388e121c600d4a7293b91d995e5ebc584c5117a35cc4698061097e132c25b8f1711ba5e5cb7a843d218a235446f8fe32d7a3b1c76f883d25462324b6090c9222e430484a80d5013a0264050914511863f2412a85e111a2362c80a92ecad834134a0d56f5af2e2374bc584c5117a35cc4698061097e132c25b8f1711aa1f24b7a80d301aa5b044618fc90a8a178446882491d86445c9869739202a185440f92ed2c2221f480e95a31dbe4514ad9859d0b2a53747fd56119186178446e87c922c21d34b96910f29623fecab9878b02de5d02b9cc5e12b0223743e493271f7e5ce4385901d10d2532c8b8958b2622568c2388465241e571c8f985930b36190ca6e96a51da6441cadf530d91a6234412488c30a8a237403088c9013a02640508d8b202a207c97691451dbe4c34b084d8b9192234c46882490a8a23749938fbf0e1640748ee958b1dbe55cc76292ed29960b8c99485f5235a55c40b18d8b0b92056c8164ec3898a22f46b988d311aa5b047e488d10492230c2f085452dea23743e4979700c2132c25b8f17209a02d48b0932723ba4054305881f261a52947618f152e5a21ac46f91bb22e2403c3a98d772e553b0e86f935d1afe3b0a986cedf261a58247634ec39186178445e941125ca058c02085c91d8652c2b60d78b2dea237446a87c92f2e131445e8d7311a6018425f84cb096e3c5c8a68dfd2d82445c86088df2cd617c4ac0931103125b0ca4f975f2ec61c2c80e93a122e24d6c76f88d127364b8c81f8f3b2212095c12a8d9524d25d94990566b9192028404c8dfd11ba131445e8d7311a6018426584b71e2e237cb359285202a183c30590171b8e56347e78ec511a209548a986d52bc640743a796232656470c9ad87370e7611cc2338e5725c6238c07f85c11c461722942c8c91bfa237445e975f264e1c2c80e917126b63b7c76282551b764b8c1d296a301fe5d8c6dc85c90bea4edab60c8dd0f92131445e8d7311a6018426584b71e2e41348b093270e9a477480a860f0c16207c36a8dc711a25294124803d2742506c3a992e501fe237c7458d7f0b925b04763917d0c864a147fe56f591aa5e5c26288bd1ae6234c03084bf099612dc78b96f51f92234486488bd0492230c2f0854511ba1f24030904d0602458499394d7202a207c46f94b7261a52948a28d7b11924b94b96804129614c3676f83a705c23b1c9868867201e46eab7ac4c5117a35cc4698061097e3c5cb7a90c8ad8748143e488d3117a3c5c307881f202e4ef41d296c32bee1b544688249274238346dc56f5af16237446a87c92f2e131445e8d7311a6018425f84cb096e3c5c826830129ae090c8fb96f526055a2e5ab968aabff57fc23a9622a9af4584a6b90f4adeb481446f8301209a2374a5b96f52b0223248a283a71b8e405c87191551b8659eabcbc8dd2f16131445e8d7311a6018425f84cb096e3c5c463979711865e7421e90c511aa237c7e48fe32d7a234476382491dbe44743a78753222e57dc88792e91c1a3784bc090150c16207c43e92ed228a597446494db26994bb617192ecaf0317842a288c711ba3efca4391dd10be2324bc082e329964bb499483c11bde46f48d68faf1e7d5e76bcb88c30a8a5e2c46388dd098a22f46b988d300c212fc26584b71e2e23547e487c90bc22344124979d1fc65af47638edf223a1d3c3a991172bee1b5c88792e91bc246bc988816d2b8e170471190f7092e4dfc7a69015103e21f4acb8fcf075254a48b44f4d918e23747df948723ba2324bc094cb265246f47278f4ca35f17843e485452b3e1a44464914505c6532c97690152cfa46bc994885f114246f48c191ad1f5f53740b28faeaf3b234c12488dd118e018446f83a92b2e4054b3e9327219e413480e90091dbe1d3c88b95f7221e55dc7068def1b76532c807834526523cfc0d58ec8af374094abb57998bbe567abcbc8c72f1613146b988d3097e132c25b8f172f2e10f486288d511be5af47638edf223a43067f188bd11a601843a791172bee) (ReplayFast.packedGroup 6 0x429c4098d6b060610fcbb387c91e6a2344124940311861e842a285e110ba4f54aeb94bd1f9e4e7497288c9221e363ca48837308065762a01cf17098a22f46b58d7311a60c0c25b978b1026235425f80610996429c79a88d120965d9c21f940321820d4401e93a12622237cbb181331e7235b26b5d78b1ae6234c26288bd00c223548538d6b1026230c3d0885d1f9e234c26288bd099612dc78b87c91f9215142f08fbf264e23449ea95d723ba3cdc826901d04924b943a7882b1b1e443c46f8df1087a5766a9091989ad7500cbc58f17097e35cc46984c5117a018425b84cb11aa429c409975f0f923efc993904d203a432488b90c11dbe034c06a88df1ad63cd421e88d12e3e453498896452742061cb5197632bb22324b4c91452ae20b8c8168db8a8075e2c78b84bf1ae6234c26288bd00c212dc46a90a71026500c18197670f92178c9b98f3511a2412c76788c30f42151442e91c7220e4f54a5e939d08e21194464910f21f61984adf816f2d413b3e45e80611e2e37f4b22803d27425a8c07f8ecf1adb23248a28fa19dbe3e847a24f358f3e1b54b37d39d10b9500e78b84bf1ae6131445e978b096e235485388132806230c3d0885d2cde4e72b9ed1551e6e1d4ab37c8d300c21b5446882492bee204c46187a110ba3f3c2f486910f924494b7185452cde5cf482693d5261e3b7c41a9677222e443c7068df1118e55dc80f94cb1e69500ebc58f171ae6234c26288bd00c212dc46a88132ebe1f2489296e32cde4134a0187a12bfe21744688fcf106a59149d081351e69500e78b84c5096e132c25f8d7311a65e2c46a90a7117a01848648235047243042f187c91bfa204c92f88d12c8a00f49d0975d21265a8c07a97631c0a3b24ab8969928065762b4cd6991191497e3cf86d524bd35ae45e80611ad635b404f8d5f012e3b1412a966d2cc1599e46e870b2ccd5d4e45e80ff27425d4c468566790c23c4ab8fc18926215cde45e901d1dbe5cdcb1155fda5ce4134a0d57979bc23b12b9bc0412e6d5e2ebc584c5117a35cc4698061097e12dc78b9797060610fc88b88d52bfa230c7e485450bc22344124904b2e3e557c3de94c7226e48747fc8de32cce01047a2938125c9599e46192fb25fa392ca6e571f9e2e131445e97971ae6234c18184bf2f16018488b88d52bfa3f24468904b118617842a2843f2e3e599cb9a9015282a0e347098ff92c2e231caea921d234648b4879924f11be4dcc3cb83a921ce426cabf9358abab231c1b683792baa0ebcb995735917a0c0c825824911860184819960d2046575487d8d5d1bc60d143cb8041249e4b947d09734accf5c7cafe84bf096e132c78b84c5117a5e5c6b988d306065e2c03090c9222e23547e488d12096230c2f0854501aa034c21f88c91b4a02748a28fe305c2599c1c68ff9237a58641fe921d0e9d58664649135235a0db41bc96190b91599e12488c3087e0c0c8198dc72cce403c88c566785c2230c2f095971b8e373c80790450082471ab0cc15d2db7056cb6d571f9e2e131425b84cb097e35ccbc59797117a234c0308303222e2354afe8fc911a2230c2f08545297a2324b8f88df1fc6524490e874ea923131445e88d30492230c26584b71e2e0de4aea8d5d23e60d14020922d2eb657dca48571faf165e5c2628d73117a234c18188d52bfa3f2446185e1297a2324468843f2e3e4054a0a8401081a384cb0b921d118e468c92783a90f2e43aa87dc3792baa3b949de571faf165e5c78b84c51ae622f4469806106062354afe8fc911861784a5e88c911a210fcacb8fcf07520e9446395810be24c44aea921d24ba588ca0b857d2655575645e824911860dcc1b683791d92357402095d52ae552f678b84c5117a35cc469830311a2412c25f9117087e132c25b91451dbe4074a5e941b11be0f9cb8f54bda0121d4aafecf17098a12dc26584bf1ae65e2cbcb88bd11a60c0c88b88d5087e57f4a5e90fb2abe1f143de94c7226e56a47f390151bc6586477296671b720f8c86088deaccf22f40308f172742234436a96231e8a599c9c0cedf2e6943ee78b84c5096e132c25f8d732f2e234c18188d52182131425b84cb097e35ccbc597971e2e294445e88d300c20c0c864911711aa52f4afe843f229a5c9461888df21f64054a0a838f270223449d096a301fe5d8c7678f3902664dba9c0cf17097e131445e8d7311a60c0c6fe9117099612dc8a986d52bfe588c3a78f4525aa11cc2338e811dbe1cdc39d94030e564514b2e95bf0e5a17249c08609269a44247dd8ebf1ead43ee46f843f229a37f418188bd00c2428c842902326162dfc6f183a5075243ec46388d1232e560436a8bb727724c42a5ec43f229a3c5c4698303119252f46fe913707ce430446f54bd9e2e22f44698303222e4304a5e55fd9e2e131425b84cb097e35ccbc59797117a234c0308303222e235421f914d0f9237f4afe94bd2f364054a0a838f080236ecac085f11fee4c44bb18189274223448a986d5203a220cad18f4b210616d4ad9579b898a35cc469978b2f2e3c5c25f88bd00c20c0c88b84b70996235421f914d0f9237f4afe94bd11be4c2cbcd8fcf0752231cac085f126220624b619763274223448a986d52bc64074441874f2c463d2c8e187370e7611cc23397610ce6238aafecf1711a60c0c86054bd9192028421f88df2f36))) (q (q (ReplayFast.packedGroup 6 0x406483a8ef1213254448f3907d2516300c7af940b1dde41645fc965b181a4a8461492ab1dae47ac83d92891ede3c0c51b8a350a0e14048e4548f8a2e523aa74d3332aca16c4a7450c191be489ca374e139192218c4079564a37b24d489657579ece5d5c764545baefa516c76450a79d063c0aaa3d5470472429a766d05921322ff4766548392664082aa3cfc3118a236c4618f17117e436cb2690c92a8e3c442f190a90d2210ec11892cf11be453c3358fad1e86231c1fd92632d461e4ca41564d8a2e12f43a691530da65b3c4685547a1b622fc78b954722d6234c45e86d3126a588ab4cc4b52d313f0e6b588bea7174e2c944575d9dfe3dbab4cd39d2019545e1f695169fd32944ba2576386ee0dc489d4db991a24b746dc931aa56f3da47b8963f156a2b34573929d15be4a2432691c59ede28dc7814f0d91ba1c2c786578ba3a247926dcc9392c7a4b8ab12d04d0e324324b2f88d2aeff4a747c093bb168e4abc94892a71de25dfab55d22720393eae7f18752ae7f5cfc3a7508da18e3b64b92556fac7e3cb67b88f7314a253fc78152a5a54a43e29adcd571ae73dbc9444d6b896e35ac78b84bf1ae6234c26288bd00c24d6c79683032192236c46a956f11a2423406a80d309963eac307860b2d56443c81a874f08765892b55c8db103222f446988d10492018446a83032192035406991172abe0dcc1bc836d2d56237c7f1874f2bee4ba46b38db911925e2c90285e10ffe230c79593a1118e03d49e491c49b7322f4468824911aa236c6dc87a10bc2466499b85c9113242f42cc8e49246a3b6c98793c91d9200f49d0813f280240c26dcc8bd11a20924461803d274203d46dc93c9206246a4703818721255aae469836d06f2405446888bd00c20c0c21d90a311925e2c90285e30bc2230c9d08db91dca5aac9049310aadf236c3cf86d5273a4cda7d5c8db1e2e12fc26288bd11a6445c25b90cb1f323aa487888d1273a403c3c987a104923eacafb87ff0ff6443c461956f25ca383481883792d4636e46af85c9277a46a47038dff24de23240c3820d256d423646d8f17098a22f425b8813211a432c7cc8ea90f261e84468939d11861ffc3fd910f27420de420196a32ec617249de926f11923fa4b4c4f2da6b635ac46d84c5117a35cc4698061096e3c5c46e881311aa432c46891431d523cb43c987a111865d7c01e93a101ea5d8cb22975d1f861f24b2693271192413480e8fe9237a570cb4c8f9f2ae23b229add0a911a95e2eaaf93ab277935ae78b84bf1ae6234c26288bd00c235ac46a978b2412132c25b935b11be3f8c70988dd06065d9c86088c32bfe23448008d5d1d8e3a148ae88c32422132c25b84c50bc23b1c77088bd11a609244618f171e8a57dc88787f51c1a55cc97d4d5d917a234c181904b0492230c7f180611dbe45143a788c92bee443c70692e92abe0de46f095730bc23572800c8df099612dca0d50c191be3c5c8604e13898a12dc26584bf1ae635ac46a935b11be500c4618f1711a622f40308fe32f1657fc46882491c264134385901d222e1d3cafb910f1c1a4ba46f0957323ea562c80088c6aae722f412480412ae64b94bad8df11b1e52d2709d41b11bd500e78b941b209a4302acac03d1e414d6e78b84bf1ae6234c26288bd1ad62354bc59209099612dc21e820f042e232446385f126b6237418195bd2ece089caca955f280657fc2f085451c262344811973506a253d4b68850927b5500e1b684c5117a230ca01874d2bee1b54b7f88d104925ad401e9031292a36e29adcd6b2f16085c463820f11923c5c25f8d7311a6131445e88d52412132c25b935b06065d9c7dc95370ea61d3c44186d5212e234482595a2a6b735acbc58f171ae6234c26288bd00c2235426584b726b6083c4648217118e17c421e87c90a8a580c38595b122e257fc836958b11a23f3cacb9573202a5e3a9adcd6b087a3c5c25f8d7311a6131445e806111aa5e2c26584b711864d6c3e48fe6a6b7230c10788c9042e231c2f8843d209a1c2c864953722e2089c836935b0e9e3f3cb7c96ff202e5d8a7f3c217118e237426584b7264e4584a24953722e21d5c83696ff1f9e405ab01d60322c1565610b88c7041e232446e843f060656547f3948d212d500e461820f1192085c46385f11e2e12fc26288bd2b7a089c21f920909960db41b99403212e14248b88f7926b646947979093068e36e2a01c8c3118e131445e84cb2b8a3a14bb191711ef24d6c8d28f2ea91b1424a46965c9ad75e2c465913126a95e2e26288bd1ae6234c03084bf096e3c5cbc58d6b11ba0c0ca01843f2ece2354b3a88c30f4257fc4688249209659bc1b68373223257dc2a285e125d24f54aeb8de125ca363c6bd8ec91d8a0d147d1566fa06a443cb375675af1635cc4698d6b11ba3c5c25f84c5117a500cade806111aa03540699767087e0c0c26584b7218259d4988971f240a3cd446893a12096591409996a311be237421f83031b4a3ce49948ff91032531c84293bd1dca36e2b3acf17098a12dc26584bf1ae6500c4698d6b11ba0c0cbc588bd2b7a018446a90c101aa034cbb3843f0bc64dcc79a88d104920d4401e93a120964b94b518d7b1b4a57bcb3a8fa11d893cd66b988d3096e1e7c79a86d5202a531c9275403a14e23526b5d78b1e2e12fc6b988d3098a22f403084b711aa) (ReplayFast.packedGroup 6 0x449cb2d92a1255647ac83d92891ede3c0c6ab8a370c9a363a6f5cbb71186234c6a78b5915ea2cfc56288c7280a232470d88cb118a4c4c5128f2d2c7e2ad4566940b1dde416406a80d3236e2b44b7d9283227e2d3c8f3906b25264a2c5bf90811dda572ca4b8aeb250247345a5901920ea3bc484c8bfd251a21a478b955d186233e446f8cb511b658dc8308f43033637ac8ae85dd0bca4ab473495ff2dba23443cf86d5266a1d3c88d8e611d5e3ff47aa8ee3271e2112956cac5236e2b44b7d9283227e2d3c8358b7f21023bb4ae588c9292e2bac94091cd1696406483a8ef121322ff470d8f2d2c7e2ad4566940b1dde41645fc8c1323ce4a4c945928d1862234c7379725255a4a8495591eb20f64a247b78f032ee60e8ca27977d1ece51b48e4515d9192230c4698d4f118e39bc67c8cb522ba531446896dd2b4a5c9480e811f0246449c7438ffd1ece3b8ca274deb976e353c5ac8af5118e50148db8ad12df64a0c89f8b4f20d62dfc8408eed2b962324a4b8aeb250247345a5901920ea3bc484c8bfd1c363cb4b1f8ab5159a502c777905917f2304c8f3929325164a347378cf911be32d446d86430c8e28dc7818f6f251241ec8f592ab254253142ee92ad1cd25b74468879f0daa4cd43a7911b1c7e3abc9cb8682a55b3bac6078c29239630947c78d992e4a4074b2d8edf1ece4ab4a27946507463b12a62d15d1e8a59144684e43aa8e232cb1b8fc3118a230c78b92050466390ca6296dd2c8a4ebc893901c9e8f22fcaa388cb11ba58dc8da8d151a4e3f0c46288c31e2e3c2c7a38fbf264e237c8dc891926f2402c4698d4f118e45fc46188c5119603f478b94e30312413498980d301aa145c469806725ce3c2c6a788c71bd64f747a192d92c6e232443492b7256a16cc9ab95ff2b463704bc995a5267a234480786d5273a4cd2bc9c8d300ce5d8c89d97932acd4ad646488c31e16234c6a788c701fa457495a88d10b3e5694bb19566a56f2edc5bf88c3118a3c2c4698d4f16b22cfc46494971e1e2b145128e1b1e5a58fc7808ad115d63e1c89f8b4f20d6420477695cb0a2e29444639405256e3e148e68b4b23ce41f494588690c86191c8e295229a9f570c80e90cb2dba2342a91c8c9292e2dfc46288cb11863c5c07e8f430a2e4134469806725ce35f40c4931301aa034c78594e32c6e2edc59f8ac5118e2d64a0293dd20324a2495a907520f617747788f8321324eec5fe8b47251a4abca918d4e9c3728447558e2f2039353e67c88df1186232c0c4904d2626034c06a85171e2e234c03392e7118e37aca278f6711b632d47378d4f201e4cd470d96dd096a2344ba986d523a6398471f8eaf24d24e5270dccb526464e74bbe86d528da23426a7c8d300ce230c99d933d1a9e047cbb1913b1d0e559c70d908d1b8243f26f5c8d300ce230c1bb8deb1be6559c99e90fd221a35946d4911ea56b145c78b904d11a6019c97388c31e1603f48ae88d12b4a5b74b2281252ec64074ab391271aca55c49d7911f1d9217341598df325693d1e4628f171e1623743e48fbf10c623248bf8f46a8db1c6446988c31faa5b7446395c32039551e7e188c51e2e551ca36843f087224c446a88df26c2453c2f19350a92b09cc95d546da8da525446f95471f86230c78b88d511ba178c3e493b70d213ad646e88c510c6533c7e094d51d6a41829dbc663276d51b6a4a88df2a8e3f0c46288c31e2e3c2ca3692112ce6231a9dbc8c9118a44c4335914f118e3d0c9b096a302065554b3e85c9276e44eaa4ad547087a42a446a54f59c663dfab2ec15b02be45ecbbf4e8791a630c4a7392b0a44f2ab4b6a8aaaa357306c60c949d052a0a2c8d55157ac3a5172b5cd37b1ee258fc7808ad115da4a048e68b4b2032521465a8f032e8a3dbcb0e8ec92512381c5f5977ea67f2e047af8ac511865d1499f949d28b9591e46488dd290e16e4b23546d91ba231478b80fd22fe538c7858f4311920e5ca3692d9229e218c46996b922ae489c033850f209a39bc7438ec725ce3b7cb2e545b98624a64a278f6711a6431ca2d57359ee258faa5ac44d0892170a6c7c8bd24e25324226844928d6170ab9ed37923714b4636a92d11d625d6e98d893925b95a66a3292b0aa8f3f0c46295471e2e230cb4c975b202a3c2c9b594ef119222f446a88dd11b6203c2f187c927565bcabadc8bf2a8e230c7e188dd118a5d6c805900d11a65b74b228935098e5cf480e8e7f22595d6e46d954711a2237492fd25f11a955ce081926d22760edc7995323a18e3b74b924f2d9ed23cb275ad6a30b81522e0b0948a9c87413446888db1e2e4324a61916d2cbe556c2e288bd1c86116422893351d6a4c8a7a2c5c508a61722908c8dd047252a4aed9326a2bb235446d879f0daa1f249274d5d91ba1f1c98e569991aa178c46a9699202a22fc463954711ba3f0c46288c31e2e3574ac090a90f92232411c90612c665a8ca3a88bd0b8258943a9917322c23b7c74591d49abb5a647e188c31e162312b4cc8d511b6231c45f926b106a43c486588d12a8e23747e188c511865a6446990018e323a4ab4cc8dd2c8a5b742639699203a1fec3a98f371e2557fe7188e3526ad515e46987d128ad551eaa388d4a39323445bf91b715a25bec464949715d63e1c89f8b4f20d6420477695cb1ed23dc4b1f8ab5159a2b9c7c291cd1696)) (q (ReplayFast.packedGroup 6 0x2d2c80c90751de242645fe8c1123ce41f49458f5f290a32d4a058eef20b22fe4b2d8c0d254230a49558ed72e9e47ac604907b17e64a24a6c90a71edd56b646188cb031256b40e995a4a43b454c3a688d1243a536c45e4e3195ea230ca028b7f1192232c46a843f11b610ec46f8ac52c6e218c71885c12dd240743fb91289c632edc8f391b715a25bec941913f169e49dc945949715d64a048e68b4b252a420477695cb1e5a58fc55a8acd15ce3e049dd8b47252e41d4778909917fa4a3452888cb11aa10fc21d88df236a521465a8cf91a2a3c5c7188e332ad649c4834906725424aa4777905917f2304cb2d943d1a52102cbc494a126253d1643188969e8f3f0c46295471196230c78b88dd1e8e10f446a88df2c6e22fc7a290151cea3c2c83096332d4622f425a8fe31ec2413443e8719203a234c76f943726d6231c8b2973f0ff21b542e088d12a92532c8a2543791ba551c4658f471ec21c6461888d31e2e3f0c46288c31e8a405483088bf2c6622f425a901d1c3621f473a843d11be3f8c08180f31e162bd446a91b519f2349c5db8b3f23ce2b144648b7f286e525cb778d171e1e231c5ac943d2506501483e913f236e4a2c5a78ad120d62bac84092811dda4734ae58b4b203241d4778909917fa4a34b9f8a250daa3cb44688c052c7e5ddca754f6191863f0caa38f47119622fc7a290152c6622f421e94db11bd3d1646e954711963d1c7a2871911a63c5c4618fc32c6e22fc737904d11aa10f446f948711923e54b3388c51f7e47747b0822d1b46040445e8935096a4754b9f8edf0daa2344a659265032e562c4634da3aa8e2edc46588dd2c6e3d1c46a843d11be521c5c08ac51f2a294446493f326f63dc4b1f8f0115a25bec78b88c31f8622fc7a28e1b118a599c826871911a63d845128f031ede3ddc5668aed1f0e44fcb9091cd16a22cfc5a5929521023bb4ae591e724ee4a2c06a823301a608b47df91dd186239bc8da9485196a33e469390611e86406c1e583cf072e0e540cf8b57267a345c80c91ab287a41d4778909917fa4a3495890591dde4aa49578b472776368c45e9403222e38cc0fc8f7f15ba49f4573907b1f05368e461871911a646ac6188b8123ce2b1452888c927e64dec7b8963f1e022b44b7d8e1b1e063dbc7bb8acd15da3e1c89f9721239a2d4493b928b16964a548408eed2b96406483a8ef121322ff49468f59236a50f482688df290a32d478b84b523aa5cfc76f86d5228a2344602935d25ce30446d1805900ce45ec57a915f28ba5ae27b0c8c511963c5c978916d117a475476f942b072e41849b096a303de5e249894f4591ba58dc99354db896a131ca0d54c191aa449c469964529822342893c8d50da6547aa60c6d5298244226a7d1290fea5ba2977d5f725dd3d1e46a954711ba58dc46d8fc311863c5c45f8f471a9e5af489390151cea58cc45e8935286e4dacac588c6a86f2374b1b96bd117e3f0c46190152c6622f48ea8e75096a3f8c40788c910c6533ca1b94db2dd23d143fc874ea86f551c4658fc32c6e230c80a9633117a23248ea882b096a5cfc7d987ff286d3ece4078fb12de5449eb5e88db11ba23144658f171f7e521cacd91dd1192231c10581971e8646b4b518101117a12d48ea973f224e44a43c987ff24de17226a7ccb51e8e2bd446d88bf2a8e2374b1b91b51a2a349c7e188c511862edc59f91e7158a3c5c46f91b926f233e46a790151cea3c6c831880f2c664b64b5180f3020622f4a278fb3097a12d47b38f0f14a25c94941913f169e3d849f9936b26f6231c5ab8f71232e489c835963f236e2ad49498ad1159a4a2c575972115ce4734a838f8116963bb49dd90192b962d1c95792911de242645fe928d26b62e049548eef20b22fe4609965b25424aac8f5907b25123dbc5128f02a6b707fc78693db0c9219148b085c31b1f4134aa44f61917e22f425a9725097a2944aa38cf911863f0c46280f30206513c7b389351f6632d446e9637176e2cfc56288c916fe3c348ea8eab1ec21c64512958b118e2d64a028af51f663c3c941913f169e479c5bf927725162324796963f1e022b445759281239a2d2c94a90811dda572c55a8acd15ce3e049dd8b47252e41d4778909917fa4a34a278f6728163bbc82c8bf92efa304cb2d8ec925423b949558ffd23d6363c9ad907a9ec322fc75588bd097a2374b1b91611d2629447e19547176e2cfc61888bd196a2bd43a99153144a39dc6028f2d17da58fc7b08f6f1e06355c51b92710c9a52d2bc4c2332f11353eaa388cb11be33e46938d1511ba46d48dc9379123232d47a38af5117e58dc7e188c511862edc59f91e7158a3c5c7df932720163c7c7378e1b11a629446a788c716b250148db8ad12df64a0c89f8b4f20d64a4c9458e4327e6065c9bd8f432ae63dc408081032c3a58fc45e8aeb156a12d49408acd144a5c948e6950715ce3c0c5a58eed1f023dbc80c95cb27764a245a392af25224a9c7788eef1d99390eaa38bb71f862cfc57a8ac51186232c4698d4f118e50148db8ad12df64a0c89f8b4f23ce2d6483592932516231478b955d14a2386c7378e8511be33e448c8cb511922dfca4b886921022bac77692812b9647345a5901920ea3bc484c8bfd251a390c5128f2d2c7e2ad4566940b1dde41645fc8c131bd6040408188bd289e12d48ea8f672e4a) (q (ReplayFast.packedGroup 6 0x4b3c9fe906121ae38b4ade91d5096a43c473a8ffd032e23244389453284a142478895fcab7b38dc7e188bf1ad6231446a87a11e2e498c82d88c720c2435cae688d31f5a065c4648af51b1a4ff45ac88bd0202018408996532b7a2b0c97d914709d623446028a251422575c1248f2d25ca58fc7794e2d8a2a5092779c8bf1ad62cfc8f38b7f20fa2324a4b8f0f250644fc5a7906b21023ba47808ad115d64a048e68b4b203241d477995cb1ebe234c1818c311c6e51ec7e180d301aa08e45db8ef1213253ac82c8eef28162b3455a8aab1c5a3544097836d2d0951eea3d8fc30bc22352a3dce3711be10ec46e843d11b623547e187a1117e43c46b588c51e2e51ec86b9062a8f7237c71b843b11ba10f446d88d51f861e8445f90f1101e4cdc3e493ab28f640546b588c51e2e24d4b7985470b224d844648197118e18a4896547b9f8638dc46f843b11ba23543e492c311a210f446d87a1117e43c440795cd11a646646b588c51e2e59148318d6b28f62312a10d41b284240744698edf00ce4514afe5779a1023bb26a7d1431e6536ce6d9908ca25723141e787a121ae4182a7acb8123ce3c3c941913f169e49dc94588c927e64dec7b8963f1e022ad45698aeb250247345a5929521023bb4ae58f5f203241d4778909917fa30447818f6f25122b3c5738f8127762d1c95792a91dde41645fc8c0d18523b5c7c797451ec653d49915507879e540271bc8d511963f0c2f493689fe3217c8b0548f918a3c5c9fe94e32961487642f87b91e253d1e97d92fd1d5a3fba77ec5df1df958be1ce9060af175e2c65b524791aa23743e485e1248e46648f9940c9c5f38bc71a932a9dfb2374b129326a72f4e5c3404f8fa4f23e3ca7d8c229ec73664acc8f6318163094b2c8efd21f242e4b1755478e323a4a7e1cf1711863f0caa388cb1e8e10fc21d88df11aa22fc90e90151cea58cc45e8935096a3f8ca47936b118e3cac3a9973f2b161fd47429164a91f551c4658f47243a39d421d88df117e3f0c46288c3202a58cc45e84b51fc610fc78b88d5291e2944830810301e63c2c57a91b519f234545db8b3f23ce2b144648b7f292e3c3c941913f169e49dc94587532e7e508451288892bf23fc44698c311c6e34a44688c05118e2d64b1f943d280a41ac7808ab521022b445668eed15d6502cae592811dde3d7c8e69059169653ac80c93be9fe3236c46f8f2b0cee1fd47f8521d917e551c4658f4711aa10fc21d88df236a3f0c4628f17118633e468a8bb7167e479c562959b118e2d64a02955d236e2b44b7d921d27e645fc9b5819726f62bd4204839d073e3d0c9418d29020244fca1e88bd169e523c25a84c720d62944865979125263dc44688c05251658fc55a8acd15da4a048e6950716963bb480c95cb1ebe508451288d318623c0c7b79289253a3e049dd8b47255e4a9c94894c39dde3bc482c909929d5487656288c32a8e232c7a3843f11aa10ec46f88bf2b36231ca0291b715a25bec7e188c51e2e55745ac91b519f234545db8b3f23ce23245bf949720fa2bac9458f87227e2d3c83590811dda572c90e8e6f0a2e2944a618a252ada2344602912b1ebe538c830963315ea040c45e9281096a4734b9f94211696234c618901920ea3bc484c8d4f1a5250f4a7590591dde502c5668ab52c7e38de7b88f2d26f628447558e37146d353e46d88df10c6353c80e512baa8e232c51280d50466034c5db8b591f862cfc56288c3118e50148db8ad12df6525c5758f87227e2d3c83590811dda572c8f3907d251622fc7a388d5087e10ec46f91b5290a231465a8cf91a2a10241cf8d292f2245aca1e8f2d1e0658fc7b78ab525122b3494e907b1f0a3e0c8e693bb16962d1c80c92af20ea4aa47788eef213241645fe8bf9251a304cb2d92a1255647ac8398af501fa569408f81231d0e4fbca108dd329e955b646a88db0daa1e7cab654c3a43a145c528904d1192551c4658f47087e235446d843b11be22fcacd88c7236a3f0c4628f17118633e468a8bb7167e2b14a6192f122562bd4bbc90612c664d84b518a251c3634a4a1e8db1141e28440ea84e109b64c4ca0b90f1240a1b3436b87fb2b7e171a6d8cb7f11b6566c5ac8b3f118e50148db8ad12df62324a4b8aeb1f0e44fc5a7906b21023bb4ae59281239a2d2c80c90751de242645fe9633117a432c6028c1111a2479c83e928b251a521465a88c51e5a429cb1f8db1156a2b34a058eef20b22fe4b2d8c0d254230a49558ed72e9e47ac604907b17e64a2490d8f6f1dce3c0c6ab97232992475489495c9204d386e465843f0876237c512959b118e386c7185779aa8e2edc7e18b3f23ce232c7a3843f11aa236c21d88df117e566c5ac8b7f20fa4a2c56288c3118e50148db8ad12df62324a4b8aeb1f0e44fc5a7906b21023bb4ae58f17118a4874826851722562bd494091cd1696406483a8ef121322ff49468a511cde46d4a428cb519f23454204839f1a525e448b5943d26f63dc4512963f1e062ad47b78acd25125de2895c8c3118a03f48958f42a2d755acbb9512ba25645acad6939f11a5487645f954711963d1c21d88df1f86230c90e9633117a12d4263941aa43b551c4658f4711aa10ec46f88bf080e101490e50a796fe46dc56896fb1192525c5758f87227e2d3c83590811dda572c796963f156a2b345738f85239a) (ReplayFast.packedGroup 6 0x2d2c80c937d1ee258fc55a8acd15ce3e049dd8b47255e4a44778909929d64164777940b254e4fccbae9288a767283c50884db276539be3a1874eac2717249de9612a84322ac44f9564a91f294485354fb918e082c1f783ed1ae2065cb70926d077a3e7a738d0151ce13d462f1959ea313237c33b9188aef35de4ae5538da03a3d12a33c8db0f0e519a738ce71271a3d42ad0c8d5087e236c3cf93370876237c46a843f11b657e4ad095349daf03cc0cf8f42a5334a6476b94fb184d5a664698c312d3159c646e84e309aa45c480e91612eb33a2c3a94e0f918e46b49328e0f2eb1584e93791acac87235436a8795249d43e678e88d2a967172446a91f30b3a52ca8f4cae72705596677591cb181e309460f965923d243e485c9642aa6b1e7c36a911aa48f171449e85c8a76b137c9da547ba89e3b6ca044e2d8f0e1e4c71bd3af277938d629f91f2a5a34b444684fc391aa3f0c2f08e35118e38dc71688d5087e237421e947b117e35ac4628fc31e2e491ca9a9613097a24d425a84c71fc659c4b3391a123aa523c41e83972546508446456139f8622fc6b588c51c6e51ec716843d087e237446a8e35118e491ca9a8f17117a042ca808f432ce20f341e592d92586468446896131cde3c4caf594c0ac27599c46388d51ad623148b896130abe3f6c91693c529ba234c2a48f3caa6b35ac46290151cea3c2c9fe9501117a24d425a94b11fc6217c3e99164a48f38d49238e371c5a10fc21e947b117e3f0ca9a90c52d56599cafe8935098e562c46355fd9f8651ec71b8e2d087e237421e8e35118e431445f92472a6a5aac8d095eb2bfa232446888d51ad6231478b88bd1dd239bc8aa954907820f341e594c11e86545408091a32961530645e88c711aa35ac46281b92982449ca58958711a557ae46a85491f7a14e43c594acaa93231c46a8d6b118a3c5c9fe8fad2c6652c496c84eb2c261d4c2be889f23053ba671b8e2d117e35ac4628f1728f63f0c21f843d248e38d4a9a90c52d5657f446488bd118e46845c08c0511a22bd469388d519f246d468b943d11ba3ba41e083cd079655247a195eb2a2a0404a58857d2aa9468646a88dd10be1f4c8d094cd24395526463966722e222f446a8d6b118a4b64b09855f245a3c84020958a9dd335ac4628f171f5a3ba4aa48bb6ad5730144688af5118e349c46a8cf9236a345ca1e88dd1ad6231478b90151cea4ff47d696ab1b1e2e04aa48bb71dd224d4bc6870b22e247d2bc6c4b528353ba69f98d6b118a3c5c7d692d920c2363459f88bd2c66044c5618ee92836413428b8719203a234c76f94cb2f193ba64639193236e2b44b7d9283227e2d3c8f38b5720d64a4c8408ee91dda572c7af937b232e12cc26a8e3314a2584c7bf8f710abe49ccb1f93c51ede2ad44698c3125122b3494e8aed2e423e048e693bb16962d1c80c92af20ea4aa4a615549a29e1a426c7d4cf03fe363c2e056ab918e237446488632e8e19dca67883d2d5538d646a8fc30bc23f0c71b8e2d11aa38d43cb9549087e2374a3d88bf1ad6231478b93251192406c0cb820b22fe5a8c0858fad117a24d4aed8f2525f94c9671b947b1c5a22fc21e843f11ba2354aa48e352bfa35ac4628f17202a39d47d69501032e22f44648935096a218c7f195332c4644b480e87f51cfe45a271ad5491c6e38b4a3d88bf1ad6231478b90d720c2406c80a95fd1191422e8b8908aace338dc716843f2bb62372afec43f218a521aaa4ce371c5a235421f947b117e35ac4628fc31e2e54d486288d12a9240541e083cd07960e5ca4394771e3e599c464901b032e5a8ca8a878b0f2e3c94aaa88bd096a131c8ea8edf228a57f49af8f112ce15556b51810123464bf2792c197072a0f0480a88d5087e237421e8f252926217c3e991a1243a5334aaa51a391aa1e5c3c5847108ca15f40208f210e9e468c916973f0e8638d4719932525895456b5188d111aa35ac4628f1d2306493c46987d32bee3cf449a95ab0b220504a8a8f249e7b22f4b228f2100824beaaa4c8d511ba35ac4628f1727fa3eb40cb88c910c6533c2e485c1240247cc826859d0b26166caa488d3245a532ca6e86cd0dae568ca288679248a238c2c88e219c4244b2923ce371c5a235421f88dd28f622fc6b588c51f863c5c1e793fd1f5a4b6492388c72a32178479e540fa8c252ba79ec8c7105a23543d094ad1d32157c79e940ea48f22fc6b588c51c6e3c5c71683cf1f5a3f0c46a843f11ba10f4a3d81971192218c923912b2a0e22f449a84b5098e3f8cade884b10563b1c80e96670ffa53e2aded1690ff2588a967d2d927c95676ace88da9c5b38b47e185e111a938b671688bf1ad63c5c46292cf1f86236c98487a111a94c2646d90f121ae418a716c8db28f638b44638fc31e561e8446a4e2d9c5a22fc6b588c51e2e23240cb8fc311b64b3c78d93090f422352716d2cf117e35ac4628fc328f6235446d87a10f924cdc8788829202a203c9fe93bca59f22fc7e188db1a2a51ec8da8d6b118a38dc78b88dd1a5210ec46a8cf9287a1e8482d9263266e4b3c463882b20c23eb49fe90d7032e2324ae688d3060638b4ade91d510e250943e29199114a065c46494512cbe14249735425917e236c71b88dd1f8623543d0905b118e35ac4628f1728f6498c7d6819711924cdc4158d151a5233e48da843b287a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bacb7d8b4f20d642048aa88c927e64dec8cb8a251e063dcc55a8acd15ce3e145a5901920ea4b4c5fe9383168e4abc9548ff517f2304c8f3927725164a349918db32e8958fe461846b2c7e518497e4fe9970246dc57596fb169e41ac840915511924fcc9bd8a251e063dcc55a8acd15ce3e145a5901920ea4b4c5fe8c1123ce49dc945928d196a5d247f45323970246dc57596fb169e41ac840915525022d2c80c907525a62ff446493f326f6465c5128f031ee62ad45668ae727062d1c95792a91fea2fe460991e724ee4a2c9469745264612d4a7a4f8b8a2a1702aa5c20f2de24b3aa9dc8db0f1e54ea8e8d1d12a963e2a84cc8db0f36203c8784e7b8ea61cc473d544d91920ec4a264e7b917e11ac73d52cf91be231c41688111e363f64967544d875e4514b65944d26bd3bc696b9320a777177c9b44f81917e1c2c38c871511a645c4907912c9bcf57dc3a64e41a5ae3b64804563f917e11ac89684c71fb14736462810d072a4182b27d64f1d95475e46280f723ad4a0e1db8ec89f0f3b148639698acab59548b69552a1734054807884f26154a7e61888d32356381c6118beb254a2fcc78c8c0919765e2e60f978b2c813e267c4929e9f173e2c85c56fbadf63e1a787cf0f250544feb7d92829e033c045694f779e022b428dbd1b715a1476e8ed8f769edf3dbc7bb5289a3b64a227c3cf87227d4a0e941913e9f0b3e148e65281a50247327b9cf732c7d3cbe2f092051e5d537ea6f88deac4b1c74b124e4b9c9639028d0d1a111bd3d1e7a388c2ab5f56bc46f5539a48e54e2af5c9432bd555ceab988c69f2f3e5c46d56dfadbe2312776ceed11a950a6a1488c29bcb37946f3568dad1a236a76bced71189487690e88dcaa6b54d446a5177a2ee2312bc1d78311b53c8e79188daae3f5c7c4655767aece23028b9c48b22e5574e1b795d2adef10ecb7b55cbaa16232ab5dce912d755ade23596b6abaf00f4aeb4e71a40a064aba6c3012e993a8e7518e709fbf3f7c46e5597ab2e236a814d0152051470682691c09ddb1e4c3e1924e9ee32e047879283227e2d3c46493f326f63dc4b1f8f01156a2b4c5759281239a2d2c94a90811dda572c5668ae71f024eec5a3929720ea3bc484c8bfd18224abc9548eef20b22fe46068c291f1e479c93b928b1ebe4a64ba28f6329e65c92ba5c8d1180a5364ba54f8d918a03f4043839720c147a65a38acd23d15afeb51810b21ae22f43cb846b2d7d3dd656291b715a25bec941913f169e2ad45668aed250247345a5929515ce3e049dd8b47252e4a3c77695cb11863c0c7b78f7525223bc484c8bfd1822479c949928b1ebe4aa47c68eef29b241647628bf92cb63b8483450fd91a6019c46180fd0f3e41cc468824706ee443487e8173056635a48bc507391a6230c807879f267a2344bb1929d2275524e3cb9492aa233044a888c049f07479c83e928b236e2b44b7d8f691ee258fc55a8acd15da3e1c89f8b4f20d6420477695cb15ce3e148e68b4b203241d4778909917fa4a3445e94850e261c248b58f031ede4a2483d8f8327762d1c95792a91dde41645fc965b25424aac83994f31eba49c42ee8ec70882110c41596aca53b234c03395712acd38ce8078dfd24a14f067f193c0af1b596477b91b2a0d34a8476394f320d13f6646f84d522e23f8c7ec4d8fa5b2076477c4d9991be1e8479554298bc256aab24d649285149e693c8d98a2ab3bb4ae5565d8bc65452a79d4f31179393646a86d51c99547e46a88dd0da61c64a8f52b1a93a4ac2b9dcb8111925cecb1f8f0115a25bec941913f24f641f49458c05156a2b345769281239a2d4483590811dda572c7af8b4b203241d4778909917fa304494c93f31e062344a428cb51ede5d149448adf2cba2b7299fcb81158a23249f9937b1ee258fc7808ad12df64a0c89f8b4f1e063dbc7bb8acd15da4a048e68b4b252a420477695cb203241d4778909917fa30448f392772516234c618933eaa3f547c8aa5541918e44ecaa08ec8ae9b021ca6556cf9ffa402c92396cea54f2bd4a0592a727e64e2abbecbfd18224a64a278f6717f25df46068ec918524fc4ba65757994a329c3a3874111c53b8e46988c311a25914afb8f1f14a2237457a94972ab64c9c7df9247209a1d2c434864d1ffa193c65393af146e3b8c98c8b7f0b824dec125845708963dc470692712c7e44ec77f8f331ede0664a2797569d57283c5088eab09ae3b1a8d1cfd32345533623f859b0b85555680a96f3277a22f4b51957cab0f2314b19957d1186157cb295127827e2b128d1c47f0b8d54563358690a917230c3d090d4aebb1724464819704165d74a4591acaa93568ca504de79bce230abb8ca352ad65dc2774c36d227548b6041810122ed4f5e07993d69bcf379c91655fd9ae641ea77fca251dfd462646f886f23114ece9d990a6ad5737249a34f3da2da234a939caf5236e2b44b7d9283227e2d3c8f3906b25264a2c4648b7f292e45ac8408aeb26f63bb494095cb239a3d7c5a5901920ea3bc484c94eb20b23bbca058acd156a58fc7b88f7314a249cc7e892711eba111476353c5ab362d6446a946715ea23247fe85c3091611fc528956d144a234460290a727661b3439f874ea45b03cc7ea54c1918e3ff493788c90416065ca7d91acaebb4ef4464820b032e584a9becaf5236e2b445759281239a) (ReplayFast.packedGroup 6 0x230c46e88d50f92178446288c91f5a40547a196a311963f0ca20931111862354a26846b117a042c4618fc311922354462944111964c449828f432d463eb480a944d08ea237410792372de25c8468b8a2501a603545ab8bb7232e464c5618d2715ea3c7c528973aa89b083c46191a12961510678b88c9118a51044638197118623547d69015289a236c3d090f0a89b23144649441118e065c7d690151e865a8c46188d511ba51343e48d9e9c2b2324463819711865afcbaa8f8e9b3f48147ce82351df95d561059754a89b23144649441118e065c7d683971e8637d480a96a3240a230c46a88dd1f86232c45f950904160354a268f8f21d2367c3e48f1f292611ac23a88bd11a2010470a91011e26413438c88d30492445c04e91451aaa0b846e882b32085385646e87c9118e232410590e9240a499486f91ad1c2a0b8405980b511be439479f951f2ae1524e46192fb292652baa20cf17117e230ca2088db11aa1e8490290f1266e4054901930f0c465bf4462944111b6237446488c311aa1e848789205261250a480a9203228e301478d819716ae4264a9d94791d32502479588df0342349c68a8fc31f2246e49bc941315ea1f248cb919315862cfc5db8f8b144a32d452894f519f23d9aa20c8bf240a51047cd539991be0d141e1918f1d920fcca905179aefa4de2a20c8c3288211ac45e88dd118a45e411a95db240a23549cc901520c25404b5195532dfa1704ae386670cd2388ca0e9244a733237446282352bb6235479e8efca88323744629179046a576c461920511aa510471996a320c2405479e5441918a5104830901511ba45e411a95db1186235479e9398ad2f438cb4b95d89e7b23748928f1f0a8e413438c8f3d11794e6611a8efd118551068bc8235118623544648fc32d465acc92992f12d46237411a95db1df94bc63d288d1118a40548148fad1b8e0b8c0d08ec5225a3b8473a91709dfb3c7c77e51799186481446a88c5119223748bc8f4320c2067c1ca92f1201e1f24961925d11a21b4c1a288d31d9251047738fdb273222f403095750a924bea978d2f122f223144649061072e0e5480a8f43033e068446188d511ba551c4698e7b08d6562273dc8d511ba551c46988c311923f0cb11912d2c4257dc36a84e3203a1d4c73d88df25ae1f2478991dd1d163e9c99091d5074a0e9c45e8ec900c23824abd4e7bad2e506c73d84c1117a3e5c0309750a5e3231446e88c911aa230c8bc901b1196083cb7897211a2e237ca428f4303da2b7411395db03de418480a8b57176e465c8c98ac31a4e3f0c7c88b3f25e211ac23a88bd180a3a9c5128cb51e3e2e048db8aeb2df62d3c835908122aa23249f9937b1e063dcc55a8acd15ce3e145a5901920ea4b4c5fe8c1123ce41f49458f5f14a243d4ba2805f15e94bc646288c922f2418480a88cb11ba089caed820f1e8607bcb7892d92036481446a8fc311be230c78f92f1209a41a490e85491f7a20ec77c51799186481446a88c5119223747e196a322f2403c6f687c925f64c3c90f92c324ba47e42af8569117a2344afb86d32a6201041a288d31d9201841248ee71c1a410c765961d1e4e02d4b6581a1037252946e78dcb2b2e5464708561da40a235446288dd22f2403c3e488c32d464b0c6028bb717022cfc8f38ac3232646dc86b8af5227e2d3c93b928b1bda232490f88bd2a6223441a28ec92c3a2bac9408b4b252a42048aa8f5f1196497436988d300c20924afb8cb525f601048fc904319f2465c6938fc31f22082c10796f1044e2d5c46f972124e2521468b94d91b9e391c5fd95971822405451297451e3e29428bcc8c3118a45e408988bd08d63a42a76c20f2de2528ca7688deae773f0c7c88b3f11be5cec75351799196230c90288d5118a232446e8fc322f23c9c06a80d32a8e234c748846b08ea22f4468953100820184124974d0f924b946a995f7249e1d343d0857d209a1c7497380a1228a5cdcbc182e12a3638ba6a9c8d111a623246e29031228a354c9af81a11d8a529497491ff1bbe36749ae535fad964d7c7648d9d1ac246a2748c8d511ba5a8c4619205296252bc89696230f7215942b384d90dae1b3447181691d2a3a447e995c6a2f32edc5c08b3f23ce2b0c4619193236e23249f9937b232e28947818f73156a2b3457696fb169e49dc94596a31196481446a88c51a4e23747e18f910416083cb78822716ae237caed906b290a4b0c8408c0522aa3d7cb908d171d4e45e423588bd02162bd4b5692812bee2d2c92790190f2e41d4b2592d315ce2ff49c18c11168e4a6495792a91fea2fe4a61947f24e1530e65a974aae435c8446f56adad46230c90288d5118a232446e8fc3041e5bc411388df22f211ac23a88bd2d5a49c47cb9721a59e5a5ab56c0612a8e234a938c8dd0f9223146b490f501923c7c856901511a63eb40d094a4a2f32374896962120d2138c80e4d69918a02840f79145072e5b7a834c8df11ba52c4b5987d3243a528c8c390b89ec704cc7c7c8c7289a3cca82cc8db118a3f0c46592372622552cb414eef91ba42ac831900aa7774eec465546191be237489684c722e23f64b338fcf105a40549855625918a040488b81ef1e854e6e9cd912d11a211acb225553910a1c64469871d209a45b4aa99624a8f3230c7ed94789b67230c9cd84750c524be2991cb81236e)) (q (ReplayFast.packedGroup 6 0x3dc48808f0b1e2e235446e87c91ee2405483096a30b823c4446288c911aa4bc446e91010f923dc480a906128ea42ac4699633117a385489088db102259c4ac95121918a42a480a93610342597446f900f1f8642e442783a7294a4b9c05091452b1a3b7446891210e16454a7b8c8bf25e23854807910111aa231446e87c9224a3c7c8548d5d209a1c2c38a912111a546f64699171237a59128b7c3a722dd4166462910111ba23548928f951aba4134385871511a644868b8912d25aa24d445e810122da08d499d52f1a202235446292f111b61e7c46888bf22423c2c46a92f111b61e4c3c388bf0f3e23448908849282638545628f1715ea231446491011196234445f9121202a58cc45e88db11ba20448cb8c051a2a23543e48bb71a4e3f0c7c88b3f1dae4164831936b031e040ca3a8b572a9633e49138a511e4e034c5128cb52e763dc4a278f6726f246e4a8787530e1647368b891bca243231446e88d522021f2480088d32c8a24d4bac52f19e2e4bc29f9d54711a54bc646288c911aa4404465900f1f863b5c97893f301fa538c890971f031247340339015034207bc0f695671f2a0dc49738ec9209a529414c8fa30e994fce97888c9118a440445f91971dae237446a87c9176e3854562900f27e64dec5c08d271f863e4459f91e715ea289465a8f031ee63ddc89f8b4f24ee4a2ca8f901521723a74427936126d6418468b81a116ae551c081906b1862592c913908115d62ad48aa9281159a2d2c5739019270641d45a392d3255e2ff4954928d1fea2fe46098fe9074a513c67c8ec9293a309c93c947514a235cc83d91eb25564a8477591cb181e5c4c7b3937926e246e469594852f193fa65db8b81167e23249f9937b232e28947818f732202489c55a8acd15ce4e0c5a392af25523fd47bb913f169e41ac840915523ce49dc9458aeb25022d2c80c907525a62ff494688d511ba3f0caa38d171b8e32d46938f9111be521475396991d8a563476e8c031fd1547e97888c5220222fc46e88d50f92547c3cf88d12c8a24d4bac551f9c2a3e545288cb5144a2bd497888c9118a440445f91971dae237446a87c9176e349c7e18f91167e345ca8f8cf922e646e49bc95471f1e22f4b2294ef245a04044688c03072a0e5c5ab8f430f2a513c0d0964b1ece431c99f4f8f926a5d628b9c8c511ba235488087c922e6591446886d5221222b43a75173926a5d62a8fcd171c2a3e545288cb5144a2bd497888c9118a440445f919711ba23543e48bb71a4e3f0c7c88b3f11be5214a8f8ea722e622f4b2294ef245a2344601839516ae1e54b25933ea2e7237446a87c9126a5d628abcfc31f223a9c65a88c5176e2b1459f846d2d6e3014b9d810322ae4cfaa5bc8c522023f0c46e88c911aa1f24a5b901529de371c83088bd22e65a8c2e054b7918a44047e188c9213a3c9c46f88bf11ba23543e48f952cce52dc7c78d6902023b7c8ea88bca5e32374469954711a95d66bac88be9c2b235446e87c91e2e232488088d51c2a234c46287a511a2591445f85851f861e8446d900f25e25d6646e84c72b161c2cbac8f129c2b2354aa388dc9f1f3d0c0f794b6a88354848cc51019186235446288c911ba440446d87a12882231c0cb88db118a43c478b8f1aa883232446e94412202230c46a88db0f423e3c2f4970f9e2e5c3c3484f8f9f86232c91b9311041e231c79488dea203440445f4df5a01e1e849a251019e2e232446a88c31f862314a209101118e48dc2f49755032e237480d8fad2d4637d480a83971f1e38546c494931f3a11ac23a87c91dfa449445e88d12cfa43742e48d5d01aa034c826926521be46b446982e1013a55c4b6d51019e2e230c880846b117a513446a8d9f0bd2510446288dd0f9223247e195311f5a4184a8092d9032e5a8c9b785c10b92199c3348e23248a598e366874d220e1c2c38a857d2a86598aa98cfc3289a231446488c3220211ac45e953108ea234446a8d9f11ba1f241ca8397202a17a446e965d224a3c7c46f93991aba59f482688d3222e451417083a72d2d440646a88c31b3e17a446e87c911923f0c880901520c25a8c9288e3324a64bc2880c8d511ba449438587152b15513646a88c31b3e44c4b7e53e3a9ba4f8a6cfcf17118623542f088c51186237446a8d9f289a483caa388d2a89b231446e88c911aa230c46594411f864c4410792372de25c843e4944d202a4184b519100a89b232446e88d50f92513410788df118623748d095ea9b3f2edc5c08fc3118a2324a20923716ae2cfc56188c3232646dc9f9937b232e232c5128f031ee62ad45668aed2df62d3c835908122aa479c83e928b2622367c0f68add15ce3e145a5901920ea4b4c5fe928d11ba235410796f12e42345c46f9485196a1f246938f9115ea4e0c5a392af25523fd45fc8c131fb2418480a8f1f14a235cc83d91eb25564a84b2d8ea69fb32edc5c08fc3118a2324a20923716ae2cfc56188c323264fcc9bd9197119628947818f73156a2b349888d9f03da2b745738af527062d1c95792a91fea46dc57696fb169e41ac840915523ce41f49458f851696406483a92d317fa4a340cf92d90342237446a820f2de25c8468b88df0f92349c7c896a3037244042358475117a234460281132b2e3f3c8e18fd92a8e3b744698c3129c23a9a880c8c325f6513480792f09b3f) (ReplayFast.packedGroup 6 0x2b0c4618d271f864054b8483972cfa521c78f900b0e2a5e4446f8a5122d63da484697351e063ddc7b78aeb159a4a045738b4b270640645a3928f255e455494892d317fa4a3478b88c711be0ea47c891b9118a0e545ac8b3f2036579ca0594411fea33e49618d1711a230148bc5787aa96237490288c51d12231c4618fc32d4647cc2e4947f0b3a5e1c46a92c329ba2344ad5930f24ba460c78e88bd2bee4afc46980832a7e044c1248fad25923efc8b0880f209a565c7069690a5934b24b8d4eb591ba17242ce91f3118656ac23592cd1fae4bf446895971d5a4b249de8e9d1f7d5e1e46e88c7202a5c241cb81bf037259f4a438f1f209a5e1c46f550daa96543446f8f171d695cf661888d319f232d47c88d172b2e5894215977d2e793a2674488c30bc22352744d54b1d1219743484e8991ba3a243e488d49d13230c46288dd1d1255d445e95011f025c22abad54b1e1a5d7645f84c72eb93a2674495751e2e4182abace892a96237478688c3118a22fc80a970920161c5446991712eba22f4030957522595d7645f846b2b153a26aa588dd1e1a230c46588c51f863a2445f931124125a8c2e091f30b92166c2c9859d2eba22f404180fb022658147d692d903b22354a6e94b12ca611c423a85691fb6234492791831e3a1b348c684d923863f3cacb972127ca203c93487e71e3e1fb49c890f6ac0b22f446e85c90b3a166c8f985c11e1a230c90490152e123f0478f947720161c54b02864b11a645c44688249265e3f6c46a94dd29624c642388f4f272643da744c8dd2bb6230c74494352a863c5c83053e3a7c6230aaa1c8dd118a5c247c088c49d1350d445f954b1e1a230c744957d22b222f42e4859d2eb93a26aa588dd1e1a2314b84871522e2405480588d311863a242a388bd00c255d48fa4e8991ba405480588d31f8221a4461947f2aea52c446a5655a09a5952a1ac8bf2d46231446188dd1f8650d486b80f7021a042c80788d5117a522c23594b11dce3b24744954326160e94b1f4e89ae121c2c38a958aa86b230cb5188c51196552c46e8fc31e1a51fc2e091f30b92388c2c9859d2eba22f404180fb0226235496194dd2962234492e8f1d230650d402086cd11a64634ba6824909b219d49728e891f5a35fc6c782271da6413438e874b225e4b9a769c8dd22c2533c8ee864d11be3b4c9348ef09b1f23147d692d911ba3f0c79394d51b1e0764993891f2a3a4e8c8e14e89ae123f043a5864d1da5363e46288cb1f5a4b6446e8fc31e4e535490481d9264e54749858fcf1b1e470c40e9170aa3b203c7ed951caebb230c46e846b2b564bf47ed8e9d264e1c54ac54d4f918a020c88b81ff1f59589646f94eb1d4d40be10788df118a40bc8a996d72202234c82688bd010658928c0d0bd10be46027b1d2d5207d440636a8dd30e9d552e46a88dd0f92552c463910111aa23747b18d4f1e2e45fe46d88c51192065c9b5917722fe3c6cb5190a92cfa43c42f187932eb9353e7b188c522022324aa588c7245a22f446a8f17118a231c464819711ba3b5c9b5917f202a0e54854967d0bc651dc8d6924702c255027b1d1012a96231c46488dd1f86232c91b820b1ec63c5c46d88c5118e065c8bb8f1b0266353a7b1cf17118e2324465820b1f86231491b819726d645dc1ca83971ec5552e45f88d52a96178c464910111aa2374aa592050f923a2480a8f711f86232cb199311117a5bc410788df1e524c8c49a9460a6470d44b7f88d108da588aaa5c8d511ba1f247449101118a3c2c46a954b1d1240548808f712645459e46986d30e32459c3ac53238d2219a43339633117a3cac78b9633117a4184b5185c108fe121488388e29e571374231912caa973a247b891011192349c46e8fc31f22232c5db954b11b634547959337101e237c8dc8833041e4de4a099311196a062467c8e4d15ea301478b8811101e405446288c9167e3b5c831936b020604fca3a8b57244e513c5628a5126463d9aaa5c8dd11aa44047b8954711a623144648e892a963c2c9b0554b902223148c18e4d11a25d348de8f171022212c4659015118a3f0c76b90631e364dac08181a12a961d4c96792d72a1e49a49ac916f26414b3e46f88ab259d4d8674490151f8644046fe88cb119258cc45e936126225bc4107893528c14d865128e89202a237446a954711a6465c78b88c91f8644044628dfd1b8e23547b888dd1196497436a88d12e9a45140c7930b1a2e2bd45db8d2720c24dac9b096a3027e04cca3a8b5703422b14a5b8aab14a25634a5280d3044e4b9cb9d8f11074a0fd42e3934924d93a2646a8e890bc63a2488088c51ee243c446a88dd0f9244946fe90a91aba1c2c38a88d322e24e6c82c4e89a20223147b890f1232e23544648d2711ba3f0c46587c92a8e234c7449205260a48dc98880d501a62d5cb78820f144a237ca42966726a61b54b7f88d12c8a5d642358f6d15ea3c7c52891572d2a345a9a9c74d0e9e1c549a987391d8e228ca184e89a2023dc487888c511ba23543e48dfd2a8e234c744870b0e2a46f48b888d127361b5492e924a9d131d3488088c511ba2354aa388d30daa2344b2287c9126a5d627b8cf71117d46f6385871923795b7638c901d2dba234a7b8c8c51ee2481446a87ff2202160c807924bac464b5499d89352495459e45f91671d1247327b8c8bf118a))) (q (q (ReplayFast.packedGroup 6 0x52e446588bf11ba590c785871911a61c2c38a91712736019c38e904d1f865c7c9048f8d031203f4069954b267a078c6d38f172c5a3d0cab492e703e635f4ad18f492082089411188d51bba3b141d390e31b865d7cb234ddd9f865434b8f954b118a232c07e8f171e8607cc0c4962d2412378c6ee9647918a0e5480a8fc32c8e4d5c2cf956706e23b249ef931e9e172314a868f0b264d590ea869643202a58cc45e954b1e1a492a9bbcb3f118a03cc08181332efa2aac9538ff4a49739d4991c8bf126a562ab21c8db2c864c8c9254db98072424a797d2dd1cee4752991c8cb2a96521c46f8fc3118a5434988820f241223747df9607117e3c34993871522e2402c46988691e3e461480783512dfe2354b11932325aa22f40808f2f1e2e0184462810125aa234482694ef222e0e5cab48db92b464cbc9ab86b128b216bc98c5185918a543445f88dd0e2a45c48c2524bac86236c80588d324964c9ab16c8c501e63d0c6c9933ca49754346fe88dd117e552c786871522e223148c2d39b237a23548c2924aaa9333e44698fc3118a5c6c88488d1180a5914bbe92471fea193caa456439196543446d92051a4e345c7e18f912a96521c8dc937911ba402c61888d311be4c9c38a8f1f1f7e22fc462964307523f2c1ca91bd1e2e2344aae971b2211590ea869205144a22fc8cb8f6914a25cd4aa588dd0e2a21a44628b57237a2344b21962d156a3c5caa588dd1e1a1c5445f9171225a24d445e950d23ee481446294ef072a0e5c8468bb7167e552ca4b8af51e1e2d3c83588cb2972289445f91971ed22944b9a8f0115d64a045a59019251e45548f39293251633e446a88dd1e1a1c548b8904d196a034c06a88c52a1a4e6c89691bd158a4b5449a88d118062b3445e96431ebe040488b947b1e8640fc0ff8f6723562dfc9bb54b9919654347e188c5260a552c81e92051e4e52e478b88dd2bb639344688f0d11aa482477788d32c8a38d4923859d1c5a460ca0688bf11be085c46394d5101e204495f9648a9733c5ca868fc311964c1490288dd2bb6236c6fe954b207a3c9c855901528ee22fca6a88c6a15748144628fc31f5a41846e396a328ea42aca3f94b911a5535646e8f0d24123efc99394771e3e402c826871529aa234c86491710b8a556c3259775265d5436a8688db118650a446e88c5117e3c5c90788d50bd21e84984520f9186543446d94291e2e2374aa585df11aa1e843e490f120ca203cb519656a85350a4461950d11b623543d088c511ba400478b88bf266e43c4469920f225a588473f901d2a66237c74493bb118e18a497c53bb91963f0c10b93109d1348149845429917e230c46a85e12a9623743e4950d11b61e84462942921e222f480a880f0106595cb519060a6d3481446e88db21e23efc7548fe52e815436461950d11aa17a49b488c52a96230c74488c72a1a23549dd959f2dc6540445e8fc3117e5794468959727fa4f2aacfc5e90752567c46f53bbadc64eeca8688c31d1223542f488dd2a96231c7e187c922b217248f9859b0b261674a6e979911be085c45f936f24a219848839244adc72374aed88c52a963a24463950d11aa5b8c46e90151aba234c0338397072a230c2f48fc31f8259f4b8492cb209a1c7445f920f2bca5afc4688f17118e4b2c43193dcadc74054a8688c31d1223542f488dd2a96231c7e187c92dc651dca43967d10d2237c1d486910c8617242a4853929ba43ac8c153bbaa1a230c74488d50bd2231c9dd94f126d2231488a88dd2a963f0c11a95db2402458478b94a8a4034b0c46888632402237cae091990752234ca82971aa9e3543446188d50bd253c49b44fb78fba460a7e5d59726163f2c46854f19d12543446a88dd0f924eec46185e92a9623144638fc3045608d48ac95c70b8247cc2ce94dd29e2535404188bd2b5622faa78c8dd0f924c9c8b094cf29e2477446f880f075243ac8cc53bbaa1a230c74488d50bd2237480a8d5d11a64eecaed8067118a2374aa58fc31f8259f4b84886326d2231c46f83a90e3a41341cb822b046a433c8648fb703765e129ddd01511ba552c3e494871e3e59f49dd88c711be0ea480a9125209a23743e48d5d11a623141cb8fc3045608d48678f3d2caa51fc0dd978525e5543646e95db2a19406e4628db503365b7abc3c715042e48248605783a6f63da451b8a35014a5642a86d50d117d55265bf92a8a37f1c7482688c51f5a4b9cad19450af2f23147d692e703365e5aab5ca372ad61904b155201a40a218c90054f1a40a533c900c8df07524b0cacb88d0aa1b232c74488c711ba3f0ca86960726223a24463821711be2314461954b11ba3deca3b94cf1f8248048ac88d31e2e53c42f088d4a9e3597c82688c511863f0c7d692e703ae528485c95a325f65d34a7856bf8e2a231c46181b92d7e413c8df912caa1b232ca8692051d12231c461816b02d2552411392c91e2e4182964d54b11ba4b0c46888c51f864054b848395072e3f04b3e94871e3e413478b93dd918e237c1d490cf118a4f747a192e725925104abb918f2f05552646288cb2a9623747e18f2725963f048b0906122923edc0439548aa1b481446288cb1d12231c461954b1f862bd4a8682272f0e406c8ac957d22923ad445e501b996a28945db8b3f2a96525c7878b4f23ce3a245ac906b25264a2c46e88c5118e) (ReplayFast.packedGroup 6 0x231c7e1901507220e74931914321963aa43c988d10bc644dca038ffd21521a4446f92091f6a5b34a4d9140ad9b1e844699645248e5b348395265918a5d0c7e192651d8a06e4b585549a06644d40dc83e32ae53efe89a8e091f694c7699a8fcf2a42460a9b4c8bf126a44b2aa5d54b26d2178c46a554baa964c747df954926d23c34a4388c52a1a58cc45e93b50d22198432f92672d4603f4a6685c90b82167424288e311aa472e7169106a76b22fc9da84632259499ea438f1720c14b462e4859d25a2499c40793bc9f7f3efc46a4eeb9dd6472a7dfc7c911b9521e98e948707a2403c80a90f0a90f4da4a4385e311a9521e46e94870f922352a43d4871f7e552c80a900b2bb64c74a8688c511aa3e7480a9327209a552406a80d3237a231c86590f11d5223443d0879321fa5b3a6b3cd6725cd521e46e94870f922352a43cfbf202a3e6caa5948711be4da47e190112b02231a71bc5c10b8a3a7c7fe4fbf91ba3efc3e488d49da312147684fbf9f36552c9b490151f7e4c9c8268f1f2016234ca868e371189576eaed93690bc62352aedcf9b11ba576c80a954b290e237c4629709209a23749b4967d1f823c3498e95492016234cbb183c7072e0e54a868fc31aba08bcac086911f6a190c92f88d12c8a491c07e80671e2e5adc964929d27bd5d8e46e97630f922352bb1c8c52a9654349b490152016234c90297091f823c7c8268f9b1c6f48140c4823522da22f492386430d214c7698e88dd0f92235298ed369263a178c46a531da63a3e72933c8d125a2499c71b52d191a21e24968558ba48e22f2b5bc8bf045e0624b5b958b118e0ea4bb1908b23e94c769b488db2a964c747e1950d1e0e4c2caf7969d0d214c7680a8f1f11b623141cb954b11ba5c247e19369290e237c98e88d3209a59f48fb950d1aba08bc85588c70752433c46a85e31bfa3c8c6e195772c8622f49b780671e2e4b9a9b7c8c51f824dbc92356438106445a9b7cfc30c864dba855d3692a96197434885e311a935769b48fc3048644c434885e311a947de46e93692a1a236c11a91f71aba3c5c8554d5daa1a235446d9369046a062490288c52a964054b848fc11aba3c7c82688d322da22f492386430d214da646e93690f9223529b4d50d26d2590c78b94e2ac873f0c462950d11964da40c493112c8657b480a93272a9251dc8de88c6a6d3552caf69549119622fca8688dd1f863c349b49633117a4c8c463903726224eec91b920928ee4b2c46f880f22c2374ca6f5037aa9657b446e950d26d258cc45e9643240a491c71a88d50b3a38b481b91829f0f5d2c7c35369aa962374b218d152bda55244658cb5118a54345db8d271f863e4459f9015264e521c8058fbf11be46e4469886926f246f446392cb277648149b488d519f2393446896451c5a497499a91831f9e3abc77151bda02a22fc46e91bd11a2432c46a5643aa1a590cb8f8f1729c55c7ea8688cb2c863f0cb8f88c52bda237480a970907a21c2c38c88d328ee4612b21d54b2bda5524465950d11ba3f0cb2196331e1a22f499188c729724c44b03923727764824a3b884b218152e646594b92bda552caa488dd1e1a2314a8696432c6622f499188c7299e1c64469904d1f86481411391f7248e38d446a8e4d0b3a2344716974d24ba460cafb940d11be0ea41f082e120363b146ec94d1101e43ac84d8ddaa9a3234c46e8fbf23ba43aca6885572a25533e465950d2c8658cc45e954b11ba3c34af695491f864c9ca679161101e213c46f91dd2646231cb0392cb075248147da88d51f6e5552aa4c8dd0e2a20449935643aa96237478688cb2bda2314a868fc3202a0e54b8483c707a23f04b3e900b290e21a446988df230a51dcb038fb5240a235472688d12c8a38b48c192691e2e55728c2c8dd0e2a57b445f950d118a231c8de918511a2481472655ed91ba57b43e488d4abdb5434af696431e2e538ab21d5ed1f86552ca8688cb2c86231cb8f821711be4054a4355ed91ba58dc46e9643118e236c46588bf118a54347e195ed2622581c91b93bb22c23f0446f9633117a5524b7f8dd30e9d55269858fcf2f0d57b6aa588dd1e1a2edc59f8af5292e3c3c5a791e72c862d6483592932516543446394051a2e236c65a8a25117e23146938fc31f2248148fb95ed0e3a1c6438a8a5111a630c47558f692e6a2ad47808aeb25022d2c80c928f22aa5524b19930b1b8e22f47e783a9075e406c92388df1d4e55aca428f031ae62b3c5739383168e4abc94892d317fa4a349b580871d8a5a647fa940b254e449c899536b95ea2d644638b3f118a41849b5926d2816527483f5549976e590c5ac8b3f15ea552ca4b8f0f169e41ac46e88c51f86543446588c711b647dcaf6871d14a252e451288bf1e1a1c547558f692e6a501455a8f0115d64a045a59019251e455438c8227240a479c949928b1a2e32d46938f91202a0e541cb8fc1290e45ac46f91b91e0642341d493791ae62b3c5739383168e4abc94892d317fa4a34aa48119287157b646d9709299e57b4985564391ba590c3e488d4ac875434b218f0b1e2e538a785d64311ba236c785871911a61c2c38e904d11963f0ca86971f24123e340c488c501fa22fcaa5939b201e0d44b7f8dfd11aa23443a7902f1e5e22f404191172ad2568c2d993569e5f22fcb5b8f2ea737231446d90152a1a)) (q (ReplayFast.packedGroup 6 0x30c498e83ef07da5774762958324da3c246bc94e727e23dcc7ae8f5917f62ad49448c11159a5dfa889c8cb118a3f0c79391132aa1562e46886d51ba61d3a70cd3d32a96100469488c5072234541fe839f073a40547da8bb71196231ca028b591f862354a4b8e1915ea562caae956d2d1a234460295a5229a4f9cb2288d30f965082ad2cac5144a3f0c7c88b3f03ee085c1138ea72b4a074c0f08f43141e02eca4753e7a02a2314aa583911f6a232c46393d311aa525caae956d11a20e741fe8e191f8635c48a693e71c6a4c769e9954b080234a47e18f91118a0e4468a8fb511962354463914d176e2d6459f9405202a5a34562956d180a2344a33839f144a5e0c1ce931d1862234c57a9497236e2bac9408b4b20322dfc83a92d31e1e2d3c8f3906b25264a2c94791551ebe23543de87c522224ebc76d96251fea502c5668ab52af25cd29f3c8c5073e0e7446383e507c61094210913b27ce3cccbbd8199233a3b249e48dd125755576462954b073e231c5129783196a22fc7da93d3202a0e441ce83fd1196235470c8af519f210046948d15176e50147e18f91167e237c8dc93bb07ce0f9410b83e326f248145bf95dd22765decaae8f43233a3b240cd8edf0772431c9f38dc91b9a3744ad78df724d254d4a27914111a230147b388d32c8a4d1c0a3803d096a5934263977314a25cd47ba577b80fe06ecbbd558591a21e7c36a9153266a1d3c73c8e8123a9562e462954b118e3ed446593d311aa40541c8839d07fa38647e18f272b963ea488988df1c9a5a34468958b2b09386646a88cb1f8640f4a1f818926224eec46f956d11a256947ea81d31c323d0c05c8172a7a73ed446588c5118e552c7e193d31192542491b81970416437c8be80b101423d0c7d68133073e5dee9e68ec4a7a74f4c462977b01fa040445e810301e65a8c7da88cb118e22fcaa58fc311aa436c811841b226e4004469836d1d923b9497988632dbe48241059787101e204444494c11c72506abc3c20b10c6225c385978710564752b6fc8d5119645342e093bd1f661e4c22a9318a5e73b2477288d511963f0c46f93bb042e481494193bd0f26460a968c8c501fa235408088bd2d463ed4463954b1f864c14ae58fa92aa204ec09e947f11be51d47268fb11c6a4b449de81b725e63ecc46987932632493c12595f725d237146f096dea7a72314aa58391202a23549e987a121e14f4e462954b073e231c7da88cb1f865decb5180fd020222f40df88d5117e0e4486d91372aa2289406980d519f2345480a8bb7167e2bd45ac810301e650147c88ac527a6085c1058213044e237c7b2956d11a230148b58d291d4e472c2f285dd278a22f43c993191fda44a434f88d318625e4493951cb917e2314aa58391202a3ed446388d52ada30144688bb716b25014512839f118a03f457a8101117a5a8c59f94cd0b821724a3a84850b26167452891cb276545aea4b8f0f169e41aca028ac5236e2bac9408b4b20324a3c8aa8b7f20ea4b4c5fe8c11278e5214bc18cb52a8e3d144698c310e3a1c54528916b2f225cd478190a7156a35cc7b38acd20f64acca0591eb23663fd49558ef717f24a846068c2924f25964a4e91ab29ce4f246dc53d39f6a2314bbd80fd11963f0caa596a311aa0e4486d913703724054988914d02663ccc7e793350f0e1e4c9de5551aaa23ea42e0577baef63c5c830577baef62352bb4d55f2c6e44d2bbdc8c52a96498c3d0977aa53b45043e9848d275e171a941c8df25065482bbdd54b1f8623144638fb507224054465977b240a45349dd88df2ada2344ad281d31e2e3d0abbdd54b21b63f0c46288c71f6a44dc1ce8e4d11a25deca10929d2b16561646288bd2c8a5614bb488d2ab170e4480a9467248e16747fe8e2d275e170422a9318a53b232c7e181891faa0dbc94e900122695086462954b07224054a338e4d11a23ed446588c71f864c440c4931d117a5914041922d11a63d0c36993ef22824b647769420a63b519c923859d1ffa38b49d785c108aa4c62bbdd54b21b63f0c46291371c9a23441ce8391202a3ed446588c711be4eec10b81892ef6046489d931d1dce38b445e96450106234c7a1914103b65482bbdd77b0f0e1e4c8158ffd007a562abbdc8c7263a4cd40cc977aab0b56144624e3591aa1b4c3e591411c6a4f4ab14c3732c515616041803d1e86074c81f4fb5918e552c4628fb52b0a23241f783ed2d9a03cc08195412262082c9aa5541918e44ec46281972a823ccc9e69143202a5b82b66c8c71e2e45daac2c8d5118a3f0caa588bf1f6a5614b6680fd020222f408196a3118e178c8548f51279e1a4446f88d30cc24ea4a63926d227617242e083b720e2167424291cb2b7e118c27091f4ad9b10041fe83ff11aa178c8548f510d22237c9049548ab0b561478b9060ab0b3ed4462954b11aa0e4480a914324c60e7c1ce90cb11a2178c3d088c721521a449d393a922763f5481592d50456231cac293e69f6b235446288c72a963f0c86d8fb50206178cb6688c9032e5d548bf841b24b6383a8bfc8c7118a178c4649755032e3f0caa5913702060e441cf81bf22fe383c89a56cd81fa44dc2f18101117a040c07996a3280e3e6c34885c911be48242ce8e2d24c6106cae9926d23060edca904fb5918e3ed44648f1722ed3ed67da8f1720c13ed6aa590db118a) (q (ReplayFast.packedGroup 6 0x22fc462954b1f86231c5ac94051f6a232c5db93d32a922324a849237032e48b41f383ef07da53ec10580d501a648140c488bd11be40541c8839d073e10046b88a2511aa2bd468a968d28ce55b489d95dd1a525a8c5628f31279a5cec7e78ec514a24cd476c917509161e4c85d926f0ff6171aaa4d5492a963864b1988bd27a63ed445f88d52ae61b4ca6088df1ba64fbaa60c8c5118e58cc45e80fd091a23543e596a311964eec1f1920524da3bb42e38ee5298155ce46a88bf2a96436c46288c71c3258cc9e98fb51196234cab9821711be5b7c9688a251f661784bc1808724b6508c12281d503a6283c7b494e71c16385c975827904ee424abc1c8c511aa3ed4465954b1f86231c45f8e192c66234ca639573042e482486d93d329f63eecbc18ee71c160fac7a993fb1e2e3eb29fdc8df117a4b640cd93331d8a165476f93d127f612d49c65783918e2894bc18e1929ce3c5c7d654e798623ed45db954b27a6232c4628e1929f62dfc5ac8b3f2a9203f4a4b8af51e1e2d3c835908122aa231ca0288d51f66178456291b715d64a045a5901920ea4b4c5fe88bf2c663f0c46994c72ae6085c46f96df24da4fc45fb8c13042a4b4498280d50426040c89d80f32792424c01c94e7184e49e477291e720fa4a2c9468a25196a4f1ca428f911eca33e445e92d903aa075c507956f156a2b34a058ff51d0e2fcc7b38c0f18464a9478c8cbb1c2634a475392751a2a3bdc1f0964104f632dc602976a9c27085c46f92091c265e1a7d9cfb51196552c7e188c5118e289445f8e192c66552407e88d511a6531cab9821711be5b7c61890db176e4f4ca7d8b7f16b22cfca4b8af51e1e2d3c835908122aa040c07991e720fa4a2c45e94051f223934a3a8c0514a23d7c7d98edd010e496ca6581d51a2a283c7b4956f156a3c0457592811696406483a92d32b3a502c7fa962527b234a2acecf692ade2ad45668acf158a35cc3d08f032b3a5dc27d9cf17117e23144638fb52a963864b19954901fa3f0c46a88d3119655cc10b88df2dbe482486d80f3117a4f4c7dd8fb32066382c9e494ea9f673f0c46a94c71f623eccaad91bf1e8953ae46288c7117e552c70c9633117a55cc7d681d325a2075450781d703363ed45db93d3119653ec5bf8b59167e552407e8af5292e3f0c46a88d3298e51d45289305144a5e0cb9a9405156a3c0457592811696406483a92d31c9a301406a821711be5b7ca428213042a30c486d8f0f169e41ac8409155020603cc93693d91a5253ac56287a1028246643f192bb2716493c1f095f704de46a29c5c8d50f422dfc59f94971e1e2d3c835908122aa479c83e928b1ebe237c7e18f911a2a58947fa90f12816567473a8acf2ee24e2a9ecc21711be3eccbc352d1917e23144638fb52a963864b1995492d4603f47e188d511a6531c4659573042e237cb6f948521b62edc9e994fb16fe2d6459f949715ea3c3c5a7906b2102455408180f3117a50149028227027a04fc726947525a255445628c0514a24f646949033010e46dc7058a2515d649b49408b4b203241d496994eaadbf235445e88d10daa374c3a75573918a552c7e1954901fa386446a88d3298e436c7da8bb727a6232ca7d8b7f16b22cfca4b8af51e1e2d3c835908122aa040c07988c72c6622f4a0293111e4e45340c3818f027604cc09e813f01a639345628a2511a230148db8aeb25022d2c80c907525a651d4528957311be5214b6f8d292066382c936937d1f5a496c03f94eaa6fb237ca428a5116fe2cfc57a91b715d64a045a5901920ea4b4c7878b4f20d642048aa91e720fa4a2c6028f5f11a230c446988d52a96436c4628fc31f2206dc0cd94eb1dba0914a6591a91a2a57dc753874f26fa53cc7f154eb98622ff460893f117ee3034614927911aa237c9e38fc31f223d9459f91e716fe41f49458f5f196a234c67c97832e6a2ad4566940b1fea2fccb1294eb181234547b38c25075e0f8493a92a505c23bdc78c8ec519765194bc5557391a2234c46383e507c649b4ab983b7036e066c83896ab1d8a508c12291a92bee09c48b18389257546a646888d3206246a402c8d6725d15aae46882632d555b7e98892051f625b7c923859d275d552670c8f1720c138665ac8b3f118a386407e949715ea3c3c5a7906b117e231c7da8101117a5a8caa58391037e03cc9e984011a5234541ff83fd073e0e7480a8bb7119650147e18f9111aa444c5128cb52a9248240fb821716fe237c75390812d1a55b48aa958b158a30148db8aeb25022d2c80c907525a62ff46088eff0da61f2cb758e930e121c4c73791cb14a23aac2f28f829dff2dfca4b91b715d64a045a5901920ea4b4c7878b4f23ce41ac949928b210245547af978311a630c4a758ff528162b3455a97351ee62944a7f80bd1e063bfcac894f31bbe4bbc85d554991aa231470c80fd020222f40dc93d32a960ffc1fe8401072240547da88cb1f864c448a695490266237c79994671f9e4cd43c98ffd209e1f2c94e504f917e4054462954b0722231c7da8e19020222f407e96a3037e232c46a91131f864f4c20083fd07fe552446f956d180a2edc59f949715ea3c3c5a791e716b241ac949928b280a4c4409f8ac5236e2bac9408b4b20324a3c8aa8f5f073e06e409993cd1d06413cac28d291f2234547538187144a5e0c06980d511a6) (ReplayFast.packedGroup 6 0x36bc45f90db2e865834a668e4d1f0a232492f83e711be3ed44168fbb2c6622f4ab48f2b09b25b7433e92370e9e4fbc8b286d70d9a1fd49f588e310ba11fc75185c71c4a24d497a5237aa9636bc45f8f851192497c1f388df2c66374c45e56dd91be20b46e98ffeae873f0caa58daf21b65334ba18f851192497c1f388df1f7642a4b6e9205229a48dcb78918b246a1fdc3fc873126a55b767e1954b1b5e436ca668e4d11a2552c6d788bf1f0a232492f83e711be58cc45e96dd1f695336aaf87c920655d0e7da954b1f0a232492f83e711be20b47dd8daf2c6622f445f93ad1ffe1ce439891d4a4bf22fcaa590db1f8636bc81190a92c6622f47c288c91f6a497cba194cd262240bcb6e88d0a99b3ed492f9743117e552c86d8fc3226e36bc8119633117a481472688d12dbb55a427184d52dba131ca0d5743917e552c86d8fc3118a44dc6d7841b204642a4b1988bd1f0a23247da88df041e4274ba1914d2622035406994cd2ad2061c8b3954711a2138c1b696dd0ea61d34afb8f1711a2237c7e188c520c204ec09e926d28ea46a414d824525ce4b5c8a283b51f4d497e45f954b21b63f0c46291371b5e106c81190a92c6622f47c288c91f6a178c92f965d0d22234446f86690cce459c795956906f258a41b684e3248e5b74a0e874d0dae238c8fe85a31dca5a4c0cf8ec8a15342a446a5167898e459a6d7c8c51f8622fc7c288c9202a3ed4aa583912b36237c1f3926b106a3aa49319375073e0e7446a8cf921961e8446890db2152083cba191cf2b764b5c6d793ef0ea6591412196dd01aa034c89a8e091fe600e478b8ed727be3b240dc83872eda437ab22c8c511a2234cb228fc31192237c1f3820f239e0e7cba18cb5218e56ec3c99413180a0e74a3d87a1106a3e448dc83911a2a465c59f818915ea38145db9569144a5b743168d2916ae4de47b3933f14a21c3438b93229c0b061c46288d111be2324107839f073a08d4b6e8f171f86232446f83e7118a44d47048daf11a23b5c7648e051bfe43248159347204a4992864d6450072555c864942b061e52227c2c8bf1f6a23547c294272c6622f49b4ce930e121c4c8b89368a84f23547c286d319f222fc7da9197118a552c7e18f91167e40541c8839d073e4dd49318ea92b863454865959b24d61e843c988d1180a237c8dc8ac5284e489ca3d915b27a6232c5db96eb1d2603540698a512dba1c243898a25196a5b9c69493232ee242349bc88bd1e2e3d9c0808f4323da4cec7b18af5030e5a2a8add0151f6a2314aa5839111aa498c7548f851f86436c3e593d322b640f47d48e369f0b3c5caa588d306063f0c7c288c5117e3ed446a93e92c6622f4ab484e309b21354aa896a301fa40748118fbb2cf2237c41686771ba63ffab3ccfb5117e2354462954b11a659e49e98bb71f0a3eb41818fc327d258cc45e91132ad2138c26c84d52aa25a8c07e901d204608045bf8b3f292e2bd47878b4f232e28947b4956f020640cc705945d156a3c04575928116964a54840915523ce49dc94594cd180a3d7c93688d101e64f246948cb501a60354716944f27e22fec6088b7f176e30c467c88d51f863e4459f9205229a17849dd841f0852108c2138ac516ae46e46528acd2032502c83a8ff525a62fe4bbe8c0d26f249d46148d151dee49e41f0929f292a424a716c0fd117a235471686d708d23b42716c8bd1e5638b2a66c46d2c1e588a80ecf2b203a454ca0e874d11a21b5cadf94ccaaa33e1478b9060a2273ed446a954b11a64f4c7c29633117a3f0c18193e9207a444cb518f172aa1444e7c28f1720c138b646a92470b3a56fc71686cd249d3e16462954b11a622fc7da88d5202a0e441ce839f24c649acacd8ea921961e843c988df11a259149e98f852d4603f40df91132ad2187c31396a911aa432c60288c52a96234cb3c93d3176e2cfc9138ac5236e3aa4a138aeb2df62d3c07e8af525022d2c94a9197144a3da4ab78ab5159a2b9c9c18b47252e4a3c8aa926b11a25914ab4862d16ae4abc94892d30c52189c26c91e725264a2c7af8cb51e5603ccb518ffd2b36237c7e18f912372570c68a9143060633e4bb494cd1a524de48d1968328163fd4bbe84c72119468e59f88c501fa2bd4a138ae727062d1c9578cb5144a03ccb518ffd11a6591446f8fc3240a089c2e391a328ea54842428a511daa5d5c9bb54cd9e565b742e194cd0b92507471385dd11c555a649a912c9f0b3ed445f88d5118a552cb3c93d3176e498c3c98391202a3aa47fe8b3f073a489c3d08ac5236e509c57596fb169e432cacd88df28f630147e18f91237234549359375073e33e48cb91e7144a32d47b4956f156a2b345738f8516964a54949928b2ad23eec20083e71a522dfc9bc90811ece45547af8f1716fe2edc46288d311a259147e18b3f1e863d8c5ab901920ea4b4c7c38ff528162bd40c493e09f0f30144688f87034a5df4263908caad33c5c462954b073a3ed446a88bf24c61e4c3d08391202a3aa4469967926ea432c7fe93d311a2591479595c324d63f0c7a195691ec655249889683267a4cec90496d52dce4cbc36b86cd0ffe1fd426c91d51daa238c282934f1d163a143a95549918a3f0c46983032ed22344b2292050312491a7c3cc0517fa304494c8bf91f0d3d8e31681dd1ec644b29e9c5e32b013e1e8638f869f6b))))) (q (q (q (ReplayFast.packedGroup 6 0x234c468965f242d5e6646a87c9258543e61b690f8aa03552c86d900f06063c744695103a206235286dc8d51e2e3f0c462954b2e86236c1c894c71b1a17848ac934521b64c2c6e394e315862cfc8f390611f5a4884a808af52f322edc45f8a2521ae231c5ab919723263da48db913f169e41ac949928b25ce234460282e31d0635f47818ec51ee62ad45668aed25022d2c80c928f22aa3d7cbae8ee1117e4b9c46890db1f9e028483783ef2a8e106c4698df12d363b241d28e032c7e22f412491170e3a47c46f3804120615d767708b57118e2bd47e188c52a965d0c46d8391298e178486d8d17167e23245bf940b0b8241d47fa8f1125a65d7445e81131f22551c2488fb49f2317844638fcf1f22234c618969b1d923b941d2962511be34a433b92a3277a5d1c912873927194b9e23a87a525f535f66be85c11e22145497350d7918a552cba188db07223f0c9a2950124423eb483094c71b1a17848ac90db1b8e4c2c0cd83af0b82435c76293cb117a044c9f98ec8a7973c449e5848b11a64b9cb4d8de32c523b2286bc2e325862342bccc8c52a965d0c46d83911f5a4b64a808fc3298e36342f09159268a436c6e3930b29c622fcbcc88c72b0223240d090d720de1704b7e85c90cd2503c3338e232cc6491286bcec505c6579446857998752065c46f979911915406462954b2e86236c1c89501117a3f0c86d930b1b1a435c90285e92622232c45f846b2c461b4c3fc88d32ab2582a86bc8c52a965d0c46d839120c23eb4a8088bd1f864d146e38d8d117e11acaa590db118a5d0c46d83911f86435cada87a511a20b8cb1186d311a6019c1bc92e7083635f482b54e39b1a2314aa5974311b60e44a7181431e2e4182a71cf171b1a429446a8fc3118a552cba188db0722538ca6390db1f5a4b6483096a3268a371c9859633117a3634af295b511a20b8c2e08f1125ce35f48a295d31d89363678b8d8d240a22fc462954b2e86236c1c888c32c6622f47e190611f5a4884b5192d92b1a232c98892092202403c1a896ff29ca446c46a88d125b61d3486d846d11a64b741b68eb1083647047dd81f129d1440646a958d11963f0c6c692052622482445f88c52a965d0c46d83911f5a4c2c9a28dc711862edca718af524424184b1988bd158a2cfc86d910111a230141718e831e123b146e993f387d65a6c9f990229ba73f3c93683a511be12d46e9973f0ff24d0a784c8db07224c2c0eb8b57144a231c8cb8f691b8e4d141718f091ee63ddc89f8b4f20d6482408188bd23ce3b640d08d7f11922dfc7ae949720fa476c575928b159a4a04a058b4b1fea420480c915520ea3d7c96992190722408cb1593f2a4333eec90c9229083e1fe446f874d290a3f8c38a87131a525cf2b15cfcf0722106c811836d24da0e94263962aa203236c1c8930b2202237c1d2841f2da249b420d836d28ad56366c685e311a9363646a8f171b195a6e1b6969a9b1b2314aa5974311b60e447e188c3298e37f445f8d8d21b64c2cb1988bd20c23eb4b5192d92b1a574c050906f28ea551c973965f11a5574eb5188c507223f0ca3a85c11e224b9c7da80a51bc6106cae9926d074a0ebc46f9689118d5636462954b1f865d0c46d8391298e436cb5188bd28ea170478892e71afa5634468846d0daa454c3a78e8108aa475473b92de9b1b552c46188c52e86236c1c88f1729c5531ea6387cb11a54e3640e938ca47348e40cd83af1d8a0b8c1f04fb5918a3f0c17e90af1bc64b9a91cc2e1247147668ec88c4a797151c24685c0aa17542c4655743ae86230c46a85e12796232c7da80d32e86230c46a87a1117e2314aa5926321b63c5c7e192611f5a5a8c86b8d8d2916451c97d930f117a234423880411e3a53344699199249e441c03082491cb257dc97292e91afe358c80f88c72b0e3d247938ec10a2a1702760c8d3299a22f488b81f90b9217047608e230b5643dc9c885ac9e4f3c9c6a74f499e9206d49c48de12ece3c9e28a85c09bc323246f08f270155407e46288c311aa1e8478b926124c63eb46c696a3291622f40898fc321b6435ca66924f2bee234c030914711a209247068ec925f601049728d7f25d2232c8cc930f032e407c315933710ba5d341a28e751b8a3b14bcb8dd90966145ca0d501f9192230c80f8e591d662354a66847108ca3e12793c5010a0e49127c2c5c90b8259442cd85730aea4e4428a90f69f6b4f2cba188c311aa1e8445f88c52a96498c86d8f171f6a234c7c292c3249e2344afb88d31196230c3d088c524c63f0c79392611f5a4824b5192d91b1a522cb5988bd0082018412494bb01924b949748d8703de35f46af8de1015602b482990411f763d24a509022a7975d0c46188d50bd21e8445f88c52a96498c86d8f171f8649847d696a321ae36349e59253228e4c3c45e846508e2234478e94cd0226575c46990552332018412495f70d9a39649728e0d25d23b246b1925f22da445c6c08f9d01aa08bc11a8daf1192065c0fe81f9118e408ca00970f208a0f548184daf8d22172433095bea4bf434c2e09131229e42c4334922b2506231a7c2cfc3298d3ed646a86d30f96493aba1c8d52e863ed4aa58f851192497c1f388df105a3eec6d790a92c6622f47e1914d231648d43fb87f90e6221743a68e6d26455d0e6d788bf1f6a58cc45e974326d2234aba1d54b1f86) (ReplayFast.packedGroup 6 0x501c8a79515119235c48d6552b91b6235472688d111ba231436988d31b0a1a44b51803d2a56501c8a79515119245244638d7124c644d4774902aaa57235436988d311b639344688249007a23744628d852d46237ca95900f20563c848188dc51c0e5d2480a839f2cd23efc89d8ec9118e54bc6c98d912b025b22ba4c8c520c24b34b18552b91b623744629263247d417646288db11aa23748da93fca75f2354b1a82370f7a4ebc7e2905d298e5a7c45f505d91b61e1c80a90f0a75f58d4b8e82371b1a230446287cb11a61ef446d955f11ba5a8c45f90d31e2e41847a19261073e46d48a787fb0f3e1e1c46188df11a24ebc82e9557210e35fc7628edf1d0258e2b3bcf171ad6411ab1ac8bf1ad658d27dfc8df11ba0f8c7df5635ae3a2374b518f17208d5c76b8e9255a45e4db4460571dae3a5a8c46291251e2e4182b8ec8d511b648bc46096a3046e48143e492872e3a225c92a88d10d2258d46f390f11f3249fcb40900f0f4259dc44e8e792a56234c46188df117a063c0c39557062a0c4c124902b20623564470974900ae36f48fd92d6ac6b236c8788f990f42230c807922f1182587c93f95951cf258d292ac8db0f3e1b5492a571dad46236c78b9062ac470624b1188db11aa5c7446187a12d463c5c832571d91aa48140c4962311b6230c46e971d0da63bb475c853b118a46d49fe4eb991aa236c3d08eb9266d5c760c488c3046e588c46d88d50f42234c45f90f1202a5c7492488c0ac4722fcad588c11be335ac6f89248acc723148929132a82335d4a08540f8cee237a881c7a122053a063a68e810e9d5bf6b809332ac5317a4961571dae3a23726becbf91af9462646f90bd2311436618190d89c97392c4645443a886236a6f1cfb5207140167329004a8d3237438e9326a8b75444a2d50dba1b6230ab0dd61b11b948e61a292389f9748147e54db39b6622fa725c55d1c955d763a5975caa5f54bc462562dac5a230a88bd1171189483625e920c9ee73dcc46e4e8f9d1e51a2973d2e7118556067da9580a5f3557c97c5727a02a5c9ab7bd6f711b940167339004ae9322f402b93a0aac300f445e84bd117d3f0e45f88352c714abe9578fc30876237c21f88c10e3a1f2444b956124fd4abe7e188c10e3a1f2499354438f3e4cd2b4ccd6b117d46062af91811fb55d2eba596992c614016802944311814786904820f246135ae25f8d6aae5f2314b978d6b9ad623028c9c7b90f823b2a94bd019252e2d645a3919323c24e0ab5ac8c303125ad27add5972dae2342a8cd5191eb5512e465930528964c4a8f4cf6f23d24abab12c8d1180a58929b3c7a1105a4d9cba453f791a60de49fb53f39196085c98853cb8a8a5a8cadb8d8d11825a8c9e58f1726294f2e46e963725714e3626688c4a44b236c45f95ab118212fc25e88c5117a44940809706ae8f4b54807858526754a8e7f5912c9fe32374a358ff11d953ed62f188d49f234054892900ca22f03cc0cc8f42ac7f230438d874cad37413494390329be34494462575d8e7254aaa25c919289622fc49888df11ba230493f8fd10e7258e2a25d44b202a246446f88db105a3e62a25c8c7202a246490488c1289610fc46a975d117d4ac64698c3125615d7646f88c11fa258e49a1c8db11be39a439c9129105642ec3fa9342a897237438e944aa88728dca218a349ee7204439193269afb303c60696c717e53a0e38b91529ed30be420d561fa45e587c4605197a09a3eec4419022a59b237421d92ccae0b0dccb825287a45e4a1a86bc8cb03124c42874cd7f21d1485e17f8ec4acbf4b648a4552f9d8a58c40d2952ea9072374a4190329deb3bd446956818da65a02aabd5ab2aae2302b1cc4b32c71415646a85e920aa397c8cc56a788ea5a9ab0dc8c11d163a347bd85bd20753f367e688dcabbf22fc24096d92bbd5516aa2961aa427484c4605517aa2e2322803d2d90be24c52909d213200d3a6e75685c10b963af474d92329c2f22fcad5941eaf3323f47d65159a24a453c0e855e9ad463c5caf454a78982230283bc8c10e2241da892c39111ba48bc46090150e3a449446a54bf89662302b0dd61b297d54063e884910b8955162cf9544aa232ff4a88520d917a3c5c25f920d286537b692493f8a7c7230c29c854927c55c463e49710ae87198c3484e979d1e3a5474b94f69dab177476a55ab9b1a35ac45f55fd88d6010445e51e195ce35cc56752afa55e47845ac91eb232657f2b13c7872c4d4f0646f85f70bf24f02aa5d00f2bee493ab5ac8c301fe5ad2a71c3e708354be678881710b8148be45f8d6b1b19393e727922eaeb75d6c46851098e6a1cc47d3821d11bd59f646a87c92cfa54848844df9a68a37e492c4f479e8e1702aabc03d2aad46d63d09262ac4b58948da4ea79d4e46d2a1ed43d236946e68dc91b4a6974d2c4645557aaae22f2966c3e5204550466bf9410a8d3231c74a9468a1b711d486d85490a723f6c96692f8a1b74bec8f992cc9b1b363486d85e111a9436e46290db201e538caa58083117a56ac45f554ba1b63634462954b2e86236c1c89061244237b4a80900f2abe43e41a294a6a1f343e47645501918a552cba188db072254046c68fc320664564acb979911a145666c695011f862314aa5974311b60e44819841b21b641846f6922122b237e47648e17201e235478e97990f92)) (q (ReplayFast.packedGroup 6 0x39847f05287a50e235275ec5cb1d7a48ca917c3ef1ed13a6e97d8e9b25f9388645f88c311c6491471092fcae3b229c46f5287a50e5c74892969b117d5c7694390152e3a230c46d87a121e14a1e94387cb11a61f14aaf922f11ba5c744619623046e08ac90294cd298e4c0482688c10d224eb491593a51c2e236c3d0925322a64c3ca2288d11c3e22fcafe8753283a4fd499b90b1241a229c82493969c2f48bc46e8237250e557c9809205298e2304a66904d2e025c74b11822b2752580446253a98d224eb446393a5275248ac46188bf1c2e579445e88d12bde4414acb87a124a63cfc2388465283a4b640cb90b711c54a1e94395ab11814a1eb009286abdf4eb446383af076257bc46483e711be4ea49d396312e064562943c237250e46347e588db293248bc46e9623240a363446086912bde2324b3188c7275a428498088d302da423ab31cd8d11825c7446192052cc647640b488fd21694636943922f2e3a230cb118237240a1e84929930f1c3e46346c688c10d22395cb97904d2d66549c71f8752ad671b344068e619cc21d42a93cd8d118248148588f172a4e17028c6cd6b117d4a1e943969b117d4a1e91788dd2e3a230c89291b511b55cbe46e92052066408c0b6922b20aa42c42e05499ad3622fa917d22f11825264b0088c4a93308d411596232e3a5264b978237202a48bc46092050d221f244618f170c2a41847d68169229e5c442e488df0902121c72a928711861d4ca0e8e3f11c622fc232918d2d66231c1d490b8ae5f481434892870f92230c46d8813101e1e84462930f288a395c78b90631e364fd43a9933702d2453c9de8e3f0c464e5aa4cd71d1186526446d87a121e1526694387c9245e23049029623293217240b4972f2bf65c1c45f572fae5e22faa4cd2870f92225ca4c972f117d5266b8e9623240a4a1c3e495fb245e230434886431192230c45f949926da12046f89710a6db48bc46086910c86232472a928711863c5c6f88d6b2e2247643a68487118e1b348c65499918219a446381972be95c76b11920503122354b8e922f293223042e0947f215a122c46988bd26da589cb6292551e2e53bab13d22f1182432c4689627117a040478b93a0a6db405492a8f1729dd5b16892925511895a6e6b588c4a44b2314b1894eeae3b237446a81892c4608dcb8e92252d365b1485088d3211e56ac46056c5ad3623540c49623046e08ac80a96c5211e234c9b688c5224a432c468901524c63aa43c99613226e41343a65613a40a1704a3f961328ea122c0dd93a0ad8b56ac460569bad3656ac460569ba40a08acb1181892d365b1476d92632c4f4db44624edb91aa481434887c50312588c3cf878711a2444476d9627118a0e7489d88c92092555c2458d71117944ee9d688c72752588cb1388c5073a44ec892901504563fe48a1942c9ff3231c80a8ff926520e740cb8ec922863e7ab62d01511aa172492796c50f264ef48b1926f11924ca41f3941511be36348d6947511815a6e0c49623046e4814ad588c11e2e5a6c2e0848b117a589ca7751638b92458cb628e4ead37557cb4d874cae3b5c7491252159ad622fab13cd6b117d5c7646a86d511a21b4c46988dd0312588c11b822b046a4814ad588c10d225c744628d852c4e22f401e81011ae2428493187fb0f261e1c2e0961303764852850d0a111b935c64628101275a4ea4463913b20563c5c9305627918a230434888dd09161704aaf87c50ff61fccb1393ad275235c4463926d1dca412446483e7032e237c7cf975d21fd589e46e9263260135c6460848b0b821f14aaf85cb0d224eb46b888c92092518c320962723824332b8ed5ab26da2302b11c237045608d490296a32c465c7446e963511b64ebc46a905d0a8a154446188bd031e061c6df8e4d11a243647a586d311a609249b993ff275623547a595f70b8a15144618551117a234401e85532d4644e47e28ffd2306463c773902b206244ec70388c71d924eb4bb753ff917a234436988d3049257dc461803d11ba0d3c1b993ff1b2e565481f8dc5206240d48a88d5b275a4e9cb3490e11ab236ac47088c71d8a421c04590e8a1b34364ad588c0a1b315144618551117a236c72688d1007a2374b518f17242936feb11905d275e5c7446e92051b7e23547a590d92d3e22fa6dfd05d2c6a4ebcb8e8237045608d46df95ab118136fe78885451186154445e88db240a3934468803d209a2374b518691092248544698dbf05f2248c12491fb26823b142a288c30aa222f4468803d11b6237490293ab0e9a3f14afb8ee71b8a4f2409c93751b364c049d693cca0bb58d49d7971d2c4608dc115920520ba230ca9588db240a39346c688c1209a493474f8752a49b2344b51849111a63c5c7c94e9f9b1a230446296a325ee3c5c7469061117e58e473c8f90aa5741744618d8d1182236cb518e4d11a254acafb924f22c65b1474f924d0922234c78b8f92aa57236c46a8e4d11a241744618d8d1182231446e96a32a56493c8b196c5201e3a7c9268f11127a124445e88d3007a09246c2902b1c1a442aa95c8db11aa39344688d8d1182417446188c511ba5a8c36988d31b0a54ac45e9719248e55148d688df2d264eac7fe569391ba23146c288db11925a4c0cb819f21460f9c0dd88c7202a44d49308f9906da555cadd8ec91c0240aa8d6c691118a) (q (ReplayFast.packedGroup 6 0x4a5a8f0d1e1270d51a6a349386ac7358e49c351efa3de4e1aa5fd5ab297d529ead594a69d073a0c9c35707ae0e4e1aaefd5df270d5406a8093869ee73dcc9c35213ab56484a83bd5ab20ed586ead5961aa8eb51d49c34d73abca35ca7b7d5e51edd5cd6af29734adaf5b5c9c35715ae2a4e1ab00d601270d3f7e7ef93869ef73dec9c34f6b9ed64e1aaf0d5e1270d598eb8393869f273e4c9c34f959f2a4e1ab76d6ed270d5b66b6c9386a46348c49c355e3adae4e1aba3d27f270d59f6b009386abeb57d49c35615ac2a4e1a891d123270d540ead59502a8c756aca3155cfab9e4e1aadad5b5270d53fea7f9386ac5b51d49c35473ab5651caa96d5ab2a59392e7259386aa4b56aca925455a8aa4e1aa0fd5ab283d50bea179386ab335794acc4f1f9e3e4e1a95ed2bd270d4ae695c9386a447488c9c34f91a3e24e1a924d249270d4336ad590cca17742ec9c350b7ab5642da858d0b1270d42b68569386a0f356ac83c503bab5640ea828d051270d4dd62439386a29f12049c34df189224e1a7e8cfd1270d555e39193869c471c5c9c34e558e1a4e1a79fc71b270d587e3889386a74f1c949c355ef8e3a4e1a9d6c48b270d58a62899386a75313049c3558f89664e1ab40c4bd270d44c6ad580d6a07313bc9c34ea18a164e1a9fac511270d38862869386a0ab13ec9c3540789e64e1a97bd5ab25ed3f1e7e393869bc74e1c26084b328354e369c380ff01fa4e3445e51b5a70e46d446e8de3202a51a43e488d49bc7363445f565facbe23128dac8bf231b36346b58391118957ce9c3904d0e3a1c6caf95125a1764e1a848d3870f9612442e04f5b9eb64e1a882d2d9220958feb1f8d6b118a424446e912511b646348da88d4a31b4e1cb1f95b5117a35ac7da8691118a449446d918d11aa1e8499b8de3119244cc463862327fa4c3a6f1d12511b658fc46a87a121e2424446e8d6b1bc65c0c7da8691118a4634a0386610cbe237c21d90551c424ff49fa8ea09c434e1c243848127fa388282ad12511b658fc46a87a121e2424446e8fb520aa557c8e08e60a24b23546b588c5224a58fc9fe95ab2c7e35ac4629125212223742f49039087e1a4489896812b524134980958f231a4ea2b40d3871ad62314892909111ba58fcaaf88d50bd240e43489703087e44c491188bd2d0258a446988d121420dcc1b693ad2bde4e9c46395970f42587c9e5d3cb1e7d587e91c819921f1424646a93872c7e17a434890912d4646346b588c52b6a49fcb0f88bd1c7e397436b87c9021617242e08e551c463882848d0912aae236cb1f901521e21e8446a5557ae0e4e1a848d3871ad623148929706a31b46346b588c511b644946c6518d9ad623148c691251b194636b1f918d0f4223528c6d0f1202a3632b1fc8c324564e1c7ca93872c7e230c6b588c51f6a378cb1b9475231a424491590f1201e4cecaab8f1711a24184ad093871f6a1a446b588c51186424446d918d2c7e58dca3a91311be2453c9ba8f91073a06ec99d8fcf2c5a555cb3e88d0ac7f230c6c68d6b118a230c84888db231a2374b1f937524c64cecba39557225a2344af188d49be33c5c7a1563fab5635ac46288c302024e9445e5091918635ac46291251b19404e12483730226404a8c6d205250e40e28acd5ab22b15c0e9c388d52e06230c94388bf231a4244b1f933b201e37c4878563fa70e22fcaab88d11be2432a8c6d387117e40549245703ae064634807963f202a43c2b1fd387249222fa90bc41b1ed2485a77ad3870e361b4c3a6518da31a236c77a88d5270e463446d85e90d221e84b1f88d32cc65114aa7904d0e3a520c4689595117a019478b93a0a907432c36a90150e9e4cdca41971cab2b56d49c3554fa70e5114aa79595117a12f445f5595a2a62344aca874ca88b598c8c688db0bd21e84a22925724c2151481052619e2e498292bd663231a236c2f487a10d22495cba191c1287d5d0e462843b11be453c9319148a4af495c9c35021ac7e234c45e915311a2575c78b9432a88b151c2f4918d11b61e8486a88beacc74634a1f93870bd21a44b31904d288a1c74b51918d11b640548109483275a237c46397431192494c45e94c72265494e3d085e921aa22faa22d091270d598e9c39091270e56ac8c688db0bd21a443d09663288a5a8c929930f1cae387ca4c874d25ee1b3436b943b20be43c2a4cc7a12931598e71f8752a9334e1c73090b0ac7f56ac369963ea31b4e1c6f888bea2b31b4cb1f554f91aa5c0c46d87a12a9e22fc9249386ae074e1c6f888bea20b17c47d655e5ab56293a9c3d5ab118158a6b1488d4a483490446a4ef586f23bd2738c20b1fc14b5696a95fd11854b9612492e4a6c74d8c738938703294e5e1b6841aa8df51bc46f520da3ba0f9c8b05169905645a270bd2d9269944ce462913311fa47629d2c4bd118148ae45f90151b19378e6f188ca9fd723047f5927eac9f232c107843b2621464e8c9964e9b3310fc21d8d9911b54a6e899914925b24cb2afcd5f908764a6a9c2c2e5270a035a750c5c11d424122af9d60d11a536366b58d8d11823c5c25e95f2a26f413489b51f38a7247caa66d4cd1fc33f8412154c79ad622faa66d2cb112d588e4658189262137b66f688c0a467066491c8ec89fc34a1c9815509a6064824107950911be4604463554fa02a553a730c8d50d9a) (ReplayFast.packedGroup 6 0x15dc2bd8ead260a5a6c45f88db2a2a10e46e3930b07520e94463855f1fb63af46f888d3225a186c310944711923aecab254479dce58544658439214651aca238f171ad60dcc9108ec8a88f585446593bd288e4ef42e488c924de0f9c89e9216ad375a6c45f930511b64924a8ac39125795a6e98288db2d360e4495e88bead3722fcb4d900f260a236cb0a88cb087e4d14a8a82e311a21e9446a5515917e403c98288db2c2a232c21f930b1b8e54546f888d3275a22f4756857b0aee15f49f688c91ffa4ef4b8095f51d42385a9f6d12d2cfa237c89988c70abe3f6c31094ab07de428446a885f27d952ae7629631295554562bd85770afa15fc74d53058f422352b1dd13326655a9e7888df12d4e234aa2fc5652322517cb1d52ffa5fe594cb5350d3ab1e4ea49ed50b3a166232a989d631233956be80495aeac2b58fc45f5287ac7e22fa75dcebb27793ed6b1f88bea3bb1f249114fbb9f76477446e51818f0e2352b6cc8c72db2470a7e5cf3f1d25528e21d82171fc15336aef85c0a70f4e1ca6694a31f96460446d88c711861e84408880f10fe3ed49439615266d3ed67da93132412434c6cc9304a6273f84989843b2a2a237a8c0d4a31f96236c40988c51f6a1f24b168f1720c558564169615213e237a7e5d387294653343e48fb5087e3f8490490d31f96204c407884b118a4604461962d1e2e418a8c0d3051fc248243e48fb523023be499695092d753f2e9c3843f1fc248248699305294621fc80a94cd2bde1f247da8fcb1f9e59dc4618fdd1d2e20748c09407041e237c8c38fff28de1f7c3f087432a5a231c9ba914f21624644a7e4d75918a45247d6816911fa488c45e54079f6a1f24a519387087e3f8490490d3260a59dc46194cd10fe40547e58fdd23023a5c40e8fcf1192414ca03946f270e528c43f843f1fc248247da87c921a64c14b3b88c3299a40547e58fdd2302414c74b8ea51d3a107c1d38ea10b8205a40b690471e3a56dc4698d75242d4606462901523d2597c45e816924453a5ea6694a3270e21fc21f8fe1202a482486993050f923f2cb3b88c31fba23147da8e97213e23248c08e952d7647a4b2f88bd02d25bca8c0d387087e3f8490490d3299a528c80a887f2cee4c143e48fcb11863f7474b909f1f9e231c7da94711fb61e2c98796a32cbe452a74bc8c31fc2482486993050f923f2c7e788c71f6a237c8c38e970fa64604a3888c31f7a2314463929b28f23be40b487f522c53f767e79209118e207c7ee8fa5041e53b4a7b5677acee485446256779f6a1f24b1693872cee22faa51d4a3242a2312a51d4a311b61f249578fe12412434c98294cd2bde3ed4afd8fcb1f9e4f04b51962d02d217049ba914f117e230c90494c725b257d29e0c8bf0f92528c46d95ef2bf6598aa63c8c72bde452c93f941d238638f48c854a38f924abc7f092092bde225ca5194cd118e4e1c7da94c7118a4f0410788df105a572cb69903d2a323ec442e8e451fca3b2a81ed4cd118e4abc7f0920921a64f0410788df207a4d9c4615519918e1f242e090ad11a654644618e4d11a23c5c7c955cbac5a230c3d0885cada756dcacd53c19f6a1f249578fe12bde225c90490d3260a531c462938711924f0496c864b2da6572cae390f102d256dab69d2d92bd14f064648fb5299a1f249578fe12bde225ca51920921a64c1446393c12da6230c0c48f5b1fca1e1c9a58ea11c6d5b4e7478fbc9eb74e1ca6693c12d46531c78b904721e14f064648fb50f924abc7f0920921a64c14a6388c528fe572c9e08e8f118658b40c48e4d1e3a170446888d3275a3c5c9d053c19f6a1f249578fe12412434caf788972946512446495cb118e4f0498c88bf297e39cc9ed53c1a77a40f4a3c55cb9fca1e1c3d093bd207a230aa66d5ef299a405445f95ef283e22f4b1f93872b964f0446f88c5226647a4a5f8f5b1022506a7add38710fe405446d843f1fc23d6c9048fcf2da62074a3754cd8f924abca6653c1a70e405443f88131042207c46d843f1eb639c47f083a9119248249e096d2a70f22fcaf787c9270e4b1c78f90151fbe3ed4a0f88bd1ad6231489988c91fc2218c46f843d11b6203c78b94d329de4924b2b5387917e3ed44639387247a5c543e48f1f101e40547ef93ab1b1a230c3d091991d7e51e291ec7c91e3e4e1c40988c51022203c4638fdf202a3f8490494a3289222fca0f9171117a36348f488c3247a4cba9c3c8db270e48247f09715abde10f446f8de3117d4e1e46d88c71fbe1f2478f90152bde3ed445f96d7283e234445e938710425c54462927f23d237f421e88df10be227c44d918322963ab47ed96b49bfb236ca0f88bd118e565c7f08fcf294637f48a553879fbe22fca0f88bd2dae234446d88c70f923c7c80a8fb51bda565c7f08fcf294651248b89387289647a49988dfd9fb65164461962d1bfa5c328f4d0150c1a59429c3d41f117a405440f88c52ca2470a6f6c8bf2bde236c21e8de311bd5946b2f92d92f315ad67f896b52ca1512e4628d6b117d58964688d2911ba234c6188d852c493ed67da92050bc2230ca258d8d117d56aead58dec9fd756ac7f555f9abf24e1a93fd27f270d4e96ad593a4a70b56ac9c255e5abca47a27e1cfc3270d47c68f89386a6874d0c9c35367a6ce4e1a91dd23b270d5586ab09386a89756aca255297abca)))) (q (q (ReplayFast.packedGroup 6 0x234c032957102e5573e78b90609fc7237c7ef8ff1275a518c83c8e691cc620ac7f191250fea517cae7516991ba218c7ef4fe391be3b1c7f191689fe33fc44625213a42658e28a1d1431f35587eae19638a28723548a18f952c3e23140c488c32e0e22fa8a1d61f02d2405478b9060a8c74eb4a31561f9ad622faa34d5ef2be6517c46e54818722405480655459e7e3a4a71bce370b8a2324aa29480a8bf40541c89334aed30f9421d97689f573eacb518f1720c13eae6b588be9cd71d4c3a7904d221d39967328e6b1caa3eaa82ad0791e2e3e4a814d02911b94e96801804111a137ee8218e0d1bf556bead78d6b117d476678b91d8ab5f56bc9d288bcab5f56bc9d6905511923c5ca2f9468a74b56bc9d288c922664054a3453a5ab5e2374b1b93a4a0ab4154ad788dd2c3e4bda9d2cf6b2b5f3f44ad788c507223b849d288bd228658c47d6919b118a56bc9d288bd1dc2450cb1888d51dea234c17f904b1caa454c46851439caa237c45f88c52b5e5854465843f042e4e9445e83a911aa0e4486681992cc6044c8a192c11b8639247085143918a450c46495af2c2a232c46f843f042e4e9445e88bf0722598c089918d247e43340cc92d911aa45341d48ee1228e234491c8ec907c63df44359008a28756bc46283911e2e4762ad7c8bf2b5e23248a19133283e22f28a1d0152c2a56bc4648fd111be232c7ca83e7087639548a191090ea54356461854721aa11acb4d50cd9e2e3eb2ad7d5af1fa2237aad7c8c52b5e395478b819720aa433445e91d91e86040446188d5202a236c3d090f0ab5f56bca588f6aab5f2314ad794532c2a232c10b88db1dea234c21d9365240a4e9445e8e852c3e21ac83b85b50b6e3c5c44b9015101e574478d906329de54fc7fe819b0226230c772878f1d9243e41f19217077252cc8044e85918a4e9445e94530b3a16545bf88db1d0a04044618fd7118a56bcb0a8bb7167e2bd4a4b8f0f169e479c93b928b200a4decb9a88cb042e10ec9d288bd02022b0c7bb8aeb25022d2c94a908122aa4a3446180fb02265a8c6949365240a345446d8ef51cd63994b928cb5117e28947e892fb228e46e427588d1180a4de45088f031ede579494b929125524b4c7fa8cf92ef94e969d288be9d0b3c5c74288c52c2a232c10b843b26ca514c82a88db1e86418496c819928a240541ce919d115e22a4886920511aa44dc8c18fb11fca3ff289bd13728e5443646d83e31d923b947fe8fe52669467677088c52c2a232c830919d07720e7480a8f4303324b6410b843b26ca4814a2988db1dea40241ff83e307fa3b247728ffd1fca41544698e5520f251cc78885b5263258f488695f70e99402682a8e651cd640947d3952111aa40246e58e55219a51cc8a98751231e5cc445e4e859d0a3a2c3a95453a8a63a147458752a8a7231482a94532c7e3c5c7a1563f918a56bcb0a88cb042e58fc46e843b26ca481482a934d11b65a8c2e593ad117a47a408088c311aa1e84878563fa0aa2314ad794532c2a232c10b963f08764d94af496372b8d58feb1b8f6aab5f56bcb1f88cb287e10ec7e888dea87f22fca1f8f95202a598ab1fd63f117d50fea1f963f117d50fead788cb287e236c21e8fd111bd50fe462943f01fa230c2f088d4a87f231408588bd01fa5a8c45f948b11a956bead79249117d56be46a90152b5e5854465943f1186435c10b8fd111bd56be46295af202a0e447ca55afa49222fa724ce651cd6565c98588d11bee3924ad78752a3df585410593109deb3bd446a4dc7ad0235ac89988bca053204c7ca545fa02a4762a8acfcb11a94c5e7f088caa6274c4c4625707a49240541c8943eabcb230c56195e4a427399c7358e6524255af621f88daacfb0e4446d50b99fae2172724c6d522493fc66b588bea6cb585498855b3919223742ce88692b654c9e46e8df1274e4bda862cfbb10c6408a97ece9d25f95b1e57592809c2338447644f5f88d611d445e88d1021657f4a19528da51a3d7cb638bfaa8d351a4a58d63711b94f8e9f194b09d573aac45f554d9e2e480c92485c0ac7b58f4aa652139be2484a73fc7a111a944b645f912d1cfe58e27cdd61511955a6eb4d92fc9d5b57bc6f14ebd9e2e41827a3c7a111a93a762bd930511b65a6c74e8f4711be3af446388dd1d5a15dcaf78f9b218a235499393650f2e40544648ff11c9217349d688bd226635ac45f4e9dad36237498288db1d3a42e4a3487c911a93a7698288db2d36237475e88c70752237c74e87c911a93a762bd969b11ba3a747248ebd118e57bc2bb94690b9a4d9480a93ad119222f4b3e91329d3b4c1446d969b11ba3af446395ef1d5a51aca348e9d21720ea47f888de9d7b3af445f4f47887a3e6a75ed30511b65a6c75e8ead11ba157ca35857d1e8e10f446f96bd23e13d1e2bb857b2d363ab446e855f28d615f42bf8f472e0e52c446a57079ad62314b4088bd02165c1c80a91f111ba219cb0f93169e8f15dc2bd969b2752563c46e85670afa15fc7a3914f26ea58a4a8a88d1225a1364a2f55158aee15ec98288db2d3635ac4629681117a3ab446e855f28d615f48079515202a3a748148dc7277a0b8c464912d29563b848f755158afe15ec2bb857d2d3623747a396291d5a157ca359326ad375a6c3cb88d4ad375a6c98288bf11b654549244ebd9f6a232ab4dd00f0afa) (ReplayFast.packedGroup 6 0x231c9c68da0a887510c36a8e832e521d3aa31c10128c622f26d0c8bf2b364054b31568fad1e23727bdc8631ef537de6fb8da126c54e1e9c38e21072223146b588be9c43388445e9681117d388678b8e211cfe230cb7694ee9c4338847148de3117d388671088c51ad622fa710d6291c423954af7904d1e2e388c9c38e29250e232c21f8391215e56a48cb955f11aa418482886152d0d41867d6906125b25a8c2e0914d241207c4829532d919648142bc931124124cb2711d387250e232c21f8e232be60e44b0088c49ed3234c7b482f92d5d388e7148de3117d38a646f8e29209a57bc72a8e231e7e234cb068d6b117d58369c39287119610e446283912b5258347e692cd2abe23247348ec72c1e3b1c76f88d5270e23141c888bf29963b1492088bd2f3258c491292d90336418446193db118e5a8c72f85e10ce619d4a665241ad0222fab07cedf11aa557c468960f0f3e1d3c9208e7711865d6c91288bca9973c5ca654e699cd258e445f4e299c524af445f4e2991be38a4b1b88d111aa3fc49c391b5072210e47fe95cd07ce23248ac88d328920f8c1f28fbb1f6a232c11385e10f42398445f95b5117a404c9199239208e25243398675216e577c922918d27fa3a6a91cd387072248e476481992be948e69c38391247257d2919d387072210e446383a924664f2a81cc8c920a64ccc81c942f2b7e164470e932e9ffb46d42f087a1270e3ed4465839108724c44b2793f3241245644698ffd1f763984823c8c9118e17843d095b5117a1d3436b904711fa594c882942f20a5411eb3188beac6f454c46a51b5a36a230a714ce291ad622fa714d38711be38a47da964f240a0e448ec88c72c6e46d482387cf0f7e3f6c7a393fd261d411eb1b8e291f6a4e1c46f84390722232cb279205041e0f9c6ba819f03423c5c82392032a4a05a48568f47117a234c0899441074a0e9c87c9216ac6f38a47da938711be0e44b279205118658dcb168f1720c138a67148d6b117d38a678b88df270e0e447d692d9087238a49b28fb511963a2c45f4e2991be23249c38fb51196411c1c88fad1c525a8c91084391fe248141138fe52d462324ba3874d1cba21747e78e7928c622f4089965329de3adc46192fb1c564604b808e4b28d5460644b8fbb28813f9690294491fca4604b1b93bc9c534b64b519449270e3ed421c884b109e204443f880f110e5d1c3a68e291cba540490295c72c5a230aae3d2052d4604fcae38e3b118d540646593652a0247847f555c7a61e15a49de4e3ba7e638ec90295c72b7e4c3c70f92faa70f4e1c46a4e8ba412085c8f090d2a70f3e5480a9387249222fa9c3c8bf11ba3e543e493871186178491188bd2e8e3f7c7459029118a2044427901527f23c448a795ef1d26234caf188d11186488c45e82490e9a1b5cba392a31e2e58e423295fd2a724bfc72996a4a70f48ac7ca4ff19f6a232c7f888d5270e463445f5387a70e23727f8cff111a94c9e96c90cc9fe33fc446185e1264e4584a908fb511964e1c46e843f07224c0c90495cd1f763c5c7d6920325b207c44649053266640e42c985952a163a3c97d9111261e387c2e091072161542e46195211f6a232c9c388dd087e0e44ae68fbb1e2e4c0c8b08fad03e2232490492d9266616742ca905324064c9ca85945527a2205c3e28e732631573685095cd11a53fc646191612a423ed446588d51fe257349c388c911a623747fe843f217e4c5c0b481f12b6d4c9e73f91b5118545866b588beaa4323146b588be9cbf23543d085e12332397c92053e5a3864f947e788df07ce5482a80c8cb26224fcc90491c2af3323141c897992b6d51f6a3e9198a74f512446e93a72a0245843269326ab67232446e88692b664fd48b0502591ba3b7c8128ec71f76555c8b05795af2a3e9ab8bd3ad0f8a5c5a824d3ad209157362f095cc9ffb5854465843f07224282824d0490a7e3ff488885c4a893512446a51eda89223527f8d44911a93d16af796371e895126a249681117d512645f94490daa58544658ff1117a042c8f691432d324d9490988d300ca3a047318e7d25ba4c6c801963d1e2e4b8a73ece771cfa51a43ac4e81a8921b547409638a89358544658ff1117a042c8f691432d324d9446888bf2426234c0328e6328920de473581730b3e07d478b8d6b2b1e49249d493e11e6e517aa24c8dd1f2a3f7c4089449297e3b1a731d2091cd2398c73395b111ba3e547ef92cb23d24f6aad8ce671cc639a44698065021647b490483791cd61ce473c88df28be085cad8965f27b5484e7f887cb1e7e1b4c9098759249239e4a2f92b8ad335a64a458f95117e4054924548ba2865854465915911a60de4a4595a1117a01940b9859f1fc610ec46f894d1fe257e478b95ff03f65c2aafcc43b11be57e489288d1221e101c75e55a1ad0222faa45cff12d46042c07e88bd11861784a4588be9fc73fc47f1810b2b6a22f27f1d61511963f7c7f195a111a13f8eb0a88cb1fe23f7c21f843b1fc622f48f695cf228650cc2f095cd2206234c03281730b3e416c87888c7202a47a4b1d5433ac2a232c7ef843b1fc622f4461803d22b2234c78b9432a3db1e843cf91ed2dca230aae7d61511963f7c21d88df0cee231c21f8fe3117a3fc48a195cf202a1014203839d2ada23447ea8f1d11a64fdc86188a528bd3f562f091591faa)) (q (ReplayFast.packedGroup 6 0x363497e50cda5b24332a3ad1d72abe51d407d90db2e0a23448aa9596a5f3475c9fe50efa3ae43bcb519662a6eb1f6c3ea8ecaa1df43bc8cf94a3217a234c46a85e12abe17242ce85c126ea4be46b587a120de488c45e8d9906e6475c9188f1729de4bfc9f184eb2d4e03ec8c18e5f270e187431193e5207148c67dd864f0c86192c850923121a543be8cf8d6b217a234c46a8d991246475c87790cd20a64b647dd90c521423a2c46f50efa94623542f0955f1d421702829d209219a4b640f99052a0df528c8cf955f217a234c46a85e1244622f48f98d991246475c8378d6b0b8217242ce94dd21de51d4b2988fd01f6436c3128fad2e0a2344b1195af2c723a8498395c528a143be8eb9662a0df475c9fe50bd91aa557c8eb94a30bc2488c45e8df12b55528e8eb9248ac4741d4acb50d590564e1a8cfcd6b233e231c4648f3f11a6248c46a85e121aa4af4b5e962311be475caaf94a32d4614e42a385492406452445e90bd0112067cb828df920de52ac8779182a0df152429c88d50bc23b8483794ad0b023e42a51c8c91e7e234c49188d50bc2435495e96bd222e475c97392fd11a211ac96a9597117a092493d97051bf2528c9698e03268652ac818906f2bee57bc3a6519f9192475c6e350d5a57a232446a87a12c46237c851911723ae178486a88bd22665d2c46356239192235488b91d72abe4ce41f392992c461e848cf92051e7e435446988bd06e6466495e90a3226649ec46392692b764e1a851c61521e1467e464929926724c42b11c8c925324ce4988962322aa232446a91d7240a467c79f88d321465c148ee88bd251635ac93d519fac46455446491d7233d588eb1188c925320f9c99c88d5222e475caaf90b3213a578cacb930b241635bc21b88d1201e37a497093c31bed588e464929907ce4ce446a91d72c465e54af1d0b3213a565c92c8d6f1b0623446e195e3270a36dc8115623a67223248eb955f22aa35ac46290b31e7e234cb82819f1ae9475e8eb9015257a59f446a87a121e14cb63d088d4a3af101480a90492cfa35ac462519fa33e3c5c6b591d69e7f235479f86d30e9949ee0cf80fb2291427e84f927a9e8b427c7a25615ac2a4cb2745ce8b2c45593eb0a964ea487490cb1150b3ac2a42ca6f6cded2c4536666cc9622a55f4abcb1151efa3de3fd2753d09f1d4d5c6eb8d9622a87b427ca1e56f7adee588a84ed6152139540e8f79502a4134824b1152c1a582588aaccd1ef2b314de684f9378a54347bc950520ba416588a851d0a32c45416e82d9622a533083cb1151b1842e588a988d61526214ce621d9622a60758549814e3d906a4e1a71fce3f1c7a4ce297ec8c325fa4bea982c8c3260a4bea9cbc3ed272d445e45f8d8d222e22fcb3e8d6b118948ee91d874ca19759f495e5307906a4c1a806c82d2019445e45f8d8d2c46445c46a90cb21e21e1c3c99049117e46c4463929904161ffc3fd900f0daa234436988d3080e10141fd923b1ad623146c281971c6e06248f69517234d432e80a8d8d117d5d2e4169386a22f445c73f90f0a22f56d445e90151b423c5ca775299917e4a6480a8d8ca533588c94c88bf209210ec46f958f21754a6694c95b521e222f480a8da11e2e53ba94cc7a111a94cde8409258a70f4e1c99b50f1a70e43c2983d387260d40369c3900ca5a70eb446d5075875e236a8aac3a511b542061d388daa6870b8c46d4fe18696236aa51c34511b55af6b5e9622ae6b247c46d52ffa5fe230a6bad2051ae952aea5588c4a327464c46e519585fe46527bdcf7b11b94a2e6b588c4a26303648985277a3de49dc945537ba6f65cd2bbcd1ef2ef14efe8f793bea5ab4b5445f5657a70e43c440b9656ac5f044cb17570b81f60664b85509f9a2a4e1c68b5049ac46412446a88bf1f2a427ca5193871fc256bc90493432c7149ee8f788df290a32d446494971e1e49ec5bf8ac529fe4decb9a8f7715d64a045a8927725162d64835908122aa4a344619405156a2b345739383169a406483a92d32a224a6459f940b1e8a3fd488b8bf92e95427e824909f119222fc46390cb2bc1427eb118f95213e39c446f95a7118d427eb0a909eab4f4e1cad35195873e4652b3fd67f11854126b0a8f95270e412446297032b36237c86588c924d6593a865c8d5117e3f2c46988c3270e432c46895c328c64154b0f526b917e3e5482488c5118649ac1cf8d8ca4d7588c1139703270e22fc935959b11be3e5446483e7239e4ea4b0f8e411caa1d4ab81d1ef2c2a588c5ac88d51f2a5c0c57a9049167e2b1446188c7280a46dc9479155227e2d3c8f3906b25264a2c94695af118a22fc7e588d3196a4e1c68a8cf91e2e5a04ac78d8d2c72445c45e9443073a0e7c76f810111a23014989912322ee3e4c6da82f926f623245bf9735292e2ad45758acd2502502c5a58ff5203241d49698f4528b64fcc10b948107ca44a4902976910621e4c71b4f45a3de237c5ac8ac51186231ca0291b7251e455489f8b4f23ce41ac949928b251a2324a058f451fea5892824cd6b117d55b69c3956cae2f5124b8b9048a25334548949335237239e49bc97471a514a3e89f8b4f20d642049478b812032525cb638b4a9b4335ac45f538dac46236c21e83a92b2d47beb0a8bb6ac475854465570391865c0cb1191ef289223228f7c8c303124e1c10791ef11be) (q (ReplayFast.packedGroup 6 0x1784a3e5449a1da512446450edad0235ac45e90ed1b1a230a876d133118e43b49128ee1247658e673f8e3d2c7148ee91d955f2266231c46290ed244a3b84b2895971f9e47c4b0a95ab229e4ea446391f108e2119485288dd2bde5994b1c85652d4a1d4a91dd133118e43b491d9225a266231c46290a511ba58c491294ab24064d0caf78e7f0e9a5d1c71e90891cba58e474687332bbe4bda876d0a511ba43b46e195ef1cfe3e54ba3974b270e203c46f92431066473c7e1920d2c3636343df9478a47744cc46388c52ca23b8491d94a722e23f0c99596391d3a38f291dcee12266231c4629651214a2374acb8fcf23e2585491d87d11be256aa91dc8d30492231cacb8fcf1dc247c4b0a90a511ba492491d94a72b5659942b48feea477235478895ef2476379c6eb50a5a14a4ce44648d992d7a58044688f3f2196234c6d0911721da4d0cb4088bd245e52aa88bd3391192445c46190cb1b325af49a2900f11aa178474c88bd0a8e487a74cd33911923a6479f88d3214a3664b5e90cb222e230cb0088d11b4237e49a28fe111aa40cc17f82f90bc2565c462824924f644cca558ec9118e373c773968f27c61f2496a954b208540ce88b88c30bc2231479f88d320664e5c8ee8ec924f622f2865cd9921953a666cc8e98ac034ce44649117118611d46cc9601118a59f46e393fd118e47c497e92052c9e399446f4d999b4223546cc92bd2672232488b88c3214a1e847e590f1270e498c46991c124861d4cb4088bd2266231c41688df07ce5bdca7191cf10220bfc7204d99a57a4ce44649117118623543d08d9924c6428c46391332b6a22f299cd3391b42231299cd33911a24124980879f11a94c069808d8d2672234498088c308ea4ff48eb92faa6734ce46b588c4a6734ce49809681117a044cb315339a6725a0445e5339a6024ce4a4288d52e4e36344615727a6025c9cb519662ae4f42946b590490f4243c4b93938726023f44a5f85e1283a1d4c3a686d72cae4c1498787c50f7a3adc7ed8ecb118e44cc7255657a6023632982c5c9270e39e4982965708ca3b1c39995bea90b51248244fd1a38243c299cd0492892412499c88df1fa22354a4287a121aa58e2a42cd6b167e2bd4a4b8f0f169e412499c88df290a32d467c88d52a2a479c462930129fe4dec4618ac5222e00f40808f7716fe597c8a48aeb24ee4a045a592952ef24a34957941b1a5250f482d88c727ae59fa82dd0492672237c46a905b105a19dc3c99471205621bcab1567f96fe2b144618af5118e2d64a02967f20322ad476493bf159a4ac4a0591eea55f2314461911715ea4ce446f8cf911aa5454957900d2ada34a4463909f2879412646a904911864c442ca859d29ba41e42da93012d7a3c446f888d31f8e17849d688bd1e2e35acafa88c5264e46546bf8ec51dbe58e4ad788c725ce4bec46884eb2b2e3f3c840940f23853f1e85288d31f8e3da26bfc8bd1afe4b9c97d88d1274a4b928cad6bd214a465417f934320665b5c4685079a092230cb5e9301214a41e46b59639118a3b7c92495f527fa4c442ca859d11aa1784b8894dd2a9a424498790332222234c2b482f905fe466c4635049a60236327b4cf692bee1d32980d3012cfa35ac4625301a602235480a88c3158a53fc9bd944920922bd499c9515255e237c694900d1d4e55b446390f1280a1e1c55a8acd1ad64e0a980d2bd2cfa498c3d088d4a62335ac98896bd23ae2314b3e930124125a8c0b485c90b965c049d688bd11fa3eb496c8ea126994826462967d2cc54c06462967d2cc62314b3e93112d7a475c85296a302d217242e593ad117a23f47d6820126021f2446a5311ad7a429498892091ad62314b3e958f2dfa4414a0f88c7117a46c447e88df1f5a56e496c9332adfb23140f98fad11fa507c45e5105ad46475ca0f88bd021623f42e491052df9563e6b588c52cfa598a74ccd6b249259f446251d7a3ae405474c93392d7a235446f90f10ffe563c85d4e999d3235ac4624e99a3ae4054b3e90490bc223528ebc8d50bc2363446150a5a14a230c8eb8d8ca837204444494bf283551c63c3879311be232433b94711d3246229ebd3d711894e0e461911716fe2b1446494ff26f63ddca4b8aeb25022b9c9c18b4d16b240649df88d1118e23544628b3f213e3d1445e8de5240a5c5a852d0a51ad62312852d0a5294643bc463955f23ae58bca28954d1be2234c911919f11aa22f478b96292e165c14b11915311a1467e87788c723ae557ca51919f2c5e4824a289365265a428c6ba8199249e57dc8cc8e5b1cbe23549818d6f244622f4ad78fcb2586234c468938721e2248c1b6837304923f3c75788a525064ec446f83e51e22453c7d5926925d244b4aeb94191b5a49146fd8d831b861d1c18b8f052261514699c96bd11aa237c3d09199114a4e1ab17d4a3233e557c91188bd23e643bc46395af23ae3c5c6b593fd2a9a3a84b1495f52c7258bcb8585c91be2514446a859d11a6537449197052e364be4ae290a1217241d297cd3391bc6237ab8dce790ea542867dd90a12e36460a877d19f2946475caaf88d50bc236648f990ef25f217242ce94dd217a43347e795971b1a36cc46850bda33e528c85e88d311aa1784aaf92f90b9216748779223117a36648eb867711be51d4b3150cda3ae235497c8d6b0bc2433483791c309d6) (ReplayFast.packedGroup 5 0x45f8d6b118a5b5c85288beadaf5b5cb4095ef270e1e8446a55ef91ba57bc45f9015297e5b5c7ca88111d8e3dac3e488d49d8f3b1c73c8752a02b405481496d6a02b232446e8f95202a56d445e9133118e5b5cb4095b5117a22fcaf78e7f2e8e1d34b1c8d8d247e39743998e8d2112577c81d56d7917e5b5c46892bd214a37b446e56d7a14a2374b6b88d4ad0322fc46190a51f2a40546c652bda14a4af480a8f94a57b429446e88d5257a3e5440897472d0252fc7ef8f371bea48ac4614df59bea4e1a95ed2bd2d02481c6fc88c9214a2374af792591f9e2354aa3941d22d2234c46f92c11186429446e95ef2e5a178446393e31fbe3c5c85288dd0f92480c7af97109bf35a0490388c3214a2374af78d6b118a37e49a2900f1fc2235493f9547283a1d3446995f70dae507c8ec87c91fbe178445e88c723063eecad5824924f6227c788914f1d92237c1c18e0d25324cdc9908dd50e8e58c48c892fead035a046b588c4ad03429446e96812bde565cb9a90ed1d5a4924b5188c7271a378c46f56a3ad463f3c4648df11ad63c5c98a900703be235485288dd20761f247ef914b0c9a5584a9e88c29be32324b5190a511ba57bca0f8f11229e37c42dd85bf0b6a234c7bd88df271a23547ca927f1d4a50748f988c31e2e4e828f9d0a511ba3f7c435886923e63f6c7c88e3f248a19cc9ba8ed4a2975a8c85288dd1f2a3f7c75288690c8e452ca2c8fdb207d3ab692490ed2d025cd4acb8ead271a429446488dd2bde507c45e8fcf1f2a1d34ba38e5d289221ec46a954511a65c44461803d02024ceca3f8f1727415c4685288dd0bc25c442e485930c86192cb6c5449a14a3f7c46a4eada14a237475688dead03429446a8f952d02178491588c2ad03429446a90ed11925a048b488dead0343b44649681289223546b588bd28fa3b6485288dd0f924e9c4698f95101e2cfc75793b1277a525cad98fbd11863c5c7c95497a14a237446a87c911923e5440794972e823f7aa4bcb7f15ea2324a4b8f0f169e2d648359779118e46c485288d51f2a23743e493b1274e30c446988bd28fa3dcc7b58eab101e53fc9bd8d2711862b14a028f931eee2ad40448a2515d62b348638f032502502c6b98b4b23de41ec80c91eb277e57bc8b48e4d255654446be94bf232646e460292a11852409472893791dd649e47628f7f184a5194a819599254a307c8e891df1e3247947c48cbd1972478a757c8d5214a23743e4878723063abc9c34ed9a14a23743e48f6b1ee63e5445e8ed901023b1c98a941103363c4446393b10f0e38f2a3ed0a511ba23547ca880f0f925a8c08088c30f42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000201000000110020010020000000010001000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000201000000110020010020000000010001000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000201000000110020010020000000010001000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 96, 112, 149, 160, 173, 184, 188, 216, 225, 256] 0x10000000201000000110020010020000000010001000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
