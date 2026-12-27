import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3345688d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x134838)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x4f01e)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc0d7a2f2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x129822)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff3fc)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x122814)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e684ce)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x148689510))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114621440)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2744a815) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfe5f525e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x132e5e27c)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12b8a6)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d673282)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1f61ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdfdb836e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2844f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11161b434)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc4581300)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d84a)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12a8a4)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ee36270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x123816)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x134e624c2)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf3de0258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbcd722e2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x126645274)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1428d4)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12e82c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x10616d) (leaf 0x12c651278)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xea1941a825)) (.fork (leaf 0x1722844c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1318b2)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1408d0)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104147) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x115623444)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12222408809)) (.fork (leaf 0x16e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xff5f73ec)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc9d8c240)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x133e604be)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124e42274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3b85f) (leaf 0x144858))) (.fork (.fork (leaf 0x109145) (leaf 0xe0dba372)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394568a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2744c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13be70280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x118e2a26c)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xcdd94242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11d88a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128649276)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2844e81d) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14266)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x141e7c284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4688b1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x143856))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10fe18268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5702e)) (.fork (leaf 0x16625449883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf8dea25a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e80c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13c8c8)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19623c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11be3026e)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xda19416825)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x103e003fe)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1386694d0)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14620c11803)) (.fork (leaf 0x10e195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfedf63ea)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x120810)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f4bc)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13e2444788b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10a60d418)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd7da8248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13de744e6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x146685286))) (.fork (.fork (leaf 0x103145) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x2bb))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11f80e)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11fe38270)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1622b41882d)) (.fork (leaf 0x1762744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x117e2826c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x101dfc260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x121892)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf4de2258)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbdd742e6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13b846)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c440871)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10d613266)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14167b284)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a432)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x72064)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfadee25c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb2d5e2ba)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11de34270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x105e04262)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da394668c5)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xffdf83ee)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcad8e240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x11018f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12c828)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x125643484)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1338b6)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd9dac248)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xeedd63aa)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x121e3c272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b414)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x141852)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11e23445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1378be)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x102dfe3fa)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xced96242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbfd782ee)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12964b276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d284)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x5602c)) (.fork (leaf 0x12e25449883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc157b2f4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c848)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ee3cc738e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11b62f26e)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e00260)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13866927e)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x20220430841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2ec5a8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x12620c09803)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfedf625e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc8589310)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13365f27c)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf05d9256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10a60d264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x124898)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13de74282)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x145e84506))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b924c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x111e1c268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x79072)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc4d82302)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d8ca)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb4561234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11f637270)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x106e06262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x123896)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c668cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121812)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf45e1258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbd5732e4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a88d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12422)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdf5b724c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110e1a268)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e8ac)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc357f23c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x12ce52278)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeadce252)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb255d2b8)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1388c0)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139e6c280)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c124e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba354668c5)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xffdf825e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xca58d240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13466127c)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10d18f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba56d236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x125643274)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xd95ab248)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x63e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744c895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc6d8623e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee5d53a8)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13be704de)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13783e)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x102dfe260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xce595242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12d82a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbf57723a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x128e4a276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14426)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x141e7c4f6)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12be50278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe9dcc252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb155b2b4)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11c63126e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x131832)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd159b244)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140850)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x101147) (leaf 0xe3dc024e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17e2ec5b8b3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xff5f725e)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x120890)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x133e6027c)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13a8c4)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13e675282)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x105145) (leaf 0xe0dba24c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13583a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa25449815) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11f88e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xeddd4254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb5563234)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x139842)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x720dc1a833)) (.fork (leaf 0x1b62744d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11862926c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11d80a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13b8c6)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613424)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c59873)) (.fork (leaf 0x1f61ec3986b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdfdb824c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4d897) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11161b268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x73066)) (.fork (leaf 0x1aa2644a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc3d802fe)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12de54278)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12a824)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb355f2bc)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd2d9e33a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcb58f240)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x134e6227c)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbc5712e0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x125e44274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10c611266)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12581a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142854)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2ec568ab)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12f8ae)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xc758730c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13e84c)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19a2b44680d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12b826)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10aa13) (leaf 0x109e0c264)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1418d2)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe7dc838e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728e3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11a62d26e)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcf597242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4e01c)) (.fork (leaf 0x1a228448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc05792f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615428)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14267d4f8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d2778cea714e53bbe7538a709d2f3a5c5354eed9d2e29a2775ce9714cd3ba674b8a649dcf3a5c5314e9b9d362932772ce9b14953b8e74d8a489dc33a6c5234edf9d36291276eceb314793b6e74e89ea9db33a744f44ed79d3a279a76ace9d13c93b4e75489c89d473a8c4dc4ed19d4626da752cea513553a6675289a89d5f266c7578e9913193b3e75789889d9b21f42344ecb90fa119a764c87908c13b1e43d82249d8b21dc1074ec390ee0832760c87701bd3afe27388670c713af629d853d113d3aee446867b0fb21ee275ccb750d162dda75bcb571cf22d6275ac5ff0c02180c3028e710d821b1444f4e95829e2212747c06f00d13a464e089c31d3f128403e888a9d37290473b8a429d2f297c5308e93910a03c407988870ae2223a750ca4f118e2942753ca6d1cfe29ba756ca2f145a28144608a069d673acc50d8a2a9d673acc7568e9d13da3aac4ef8ea7139e3a8c4df8ea11d263a5c74d8e9f1d223a3c68c8d17129d3a3e747895c9d233a444b54e9f9d3e25d274dce9b13053a5e74b89929d273a4c4d14ea19d4226c2756ce9d1d563aa47518ea51402280c4f889eb13b627744e989cb137226ac7568e991d2a262c4c6898712f637ac4bc4ead93363ab44cb4eb39d3a3aac7548a17143228145038eb113fa27ac4ee89c9138222e44e14eb1940e28144f788bf13e13abe75789771ce625e2757ce9512f53ab628b88809d3b278473e89e29d573aa475389cc9d533aa47558e9d1d323a544ce899f132e262c4c6898712f637a44bc4eab9d4a26b2754cea313753a9e7538ea51d4226ba753cea313793a964d28e7b134d3a8e4d98e7513693a867498e9d13413a4e74b8e9313213a5e74d8e9713013a6e74f8e9b12e53a7e74f8ea11a2e34544a64ea19d1e256a74fce9112d13a767498e99131d3a4e74b8e9312fd3a5e74d8e9712e13a6e74d8e9d1a2a344c4a54e9d9d1e256274dce9112cd3a667498e9512f93a4e74b8e9312dd3a5e74b8e991a2634444a44e999d1e255a74bce9112c93a56749896d1d2a3a5c6878d0d12893a5e74789529d2b3a444b04e939d263a546888d0f128d3a5674789549d27258c748c87b12bd3a3e43b89509d1b002447d800a9d17002447c800a9d13002447b800a9d0f002447a800a9d0b0024476800a9d07002446f800a9d03001445780069cff001445680069cfb001445580069cf7001445480069cf3000445380029cef000445280029ceb000445180029ce7000445080029ce321f443c889a9cdf21ec43b88989cdb21e443e88969cd721dc43d88949cd3002c43a80089ccf216c0054e6590b2002a731c85700153986402800a9cbf200c0054e5d8f22002a72dc69b000d396634c80069caf1a5c0034e558d2a001a729c693000d394634880069c9f1a3c0034e4d8d1a001a725c66d0005392633580029c8f19a40014e458cce000a721c6650005390633180029c7f19840054e3d8cbe002a71dc65d001538e62c280069c6f160c0034e358b02001a719c57f000d38c62be80069c5f15ec0034e2d8af2001a715c577000d38a62ba80069c4f15cc0034e258aa6000a711c551000538862a780029c3f15340014e1d899a001a70dc4cb000d386626480069c2f131c0034e15898a001a709c4c3000d384626080069c1f12fc0034e0d897a001a705c4870005382624280029c0f120c0014e058902001a701c47f000d380623e80069bff11ec0034dfd88f2001a6fdc477000d37e623a80069bef11cc0034df588e2001a6f9c46f000d37c622280029bdf110c0014ded8882000a6f5c43f000537a621e80029bcf001c21d80049bcb001c21c80049bc7001c21b80049bc3001c21a80049bbf001c21980049bbb001c21880049bb7000c21780009bb3000c21680009baf000c21580009bab000c21480009ba7000c21380009ba3000c21280009b9f0024211800a9b9b0024210800a9b97002420f800a9b93106c0044dc7883200226e2c4010011370e1d180089b830e840044dbf873e00226dec2e7001136ee17280089b730b8c0044db785c200226dac23d000936ce11d80049b6308e40024daf846e00126d6c235000936ae11980049b5308c40024da7845e00126d2c22d0009368e11580049b4307fc0004d9f83fa00026cec1fb0001366e0fc80009b3307dc0004d9783ea00026cac1f30001364e0f880009b2307b40044d8f83d600226c6c1070009362e08280049b13040c0024d87820200126c2c0ff0009360e07e80049b0303ec0024d7f81f200126bec0f7000935ee07a80049af3032c0004d77819200026bac0c7000135ce06280009ae3030c0004d6f812e00126b6c095000935ae04980049ad302440024d67811e00126b2c08d0009358e04580049ac302240024d5f810e00126aec0850009356e03380009ab301940004d5780c600026aac0610001354e02f80009aa301740004d4f80b600026a6c0570009352e02a80049a93014c0024d4780a200126a2c04f0009350e02680049a83012c0024d3f8092001269ec02f000134ee01680009a7300ac0004d378052000269ac027000134ce0028025000d34c60028023000d34be0028021000d34b6002801f000d34ae002801d000d34a6002801b000d349e00080170005349600080150005348e00080130005348600080110005347e000800f00053476000800d0005) (ReplayFast.packedGroup 6 0x41466b78d690319413e1ed904da08e2232825c3c5112541262ce8882a08f20b41ef8892a08b14b4738504382ee05e4735504190521e5440d503f9b0e39ba81ec64b03b6220a81dc50910fd40e645d8190a06f220c087888301a6057409e50358376034c0c9503387c206fc0c75031911a0e04178832aa05f0d3c1a88e6ea05b0c241838e6aa0572224131878f110140a635f86c91ce1409e445867f0eca1b5c414901ea04b22441248888a047222c381892f0e09408644085211c1a147280fc6ff111540763da888ca03706ec0da5019835a06cc6bf9017837a39ba80ac0790151404e0ef862ea023151c2a4889ea01f1f6c3eb87d50fb239c42a08543113d403664987dd1929402e4458e71091e3c5438250098eba245c3af4e3f9c7e397444f5007831a22d40c85005870622427acc0d51eb1400e1248372a00322441ba88e506dd3c2e785836e9fff2c040e28b029ffb124c2814ffb8b6216b444f4ff98b5e16d444f4ff7910a22247d483971ef209640a78da51afa39ba7e2c5890ba618ba70fc8451092223c79c88869a6f34dc69c8d351ce600cc01b8d451a8e00d470f8fc51102224c4418891110a21fc79f840f081a1dac26986471fee1e3c7d44ff78eb21d6c34f8e0b111239b47bc85890cb618c27fac5cb0b923fce34f8e6c9fe31bac7f84e439c863fc634f87569eeb336466d8f751062222a7f7c60d0c12227a7e2cd351a6e3514019887f006a220c440864709a2387c4348fed110e3f144444fed8cae17343194feb911e0e441b94fe98c8e18ba7f3c7350e5e39c27f2c3e705253f8e2b187be9fc3232c0aa4e1f910a34e469a8e1f1a8e3ea44484fd59c4a39b27c6c25d11113d8655b8acc9c8f2c040e08b029e97221c2b68f4a9edf1c7448587169c3f34dc01980351c3e34e46a38d45006e39ec69a8f6f1c8e220c4498f6110fe191c7c68e27110e221444488911f0e0e5c7e3830b05f6223c4288fd49fbf224417d83911f8d3f76383888a9fb712d47058f2c9fb338247108e6c9faf0bbc7a84fd39fa622427eac68b0f993f4e17d8fd187263f1a723c87f11061dac4408f851106224c7b0878f110e221425c88891c8e3d5c44388510e2a1a2c7c388909c8f223c1cd815504be0cd47e34e439c86391c3584e1f806a220c69b8d39110a387c400889106e20e5c4444f6586be22727c9cf931105387e7b788870b9a00cc43f80351106191c01b8e7b1ce62124440878f09a2195c25c8fcf0be2148c2958e711ca2387c7b24fcf910e220c7138f930bf13f362ae85549f9722441b688ef06e13e5e44883911f2d3f26174888c9f8f0db44484f6d99863a1c6624f6f911222146a28d371a6a3dbc4658f6c9f8b22147e288cb02aa0e5c4484fc59ef222427e1c2ef07913f066498c950fc61f947384fbf9ce219e43834fbd8f0e3cb27ddc8151252206a7b0cf6111213ee625d88809f6f2fac6004fb598b23a1462d4fa799ca3e9a7d9c2fb077d3ec647483c69f5f17ec4434fad85de0f027d5c4dd10ce18ca7d4c889072e0972714ce2919dd3e9e7148cec9ef73dec4454fa58fae1f5444f4fa389a614127d0c3c911b20efa7cfc7cf111d395e72b8e5b0d5d3e7643f864709a214127cdce4d1c9e1aba7cac2091f293e6627884f50a453e5e174836c9f2b1a0c4464e2f91061674717859a9f1b3e344414f579c2e3d5a7c9ce351c6216627abcf571ce1389e71388829f2322241c8825e9f0b3e1443f4f8f899e12227c6ce371c6616627c5c8e1111a1a0c7624f898ac639c27c3c889072e097a7c2c76b1ed53e0e1ee817b07893d5e7ab8e590d5d3e061ee83c49eff224c1fb8f509efb1374433875a9ef70a5c47082989eaf385c7ab4f79910a0e5c7944f7799260d4c64a4f7599b20fa466d4e2999d23a246754e279c4e38a42cc4f738baa174c7364f658dd23d927b6c8851eda05527b8c631125218da7b7c8851e523db61cb88909ebf3d7c43f4f6b90fe191c26885029ed3135c2814f678032020a70fc5891c3e166a7b2c6e71cd93d8e0ac88849ec31fe4400888d05de0dba7afc503121e1402763cec71ebb1a2c4474f5b9c3639c27acc32f11c20cc27a8c89302f63d427abce551ce13d5658081c316053cfe43f86471e7d3cf63fc88011e7a22327a9c67f10521ed2784cf0911153d461ec83c69e9f1bb42e884d709113d367238e6c9e97211c2f84f4991123d1c471825c9e8f09844444f458b9a224a7a1c0dd0ad222327a0c3c311253cfe43f876b09ba140a79ec2e906e53cee446832b0666361c1a78e6e9e73221407783931d2939463898e510e313cde44388490be13cd6077833c9e6720bc4094f318ade39b2797c6890e253cb638d89310e313cae42286cf0e253ca60a988849e4f20bc41982929e4b1e8c3d28e6c9e4721144494e4b9c9639b43d387a50f32224c44683d707813c86283887e9e3f0bec78ec3f7077d3c6e3bf8785113d3c661fc8855110d3c563918f149e2f0a041418e6a9e133c243818f158e4e39c2789c50b10fd3c464438893077e355c0d64f0f8d9a1b447364f0d910e06dc46681b29e170bd43d0888c9e13222c37f8e550e053c1e13d82771cd53c1603780a89e0709fc13e8e6a9e031b2c3ad4eff9a16346a75bceb716c53bf675b8b609df73adc5af4ef99d6e2d7277bceb716b53a9e7538a789deb3a9c53b4ef39d4e)) (q (ReplayFast.packedGroup 6 0x2e22779d07d172d3ade75b8ef3214e2d1a779d08116a93bf677e8ef3214e2d12779d08116a53bee77d8ef3214e2d0a779d08116a13be677c8ef3214e2d02779d081169d3bc67788ef31dc6295c7754ef1a0ea2a0a836d06d1de23ba47708a54a0db41d45404ed59daa41b47488ed11d323b3c84151a188b63a8c43f519f8602223c17a879b1119467665c90991975466e3c78880a1170f641f583e72115406680c8886a33339dc08c80e9019942d6167888b105242d28cbce75091e12228cace75092e12228c9ce7500da01a2807c867213d416e73a905aa07306ec069903920693f0e44983d71f853f3673b8fcc9eb322341a88f58a0834104449501b910e039480d50118faa1f5c808900e9ffb21fc26a8ffca32339d47c7518f908a223c424884b1e6a221a7cccf9911013d3e73a8f4ea31b224c415879d10253c7e78f88929d1b0e5474682dd081610728c5c87f0a0a241478951898eae24543af51879cfe0d44073815d01aa04228c2c8830272230c09d51839cfa02628c0c3c7112545fe1df8892a2fb0f24449517b867a223a8bcc5f9110d45de2fa8886a2eb17dc44351738be6221a8b8c5a3110545be149888aa2db39e4337516b8f6e22328b4c7d3111d459e3e6888e9d133a2442e51659d021a728b1c7d1111d3a2e7458416a2c302b443f515f8a0621fa8aec50510fd456e382888aa2b31c0444551579f7221ec04051559cf208028a9c70311153a167428792a2a30cac446514f9cee03328a6c2911115452e14a888aa2930a5c44551478536222a8a2c2991115450e73f8586a28339d4034513f814e21fa89ec0a910fd44ee055887ea27302bc43f51379ce600c289ac155110944ce199888ca2630cb4446512f86622232896c33f111d44ae1a3888ea2530d1444751278686223a892ce7f0211448e74383a4a2430544442511f827e220a88ec1391105446e73d8058a23304ec4415117827a220a88ac3751121444e1b78890a2230dcc448510f86e22242886ce770aa9442e0d88886a21306cc4435107835e221a741ce8303dd44160da8886a207096c444510186ee224287fc7b9111943f63dd888ca1f7167c44150f98b32220a87bc5a1110543d62cd8882a1e71ef444650f19d1621c2877c263111143b612c8888a1d7205444950e99032224a873ce8d10e543964088892a1c71ecc44650e19036224a86fc817112543764098892a1b70f0444950d98a46220286bce75091143562938880a1a7147444050d18a4a2202867c51f110143362908880a10f3a3420e4ea3807a117c4414ee39dc63a8c51b8a391d5a220450d8a211416421c4f784e913e13a8e50d8ea2a19730647f38c1aa193191c7e250c7826e220a862c241048e39aa795c221043e3cac44750c3910a04640748e94a18321fc22c8f9ca17f1d54499875aa13722441ba837310d6239c84d4f539ea6223285ec2f31cd542ee448837511ce0dca841d08313313a8e7518a249eeb3dd466f50b99eea3372748ce91138941b683689d4a16f063c4648192a16b222c169867f0e0d41a673a827b20d142ce5808607160542c660c8729183542be580860b160542b63c38880a1571dac7f887570d4239b2854d02504861d5a853cb3d1d622cea852cb0f16222c045818af511ba2bb2851c5f1110d42864258845111e087c1a3509f89ce18b284ec6410c5d426e8128754a1330e64444509781de0d1284acf170795424e44381b520e60d146b0902ea123055c442508f8cae2202846c7250e42227a78ecf1d1125422e40b86cf1115422644381b903693cde44384b91e6d3abe1cb810f06f13b7622886b09d63196c4404e9d897214727d0cfa111253aae7a190069d5337ec70186ae9d670a94394888a9db3097c4444edb8682223a74dce73088d3d0e06d8f4311053a5e36c86d51cd93a9e5e3827517913a863ac89370ea942168428ea11d4e3a5c7728a5d1d363b6c76c8eb31d523aac74e8a3d147e3ac476e89f113de28bc51689c11386027c277887e9dbb27244ee8edd13e228bc4e9850f11013b764f589d913d227fc5098a1b144d3b6676c89f91dba3ab45074edb9dba3ab476d8a1314523acc51f4ea1a0ea2a1a842ca9b153242145448ea1151542167728a591dda3bd4752d07515093b967728ea51d4628a48428edb14293a9651d8ea314362892751d0851422283c75890879dae27d2842ced71db227ea76bced7210a421c7518ea521063aba843ce91138d421683689d6a10722244428997008e2652840cb491d062d2a83fcb831d022e1283ecb91204a2e4a83dcc4f0f12313283cd079111a32c43fd8caea0f332bc8028cb09eeb3dd466d904719b13dd64468f7519b6413c66c4f759eea224a769ccfb1d1633f283bcd031d1a341276dced913fe3b6c8368eab13b53b6676c90771d223b4a83bd06d13b13a464e08e9110fe01ec4e1507594f641d453d858d14f941d64418a7d022e224275cc88916ee2dd475c8223111d41ce0d68886a0e3039c0ae8156a0df2c040e98b02a0db27447dc89d2a0d728b4517854b0a8a39c2834c07100d1419e350876b089e1ac26bec885029e35f40a950658ed6116434f86b0a0c702cc73750618d661ae422b8e4d1ce1417e3b9876f113d4176649835d1929416e36e84930911416644687b9125e1eea82bc6fd11154156449881112722062829c1b7110d) (ReplayFast.packedGroup 6 0x43d46fe90f6a56731ec958cc8b19354abe7598e6ea55b46e483d8e2923763bd47d38ee2a5570d2c44e52a98c0639c2953cadf15e94a962d990f8a227444c4484f5b910212e438c8e511eb64362951c49d0e114a8630184b122e94a7e43f84550d664a04701890320754a7633d86bd0d694a6e24890d69c67407471990f2a533112c74d50d5a1aa242c86652978cfe37fe3588dff0d713efe4458f091e2a12747df529588aa14b481d529391220e048005291910214ac25790d8a51f0f7486d4eaf87023aba946c88b0cfe20f480f528b88b21fe43585289896a435a943c87f0eea116443f849f0c9e457a942c3971f8d4a0e4458e711e2a12748ad504d87d64132940ce031bfe457293fc88d247a4932922d245110d49f604d809d1cd549ee32092610c7149e644690fd247a37ec70090f8a213442c4659108a4ef15b48bc511f90fe00ec05e913aa23b220c88e88c5223d49d60878fd0a4e7030405f889ca4e320a4449904f02f6412a937c62d123e18ca936c18102fe482a935c44f1d3549a681e8632a4cf044c7355265911a227c7d287f121fd498e7e98884a4c3162c2c48e6ca4bf114474d50158072405292ec0cf24b703ac8a75259819e042c8a74e199116125441e92529c1f383c70c90d8a4af223441e867f22d549562c48fcca4a7222c33f9204a4a321fc24d852b1e41493e273887f0ece126c29586471e41493644690f321fa19ec2b28e70a4971e5c3cc8e6ca49319d48b65247821e220c320858d0c6d4916256860324873ebc48e9174a08f411c1eb90dea48335146a49138a47f39ac8219198a47b1f643ed8e70a477043c441858d1fd148e68cf82e905f6223441590dca4670eb49194e9f9d3e21fa91bceb10c653f864428fe11e5148d61ee9233a08e4372889d11311a6440285ec2f12179405643f81d7202948c60f281e7113948be32a863d1ee148b601c809d021a44da915c89307ba06048254f839f06224a914c657110d489e0c281831cd5489644983d902fe436a911c20522a94886758862ca43f195431d8632a43b078c319521b860a0c0c7355219a23e485e0ae81611cdd485603c916ea4270f5c1e55047a08e0fa4446521183b63fb2907c4df21ad483616c87771115482e125824d1cd5482603c888aa40f1e743cf8e6ca40b222c3b2901ea40721fc05b807522c1480663a8c869d2331a46228e90a3ff307c61851fd97ea303a8fdcbf5181147e65e68be2a3ef2e8c5db507f97462ef2840d08120fd41d65838b1aa34b2c1c59051ada3462bc277bcadb15e13bce56d8af69dbf3b7c5664eef9dde2aa277cca8f1551429e7778aa2a3632a3c55151b7a36a46dc61951b5a36646d461051b3a35e46cc60551afa35e46c45fb51af9d7246bc5f24eb99d72429c5e74eb9a0fa3ae45dc507da0fa3be47798ef716d941f683e8ba49df346ac77c91ad166546ae8d491ab163946a68d391a91611469e8d191a715e5468e8d191a515b9468e76f91a3159d3b7e7738edf15713b9e7778ee715493a3e73a8d231e063a3a777ceef20ea2a4284ec10f023a42744414f3d9e7a22427c7c6e9092239d42e384b51f1d47d6437846ca3e721b425251f183d2038a7bac2df04313b4e1ff8216a0f310541144ed78826084a772cee51dad41b67728a2120da41e451a4eef9dca3bbc7698a229edb3db47ba51bd9eda46f28dcd1b9237947be6488ca0a3db323c65051eb9922327a8f4cc8f193d479e6378c80a3cb31bc63f51e3987a3a628f0cc171859477e60a8c2ca3bb305c61551db982a30aa8eccbeb1805475e5f68c00a3ab2f0c5ec51d3978a2f628e8cbc517b5473e7708bae9d6f2c9c75b51cd96523ada8e5caff1625472657e8b12a38f2bfc58a51c595aa2b9a842d0851589470e8428ac29daf28847774ee59dca3b5c4fb4ee593e6283277fccf31dfd3b8e6788efe9ddb33cc67b4ef599e233da8e0d1c115593a968e08aaaa10b47048428aae9de33bc454951c1a3823a9477a8eed1dc63b9452d51c19de22a5a8dfcef115293bfe67a8efe9c53339c7144f7599ae3dd28deccd51ee942e666990b8a377334485c4f6d995a3db28dcccab1ed9420e6549082a0f7329c8414ecf994a3b3a74ccc4b1d313b466248ed09f6b311c7da907b18a53ed67da8c5ea36f30748dacc0723672fcc8d8cbe1235f2f2c853cbb51d7341f45d04ee196e63b82774cb711dd13bae5b78eeaa0ff2dac779507d9dee41f483f8b691d722de283fd07f170d41f683e8b949d6f2ce475b4efd966e3bf277dcb351df542065988ef89def46b477b9081165e429c59f5081a1022d328d6cb1923572c148d4caef234f2b648d2cacb23472ad476fcaa11dcf41d45464eef946641b283ad07920ea3bbc7738a5314623b7a83ad07514fd41e650f8ed393e6282276ac9871da941de4c28ed49dff3bfc83b8ed31a0141de83b8d089dff3bfc83c8ed319fd41e683b8d069edb3db46609079196d3db67b68ccaa107420c65f90791969420e7b68cc89d9f3b3c65e907919653b3e7b68cc69d333a6483d8c569d333ed46314ed19da241ec62a4ed19f6a3182748ce9120f63142748cfb518b93b867708e911d722e02748d07f171d3b8683e8b9c9dd33ba47708eb916fd3b8683f8b8c9dd341f45cd4eeb9dd63ba475c8b7c9dd341fc5c54eeba0fa2e62779cef31dd63ae45bd4eeba0fe))) (q (q (ReplayFast.packedGroup 6 0x501e445820727f9501603c8e9f2409496e08c925aa8071db43b29148a7df13b49f754018b9a4ffe424881ca7fb222c8a388b722954fee6d5826d1cdd3fa69308fe8a7df37546e893eea7f3195c85153eda7da22329fbc889110a010c1cb8f8d1a9a3de29fac88d10521e549f653f38c86127c8af4e9f80f63a7a9f8d34f1cf639ba9f7c64124c218ba9f6d16b123243ca9f5c5cd108e20729f4ce7b1ce14f9e344916ca7cb1e7492453e3819e4f860eb818aa7bf13743b58756a4931a7c92453dd8b1a44429edc27111394f660ef818aa6932234736920726914f5e3b6876522dd4f5634f916ca7a7139c44053d190fe116479f53cf8f2a4f36422881ca797139c44053c989d222029e3c6b91bfe396473853c589c24a229e1c89325ae1b8486f53c1908e439289dd13d1aca44ea822c52b20894efe44090cd121243426c2c18b1b0a063a7d6c89307ae3eb2915c04711114ef644993bd061248ac81653bd91260f748c0917d02fe3c0a915cf0324554eee11188889d23286c772531b87ba45ba8cec88501ce057489a5159a40e492299cc88b26724562956d2ad233a4c6a956c88d233a32348f7938325593bc69848a9f110a220c54592ff1de22a9c55d52dba33a4b6a8f1d19d25594b5696a91e2a0ef41dc96a8e909d9f46747674fb5a5aa3ed28dfd309237d42069699080a0fb4c249698ed520fa2ef2775d2d31dd546a69848ed523522c82774d2d31dd1473e96991ce9d4b4c2475253b9a6123bc2777ced526123bba8e0d309238146be76a92d3261246bc60451ada6123b548d651a7a6123b548d351b39daa4b4c98491b29d733b5498492d31d722f8a853ced52612429a8d5d3091daa46aa9dbced5261246a458d4edfa6123b5476f4ee7a6123b547734ee5a6123b5477251a3a6123b548d18af6a38b470c8e251b9a33a46e27b6d19d1ed946f68ce91bca1074674841507ba33a41ea8f3d07723cd479683b91e49da34b547684e99a5aa30fc74c53b5a0ee31aa9d9d07718d94ec626a84d91cd94ebe3bd90f09f2b1a047ca888aa75b03b48a753ab911a39bc81782072261431e8638d45222d4ea644793a781de44129d2ce47161d4e8e30c86171ce14e8689c88b122c1454e8ac892b22a54e7e1c980eb1d2943ae41490eaa73b36b4737539b910645c448c9048a73344844698f62a72f22441cb811b1f8d4e5658081d116054e4e111871ca723224c2e6884921c94e3e2588716a71b222c1678f7aa71728bc2998a2ca7133d0c2b38192a70f17347f68657123e18b29c2c795247a43f2706ce0d0e314e0e64d8c9d201a321464453818cfa39c29bfc64f21e94df6649934f19294dee76a9309153e3b7a9bcc07900f6407a9bbc6a126eb1d943ab537390fe44ec45a91389d3711942248e9aa6e301cc0de8192a6df03bc848531787ce4c5a9b6c6310c6a138c7b9536b97662f5c9b4cbbb26cf2e7c5d3536597a62e7c8fb5363a33a323498c91ef237a41ec9b0ce2923763e9c9ad5085a2e624848514ead8cae172c75653598fba0d6c447535f8c8e01e443f51c3a612470c9af8a9d25b24d64842535f9d4a421296cd2ff151141de4488c65233e319a984ca4f1e8629428ced19d11213b5676a930910fe117483b52d3a5a64b6444552d59886310496a935d8efa21fa9adccf91dfd4d6677891c0a6af0e448bd5355910600e41c0935381b2431a9a8c0411a6e44da9a7c7ed0fd639c29a6c2d505ae22729a5c2cf058d4d2633a901ca68f13842728e6ca68b39647278714a5c31d9497052a1a542221a726ce551c9a1c729a1c84910aa45f29a0ce591c9e1c7299fc76d059e1d726f5cdeb1bd2434a99ed0d91bea434a926c88d1ce2493433d8e5b0d714a5643f852d08aa4a54481915ca67714bc298889ea52b4a5443f5339920a3f7299bc8810a5612b486c53359a6e00fc89b5333829a052c894519189664642998c7fb200b4014446532f840a4cb2729c6b31ca61ac2996c21f22a94cae1e683caa65314dc29a889ea64f362c73750eb8f2a43aa967d2cf0d714c9625c85fca64709ac737532187ee0f2a95dc07f25754c7e1bd889ca63b12e4389531b991a47bc9569319993632747bb8c8319114c5e03c92eaa62b322464b5313956205cc55953119602183c581530f953e46c2836cc0d18453ab625990a29dcb3b94756906ca61b0c74894530b82da02e47415309a0ee3a8c76a5307974e2eea982cab10b562aca981cc930fda3252980d1611a8644f297fcab102ca2aca88ec8831cde485c01d911ca5fb3c547b78f2d0d0e12bc7384edb911e3b6c4719128a5f7220c2b085ab21ed4be639384af0e314bde63b8c88a5eb184473852f391161a0443b8210a5e301cc0e390b6a5df3bd477152ed95ae2b7a975c0d903154ba61ec83caa5cf2c043088b02a5cb03648974e2ba2ea38ac85152e39fba385c80f52e18d0237fa96fd2b50e254b76122823f1cd54b6e4478c851eee47a46458c9b25594b665b28f9516cd4b5e42283fd111d4b56620920d18854b4e5b2868116cd4aae1a692aaa5a3155c8864f37909212e479b8e2b22e94b062ff92c0a59f240435b52cd8aca1f6c87152cb910e180493b52c98ace220a963ca2f145a4b1605b80bd1cdd4b0e2c68882a583181444f52bf97fa4af66088c26a57701ac8a052b98722440295bc04524594ad611091549bfb) (ReplayFast.packedGroup 6 0x324c64a87e527d154be5e38bc91d4e4c8aa96c829279d4ae644892b911a23f7aa95d4190ba65022a94d3471cda1a843ae5527a2e2240487b55258c7a192444f5523aa2e3aaaa08d411111554867408e70a7e3502c9f8551f83220634a648e9f22bd547625a90d2aa37219c7b993ce9e13222c784849b29c55046a088f08a673222c3919338a6af4d5c44753eb90ce4faaa8cc88f01de503aa15c8672855545e0df81b9113954562e285c71cd9544e5e3902917915446447839b1e693f062a085471f81543e59694c9165547068e08a9f154d4fa664993e919295436871893f2039542e82688292291542629c853f1ce136460c58d910319541e2688880a75b05dc17f93acaa0b01e40eb818b2a07235c0c45501897250c2a7fc4b9267953f616382d105962272a7dcda31b4e4512a7ccdb51b5e4512a7bc7650eda500c6d6916e9e0b21fc735927d1e093ece2db85c10b86221c44983f704f210347d94f35911e0fdc79a54f591263c0c94752b985f64ae28b5c88d22d624b487e4fd79fae224aa79c4df09c639b2a78c16302be2272a77c49321ad53b638989350e29460e737901700ee35966b2946b1aba460aa75cbfd193630446458c27292a507aa74ca8b1df2220c55d8abd25fe2a748d84f659d2e3d92a73c84f21cd53968588c229f93223c4148fc8a67319f499c54e39e2a39c4343871ca9c315b48b354df8cea4a2a9c0c88d105248f49c293f50ac64e02a6ec1911176064aa6dc0771cdd536637087870ea9535e58081cd1605535644591451176451a8e3c6570c59472e8e591c716022c0c57c8aed11ba2baaa69c7650dae1d82709d15d1c26457aa68c86b0c61398e80e8e6321fd479e5e386c717913bae7018df921a14ece4468fa5113e20dc8b55093a126223a96ad2d527653a6674c93b2a3cb3a648f24efb9df63baa752cea5157d47068e08ac0a7674ecc8f354cfa76631f2770cfb5183e30da8dbd07725a63b5498491b69dd33ba49698ee1176153367748baca76b3ba45d54fb59f6a4ed2768cc3b1da1532e42a83fd110d53260ed888303be194443f503da4c240f431c4ff7a7ee3fdaa45cddf2915486e692921aa83324a4a0c51599bb245629c2d3851119531e11f8277265d528e3ba94a2a42b222c1f39214a7870fdc9e153a99092221c42292d727514e7e08c939e9e6f3cdc44354c585da4cbaa61c4d10caa14bc86654c18b1a498a93ad275112152fe2df8495241d4976085925ca97b224c41487951025425e44783f7212d3a3e68e8e8ea92f0904a4b53c58dc64f129f2c6eb27c94fa61b193e8a4b70bfc92d5153a2a6222a9ccd399110952ee2dd848d0952435a756cead110d52e64478da51b660cfaa5bc5bf094e1234907504f90d6413c403904a9f173e2c97954b59d3e21e42514ec39f2a3b0aa59cf9510ee082a77cd1bf1df13d3e25b8f4ea9631d9c269875aa90716eca415085a10a221aa57c84521c147c68f8838aa95b219c9ef54ab9092437aa54c2fd05fe39aaa53c5c121b95296449902d21b5528e24f949ca943115435b549f9052224aa4ec67f107a1c22a4dc2fb111d43ae44986cf108a43aaa4cc845111d525e17e932ca92b30e4768549387fa4382a45d48b1119524636884b51e59523e0229136a437486c996548d9ca639c2a45d23d0aca45aaa44c55f2219521e44787d90d0e459aa42c2f705f239aaa41c49528593c063b38f00a90319fc945547fa5aa4792a3ed00d111d51eea2994511139518ea3190b1111548ae91588849abb35746b0818e9d8b3e547625479984651de9da8c351f6951d6323945aa8e71f9c64a54718eca42a2a37cab11ff22acaa36cab102ea2aca884d109110d51ae6b48d6f031d35966b28d6b031d51a643f8f2111fa40eaa33c5cb0b9239b2a32ce371ce1518e60c82ab18354e0e6988d2f258e21fc9c58880a6b722346388c77191a47bc8dc8e2926b63e9c8dd938320f55166a2c88eb10d61b9485f87871101518632b8880a8bf20e4878545da07a516e31889270c5d51662738880a8af3ddc7e0888ea8a32f1ca288bc8a8ab37e4738545397922f1c1378888a8a309cc44451ffa3fe41daa27c6e50ea951363548bc8a8974f7c7f9c6a11fe5512631689110c69511e26b84910b7650b29d0d3a110fd511695580b5017640baa21c88308b2194487a54419b6239ba6b3c18b1ace0642a1fc88715d642cca1ecaf516154dfe441845926fd50ee1f38079032950e683d92b3a7664aca838d07111093d5601d816102813ffe7ff8f551139405e0dd9016a86f09e41ee83caa86b45ec6d49128a02b21fc167887f013a4052a19c88d0ac64072a18c887267a38ac7ad542f8dbe1b8c736542d8dc612dc86b50af96022c0c8578613113d50ae2739426a63f0dfc98f50a5962242945758af4a85348f48b154278dc21e1c85f5041908a41029bac6d726e9509698892e71ce13d7643f876b08b245727b2c7670ead41766498c9520ba3d929d1cb0127462c0a9ddd3bb1eb94f3679293cca847351c6a5913ea7d30d4c1b0888f1cde1f8c9f45421984e326c61c8c8b1da2507e9d98c7aa83b0e5c74a541b8c8a1fd487852098eca4824a0154199fe21d5ca0bc6a11ee5409e03c9026a82b01e48a454139d3e0632a08c49b1ce1503e447839322f5503644783932251502e1ac87dd111d502627684eb1cd9)) (q (ReplayFast.packedGroup 6 0x324ca9f8c94ac8b16dc3218632ac87333cad9564195765732b1fcbd12ba158f673f9508a32f12a48cb563b9d7a48f2b1cd1b11ec158de0bf81811cd558d60f28e82ac674ed477d95b2a323172c8c8563197de56cab17c8d7220d58b62b687db0aca18048a1562ba3c2309cb14d47f292a4ac2b08cbd523b6572ca3f8bfd23d23044b085627831a230c0c756259ec22b82b11ce9928ee5582b10cf611ded587e5e38bc923ce1b0c44f51f9a1723e9aacdd59b23f158765d48bbaac373bdcacc5619981a585e5e895d117f158565e3826b17914d969b295d0abaf20a4aeb56139daa3a04a1255c395c2570ab08d42123c55816a0f8ccf2c09583e77d8ae1163e570e575943f15ea570ab06cb1f1df5582e7b08ae115e9582680b8194ac0f281443f888114364e2c8d656059916580e64d9601a0f64d828d5d1ab21014ac68f4941f2562478aaffc4550d6538966498e25192957f62b79488abf739b4a5fc4b5297d57e65cf8eb8ab8f571c44655f785a23a2aafac3ef2be70f448c055f1a3ee47e2af7c67327cd57b66ee8f15095e3ef2af5c72722a557a644982792af9579e068914eabcb114c296918aabc706640c755e19d624412aefc6871edd5776822918aa71f1c9c9c754ef8b9653baaedcf1929c55766ad3862e9bf737ec79054ef896e53ba946c49f2519483e24984b5241d4bbe7b690b925dd54b6367952ca6cb2ecc5d48bbb26c9414e0dc9052a323124c8c855d78cfe407aacec88d0cfa56728dad33928214eb606793aca6134b5c1fb90e09dab2c04ad58b02a5a715b47385077819e453a947c89304f24a3a7dace7d1ce13f362b78fcca6570fbc99555838fbe1f8444f553989b6113c8af52ef9c523e9c97752db89722144a765531911e320c6449530a37746ec7d351d78ece1b2cadac4d30f0e1d72a58c6cb0f0e52c2ad9d5b32b6a475aab0d5b52ac14ab6ada94cf255a4b6ca9c55a9ab6656a4ac18fb4a36f56ccac195a9236d543ead995832b52543c83b92d31daa4c248da8c309d6f56ccada8eb6a6b756d49ad55d5ab6a4ab29b1d5b526c54deead4958326f5574eada92daa3c756d48f151f9ab6647e283ed5a92b06543c83e51a9ab0656a48d451d9ab6647627dbd5b31f6d3bbeac18eeea35f56ccac195a92a1e46ba8d6d5832b5246b28d3d5832b52469a8d9d5b32b52560ca8791b2a14f560c85351abab0656a48d553b7ab0656a49db4edfab0656a476f4ee7ab063b9a772d5831dc93d86ad48f60a34756a4ac191a2a38b56a48e251c3ab52470c56a8ae89c5356d47144fa7ab6a3e9aae8d5b317cd573ead48ad2ab9b56a456855cbab662fa2946c77525195726449917d11b6436a954c6012551571e06c83d922a13ae6ad495b32b062ecc75c5361ab6a46f49b055c59c8e2baa712d53f1cfa4d3a710ce211c4a4072ae1cb0d15ae3bdaae0c82900f2222aadfc1c911394a662329298a34b469477d54a7912620aca53554381a2550aaded04d064219fc87955bb9b6a363473755b986420c948b755b78cfe55c2adad5b5111e33844298ce2ab6b3384a658ce2ab672f743728bdeab632bec8524e3b9c76491c44255af9d6218caad6cf2111fe3c4aad5c1d1039a39baad4cac72b4e2b229d2c88715da2be49d255a78b9e05f444355a59126103413c8facab472f1c35f8bc8ab43308c8a3559fa83e322aacec88d0fb243ca933c11524cd566e8fb9599a0ea42026f6c75d1bda457aacbc4db0ed61a843ac5595911a1f649f6526ba04a49aaac9cad71c8e2b7ca1e559181b2075c9b8558f8e2e24ec38a558da662443a8b6ce6d285e45b2ac5c0d1233156264448397048643b2ac3d5831102286c9c58ee6ab0b405c8294e919d22560e4f793c913e154ee5708af52a7556063b28e97231155fe9da8bbea0af222c3ba849f20ad55f61eb82ef1f5a236c8be53d58dbe4f52abdc6e51f5950e6a4a9438a5cb22341c092e4aaf316f42df8e6caaef4314887557581ae0632ab9c44f0d421dac35b557191161d947ee4f9f9f3e24c48b1556f8232046c78b556d822a044c78b556b8ac6416279dc88d1cde081c79d54eb9df62c2c58f4efd9b1239ba6bacd7520e5451ea3b8c769ad345bc6b491469f6b543c7da930925a63b548da8c369df7543c77d51b7aa1e46da75bd50f23962bec75b8b0f239e2c8c8ea8efd1f6e4ed48ed8bbf28fe2f548f48be929d6478a840d50f210155a6a878efca39b543c8e65567aa1e3ada75cd50f1d71559640f933aaac7134c3b58760aac3320c44794cf19164ab48f78c7723c631cc8068c9aaabf0f3c1e994f0aabb0f4c745555b91220bec8884ff58d423fd29ffc6e127fd556644882e92aaf0e048884d559aaa3564839555581de0d22aa9d3310702394caa8c4591105553e43f877508b2457aaa6c24325670e5c7e551d7974e2f04aa591d117d2475c5fe91db182251fc61391e9292a4acc8f1554b97824daa799c8930dae3ccaaa4c89310ce1b84872554789a2190c31c5545911a035c1a8912ea5db2c3c85290b325d9550e1f3818aaa834134415818aaa7f502c9ac8e6ea33f467c448553390a212dca765535aa6a24fca99553d956216cc559553b9c8e2c2aa9ccc7118ed4fc69ac93f0a8cb37f4a3290f6aa6f0f5474555358df21bd487155338df21bd480e55298f0e54a2a98cc97193240346399200a7d3) (q (ReplayFast.packedGroup 6 0x17542e98ff30d6257bc2289168adfb1034121839705de5bf4ab78fc6adfb0f64177817b081a4ba499583f511020e5c121910106460dec7e3858d0232219cb7e84e70f0e373c16d94d329fa1a7c350927d1ee6364c84e901321de401c9b881bb27f55c166c98e6b02363fdab81c3871da60e22b80ce7b202e442282fc5b11ff63804702908d20bd5bfe1bf837b0646545c80356fd9f8e44042c6837f06f60c8ca8b90072df7170432096f69fc7538c91e8fe2adf3437c4a190dcadef18bc4898634adeb190cb79c4dd0c5d5bc65859568addf183ca9095aaaddb514cadf56ebac8a281ab44c88710a25a22b4ed3b52d394afe5df92be9c6322343ed8e3120b15aae6ef85652d555ba643f84550a5a45729f9c87f09b24fca921d243110d5b9e25c9174adcb51ac7375099a1322242b71cd2b2dc5415e49a9056adc734a4696911cadc32f54ae55607940a21fc4408a1b2c0e4e2cb6fd59921665a4ab6ed693235a42ccacc56dba6625b6633f86b0adaf0bbc94956d58e9e1d3431656d3922e18d2b68d52f1cfa544ab67d52f25e251ea774c23f1dd14d4e0eb9352ad9b1e74a044effa84a39ec76a55f787c657da714ce291dfd59466458c0d2ca1590e9da9642ad97333cae483d92cd550de0bd9436abd720f4af5565ba34a596c8d455eb893a57aab64d2e3278e3f72b63cc231da15b163f787d521e55b0e4488885072e2222b60c765297e1e1c7f99008ad7f466ca6956bda99a2efa8c2c03b23094afe5ea92bead773094768565dacba544aa95c76510ce54aaaaec1e12ab94a8e39392a2ad7339d481654e790ca1e2ca734faf921a3ebab5bc8451e323e02b54cc0d184e5aa29f5c82927d557be3cb95eea75b044c9d656b597522e7cb4b56b39cda492c2af901cad63060c78f56af830a3c7ab56c67727cd5aae2db92a90bd144362ac910cad53479461196a89dc7413441490da9deb3bd477156a99da259aab53d1b11ec25a2aa1fd43f2c195a96517950914594fce43f8775089e4fcab51d28f11e23e02b50c8f121b536f66de889cad3f3b948d8569d977e5a6e5ea95cead3330148fd51599e2e3c727c0c2791f014ab65df8bd52b96476c9564ecf87ba01e40c75273945e49cc51655f387da57ca956cbbb2b9e58fc60892aca3f331e46448c9d20f63db47148eff23f23b3c64b8c991eee31c4900552baa5a54ac34f868922b13a165cf9696a897124ca2553eb8f2a4faab24cad715be3bccb24505fa0be3a12b4bd07f2ba22ecc8fb5695816e39bab49cad7234e5664ae293b6a2b71d94ab8890722b55a466f18ddd282147660909370a9df1354a7755bf96022c0c83795bea7e3324c9f88c94ac03533c9ad8c8b1eee326c8f79600ac633c0cb184ee985024cb28e6d1cd1dd1559eab38ee8a39f47348e74eedaace473a714ce291dd93bd67148ef4ab97572c8ec568fab962ffaae7d5cb17f93a9675295cea3834704ae75569964a55a2ae6cabd2b995a2eb458886aa371b84a8d4f9f9f3e224a935c4db24d5575eaeb888aabcb579443f5539aa7221faafad5f5112555f6abe8892ab7b4cc4ade568d8f0e2202a9ad53511195536aa68890a917378ca45521b9a42486a8accdd522b148ce8cf9232abfb1e64afe528da51a222aad6d5ad10fd56be9e495aea98f0bb4a63539fa73e2212a61d4c3110142062e487990ade4952760cf431d813b369158ecc9d9748ac7655661acc2570aaddcd6f2b7554eea9d95c2a28f309c5fc9495181a507c6119146a0eb41d4840568b95da4e94a9d963396462c7cab49632aa0b0f74a8256898ade4fe2b43c18100da062ab2cca2f145a5964963568580da4f62ac1d58319294fe644384b927f14c96428856f26495a0e1ec90daad0321fc808923d093656b28aac21b22a959fe37b8beeaceb59d4a3b545f8ef2517a9dbd3b7210159f63ef8c94ac633014b18567ba02e4412b3cd0731ac24412b3bcb0b23495986b30953aaceb308cb39cc051819504eb3894c91186504c8af56659e2a48f4b328e70a2d33dcca964efb9e86062a8d4d1a91df54fce9f9887e9f3f0f5c78195c8a90b0f64a4290daa66f220425c888f10a24cdc86c933d247a3e7c8b4856d0d0e4112b38d03907ba460ab37cdef1cd94bae1ec92eaacdb3044a3f8c27292a59ae641888f111a31c480692b0acd33c54a5156679ec23bcab29d1ef2ca557b66f195eca0eb46b47239074ac472fe46088c0d184e308ca4a9622a5df41ec76792eea17341ec85c56658d0e19f48b255d3aba62f54a0f92bfab964afca4a506da0da3b42b31c7c90f8a421288cd11711624462778cef12b9953a6a7495ccaba32f4cae8564589a2195cb225661acb62c2a7d3c885153e4bfc75c565198465942b1eca2f145a58f496350b99eda3b3c71490b91dda3e9c77f5133911a44cc4629130a28f451caea51c7a9e6471ab2fd245259639c2b2ece7f2a5d596e8598aecacab595484056599d025422b01d06b2bf13ffea2990811ffe41d29b1cc8b26c647bc63b8c73201a580a84fc657213d595ea678c8aacab588483a55fd8b7257f2b29cc9b23c55946768941e9bf737ec8af564f910a2a7c97f91a6ac732a2c4418885153e4bfcb1c564d977658fab25d461279218b2b24d5c31c8e2c2a892c1cd2249422644381e521114ab66138bf9292a303474c94792559591e5919568aa7f) (ReplayFast.packedGroup 6 0x16349988fa12b923c7c78c904d07b2223c97c901f1fba223439287212a6a15742b193c729c61d447f984571c121abc937862f0d8a1964a92553b896a1c4a9bbd26f1fea1d82941c6cb25053f5e6d69016ad3b3044b23969ca5074a0c7eb567bab262a249874fd78eca3f5c812878720113f5e7eb888d0ff231c4b3d96fd072e4ddc7e3810f0b1a05240a18ab1153e54ecac0886110ca5c9aa9dcb9f162e3a948e18a8927722a9cb208ae523963bb42738ca30eca30bc6678f95110e2bb49d28e4702f6591cb908a1b276a2fbc6028ee521621e1c8d8875b17663d844308865177e54ecb6091d12c1a2b5c7db936b1dee476cae7959928fe3044b5a9146a6ef1d94273886b0f0e1d6a7ebc7651fae40943c390089faf59ec75883971fae4ddc7e3858d0292560443088652e4d3f5e2738ca30eca59ecb7e8ccf072e221c576817b180a1e1c3ad886b10c221947eb8eaf1f8e44047bf9721033216349989722ae4f1e1cb93537789ce21ac9bb5633a61e2b8c9d295932c6555c649b86d91d2e3fcc76e567b8d9659ec941c78705f6223caf682ef111a467c2738f950eca42fc43088651cc6524425a96ff201658ee3fc923d2c76115c2948df90d5d402e391888d0ff23e549f690ff0df6158c99e900aadff1c844328861111a19543128fa5278a1be49f64e638eca402434f90bf10ca22343fc971324c2157482c8e630faa48f422b86af1c0a1b04a9285a4ac771f543eb963aae5b48ac8695377a6ee49bab3dc4e72cf640943b287870eb959ee1cb967b0b1a139c7e3886b0f0e42fab95c17f03024312b3dd67b0f0e5cacb96886110ca5c9a89ed4c90c8e44f2b93c4b92e4e0e5c7e3810f151244049988b171946195c61784e72dfa3e543b2875d17663fd4923863715ae532431e8e91261e2b7cb7f8a892772470456b8ae3173e42c460291c32662333c723817b2e422fbc941888d18e255c41fb8f19111e320c38c900d2e295bfeb7f84b9072e44049988f9507b20c8cb4393f51b26365c76c934325f21c6471592f2adff4afc78c8fa12ae2365c0c093f4a57f1c4c38c8e2b2776423478a8ed90d8e4afa979d0291e2a4afe22b86aeae2b1c94769d61f1d6d55c6b908f9523023e8482683d51b2e55c4a59908d1da63a1c1c48386a50705ec7eb81a125055cb63c384e7217d5c9e273886b217d5caeb3d96fd199e3e541cb888715da391c0bd972b10d62184432972119463f1c880810f26623014b93972d1a5234ac7539715257e4cc4b7e817b2e423e547eb83d907ea436c6cb96c125e65bfc10a93fb20f25ca295fcc7115124ee48e091c3239242c458b8bef185e2e7cb608eed17662b5c8ea8ae31f6e2be48ed8b0f28fe591c95f572d980a4cc4443817b2e422bb46679017274e5c8ab95c78709ce42fa95fd66b276a4afab94cec71f0d5c56b8a8886ae4f0e5c6d18dab1db15ace41e96b2ae4b4eec76c57239906223c7238a89277247048e191c921622c5c5f7817b185e3e545cf8eed2d822b5c5718af9161e591c9da9283111a31c480695b32c1a564c748930ea5070f641919006ad831d9427386412d82456c2de855b0e4a1c8c390863721ee37f494186550b52227ab8ac0ef2e295c86146828721b55c7e44383f701de41cab8ecf152e37158c871571987ee55529d3c88707ee4e9ab8bc6412af218bab53d5a702f648a4937567ba456139cb3d88870f0e3a72b89c7651fe61d72ac0d377213d40ae6d18dab205550f656f943d2c194dde2e484e726ee3fd4ac0567b808648ac273839702f659ec0bd8e4714363b948df91c1238601149158c2f09ce5bf466783972e265a9c8068c0521621e1c74e8aed2392328c7e39101162e043c08c8147028a0c9454494f5153e2ac4638930f17de46c45728f61274a591c8e6971519062e7cb45567b911e425c1fb80ef1b5e1e1c74e967aae2b0fdc78f8f111b2e4fd2b53d71302f6286c77291bf2382470c022922b185e139cb7e8ccf072e22346398f7f1d5e562c6418a891f3e30149878bef21621e1c74e8ae5162e472c9d29647239a328c7e39101028a0c4c54f8ab1173e324cb53530f9df24c3cae6571390d6139c3c390be9d3b195c74e5711823205fc07595e6ae1f4eec389570d9b4636ac13256fdadfa2202b85c7fd22015c1e6d18dab22054fae0dd93eaa5a315ac9685705ae0a43b29c0c58d1f8d4fd61cb93972e063f1a928c88701de44149288f38acfb59f464956fdadfa50aa928c043202d5bf61cb8243081a5bf49288f9505f60bbc447888d27ea5c244405251a4a255bc7e35251adfa21fc26e88670c8e103412183971f8e4404087858d24763dc4407880b0b9a221c440933110fe13743238f95249e57949289381111a5c1c879570990fe1374323924f2bca48f2b83d34f212d3e2e4468de31bce158ca3290e2a4a3195c443817b10fe191caf29331081a4ba418992d7212e1dd422c86cf21824944717851529c55c0e08c8e6aa7d7035c80356fd8486103436788672dfa221c2e693eb05de5bf444385cd10ce103412183971f8e163484f8880a7d722349f5888f2982427c44056fd8d9e5bf4446970305f6223c7ca95eeae07090c20683972e0655bc7e35703adfa22343fc8243081a1b3c7ca83971f8e440408795ef02f6223c84b9511264236bc6df8d9307aa5c0c7c555ef8ff220a43b28867279e))))) (q (q (q (ReplayFast.packedGroup 6 0x219c83c8edd20ca3dccb9ad23b1f8d42868cf887f08b21dd432388930d9e430426896e90a5e14c4a1982e9111e21147e5810f2a4a196428a851125fa3cb471787250ffe1fcc44f543388b21dd444688290ff24fb4a1986af1cb64112878c85f104a43c2b99d72725065ccc4404edd8d423b72b99c89310ce1b3c273878729a61a8434f8f732e66467c7e49548ae670e5c7e39101272e4274317972f111a0c4c191831f2e661e1c44986cf1b2642848a390552e62437ab99d3f520865a127e4d0dd108a3f22b98cf25278a1be4a48572f91261b3c41490dd21be481c8c78e7527f7364cb8152f3913a545c0ea818eae2b01148214e8d87f6079c74657239b0e062282fc45720be43ea8a3c88f01de449ab93d2831102224c44385cd10ce427ab77cb0b1ec22c0497393132a7a5bbaac0ce7b2b55549632384d11ee138e68cd9430ada75b4c92350e7911a5c2c41e85672a1958ee2e0952ca0174eeca885557821e555aaedc78709ce42fa744cdfd21ee538c71b8e350b524234744889ea05716347e54ded90fe127c9e84ec389ce3b0ab94c58d2a9941e699891009d8716dc32b9246abf73c3cafd570382365c0ab32d33122215c267498e949c5b073c0e58e6ea323157487a525d82fe497276bd30f249f4b64b205705ae0a04647fb55e5994641ea941d2831101365e84094ef1cd952ce229918b1c024e6a7fdcffb209145de8b99177124e221aa39d47319254b866c990ecadfb06048c95283a50621fcb7e886b081a52c2b7ec3972dfa4a0c43f92e129661b6c6cb84d10c8e57949278d9705de090c14193f4a49f493c3b383d905de3e541cb878723ae40947578fcb27ea44042c681812662460478c84590d5e38bc9a08e70a9670f6417784d10c8e52cc435840d296152ceae490db110e5cac32b94b2a5c34a0c43f92e110d63b5ca5852e1adfa4a0c9708ed72322221c0bd8f9510fe22343b38e2d09a2191caf2924f050e1b6c6cb87872e12467c17d83b1111e1fe47638f151ce259947de8e810d7e3ee47619109042a405c83c80432e515c264468e2d072e5c2c9fa8fc71cea043c2c69721209a46041fb8f19111e4bf47638e2f089a492ab90c88d26723e2ca0851918db621fc8c8865709a2191c44687671f2a1e1c25c9721233e0bec4479709210221447de8f2f27da39b437c8decae433e543b38e2d0c8e0e5c7e3858d0c6e17247844ed7a5c20a1c36d8d97111a4a0c43f84d10c8e57947ca839704860a0cab787f91dae1034446839725c21fe41418243050e1b6c6cb972125c21034ab782431fbd5c864479721233e40b4ab58045233640aab90c24327e93b5e443817b1dae467c17d83b1205a223c0229351233640aa76bc40d04864fd29a8cec71e2a01144438243111a3cb47dc84af221239c4b3281bb037a3a0435f8e6f26a20adc7d44ec7911a158c3ed90fea05740acac48ec71d863b5c11352e1911a4a0c43f8f950ece38b4970886b081a52c2716d02525154b869709283110e05ec44683972dfa38b4447970910fe134432395e5249e1d9c7ca86cb0f0e5c848cf93ed24e23c64a7185630ff243fa970d283072e5bf4970569589723c5434388510e3d38b617d8fa107ee4b844434f099fe64a2ab90c88d1f2a5c2c7d097211dc63c64b8d8f08a5c31e1c365887f0ece223426886472bca3e5432b84b923224b844468f9505f65c2c7d094b31e320fdcb908ee31c5a46d2970c88f2e123cb484088511e2a3cbc2b18e6d089a3dac37c953527da467cb85570d8ac64112a59d01f0b1a3f1a716ce2d1119407ead386369c5b158c71690e2aad7214444690810972195c79794f309724cf4428888d25f255aab3dcda31b563b62775c4571dd61aba6b2c0731ac956ce6518fc72b66043cb3d960ca5073e54941840d203e467c6cc82fb05de0c2493e888f111a1fe436587872bda52ccb8686570caa1964443817b25c20bec44786cb2bda1e1c177888d0ff21d948cf84e71c0a3ef439287212d2a158c78a84571dd61aba970d2e1247a4fb482c92710ac6576ab86d283203e366417d82ef061252cc44786cb2bda1e1c44687f9233e139cb86901f05f6223c36595ed0f0e0bbc44687f9233e4a0c2068f9520161d44970923d27da416493885631e324bf2805d28302f6407c17d888f0d9657b43c382ef111a1fe43b283091b3249f48cf840d0486139c7ca876124de38147de972d201622343fc855d1c4243fc41c92712c763c6487387c129d9402e7f98e75205a046c89b91a120161abc91e8e031bf214a2b86c8870972214499e956ba47a55ac7ad54b384860e5c13c82b91e2e52cc02282152e1a41e476390ec9c0b1a7c177888d0ff20bec447919f04863ee425a91931fe64984816855d0236011491690ff226e48f48d086af1c0a43ea9bbce9b1cd95a5644692650fee223493288392039407e941840d0486139cb7e8f95072e1b2c3c3901f0cae12e4b4a83d90eca3f1c88093772ade4cc43a893432b92436c97c87192b4e38e2b4ac4e70f0e407c25c86572e5a1b2c941840d04865bf47ca8397111a1d943fc8fc726ee55bc3a88fa125c21ac435c928b1e3246849a092f929da39c49dd8e7f21da3e1c86c82ad057a36ac13a969526e538e671593c69c5b38b471c9172a03f1e1c3659283081a090c27396fd1f2a0e5c443817b2e421d947e391012ade) (ReplayFast.packedGroup 6 0x11347ea86369ab75c4c22c9190a72721ac1cb8fc72202223c7c488671126532432393931e32356c9c98ffb108224348e94d5b910e425ca8880ef02f636fc6ce821d2be646049fa83d51ab6355c6a98f1122160524918901704da4c046db8fa8a3a718746ff891710d6219c449888f25722a243208647140e0e5c58b863d272e3e247e381191e062fbc6518ccf10ca21844408a1b267a43649dc91c115ae2b8c748930f15be2bec85291c32396591c8e68c8518e222348588c05185e2e7cb0f93b51766474c5df92ad1f6e2f545d391db2b9e5834a3f8c112c92309c9bd9495145a507c29c8c8b26fa594a9c9c86b1bfe30bc43088671126333c858888d18e23e24320863d1ff6223c95c8a892772470456b8ae31d224c3c56f8afb214a470c8e58397162e591c8e693971f8e04647818bef190a1b2c6028ca310ca4e4c43388930c3e1874365891720154e4e44390972a224e4c84687e7192a2e7cb194ffb8f0e2202805c8810972402ab56c7972d593e267c48880ab87425c4434f8990ce224c4358fa11e3237fc48b878710d61b2cb778f89111e57b494192df1c7f2234365867f2e261e6473152df9cea12d496f93f49f1337fc36587872dde223494187870d96219c449886b072e4e04ba38fc71f1238fab77d0250eca40228a9d3b92c822a7c5535503a992540a7dfd2db1f7e454c2f28dfcabab4c3c8588c05110e2bac25c8af5153e2ecc8ba91b1177e2f54ae78c11184e5254a0f95d518ee51dc6118c0d17f258fc5dd8ba72c1a5bbcae14f8b8e4a223433f8f8b1ff55cee1a78311062a5cea6ffcdff10ce224aa19c88d0cfe50caba5c5150a221c526ffc2430ea21cfc6ff82ef06122234ba5956f05863c5c3fc8045226e4684b6c574b9bfe0bbc44687f90ea21d346ff919f05f6223c177888d0e7e1d1c43588812bda55ac443929724e14b6e3928ffa9bff090c43583971f8e37fc44688812ade4e5c433874725064b6cba4d6372d054b6e1218ee9256a223c96d888707b257226ffc881048621ac1cb8fc72ade4404ba393810e9a1cfc3a3875110ce4a0c71f8f892b92223c19095ed209a19fc6ff83dd247a5c6cb644e3f9102043c48b886510c2219c43588870cae12e486c933d1f423c6438c94311eb61c9430f856321ee16a471f54818eea5202ba3d331220156269dd9588a6574cac98f500ba9da402ca185271911a48f4ace905924e2158c78c97459e2a577c73851898de21bbc7b5563395da221c9dc91c10c822b5c7489632ae83221ca3393f89f13486cb579702ab3b223491e90fd2b3a3e22aeec87f0c8e5772941d2832e824094121889310ce1b5c3b2918911013cce44985c110ce3ccaa06d7032a9950ce43f943308b2462a6b2d0171aca39ba79bc323063e401aac5c1772b15433e8688913219d368e73590432b154ec632393b0accb22343fc855d0f3e3d4aba0d741110152ae44985cd29555c5680b80bb2a2d5d0694188932e825c542ea89290b125c9a7e4d007031a3a7caa75741a506224c36797411f925d0494197150b12162c2c6891f1f2a0e5c9ee96651b4622341898f37072e224c367940d108a5be482a87a31e4a53cc25a92890df23ef2a06c8930d9e223c0779147281a4eeca658f6f21be1be427392892e4d3f268cf8fc920a94f1e44780ef28194e3e0d181a1200d3cde44986cf110e212432b9391270e437c79b94f31c9239147b7938f0de64f1a6d1c8930d9e0e5c414904121be43744478849231e532c3ce9207110e364c6d194f31cea48dc92881772e6d5d06941886711255d0e3e394ecae6321fc26886470eea553c86086f90a2a144438c5737ae0639ac0228f38a7634ec4317500f82d639bab97cdaf2e5d3cf67589524a0a7079482950f18ee643c276dc88f1db6422495557338286052488d571591024a0c4499715233e5ccc4358f3d108a41542ea85d32e4d3cf61cb92832e665c541b5919f111e0ba4440889310d622344478f3d1ea61574367882921ba1754b93c4e70f0e5c9a7fdc7211e2a115c7fd572f9b4644b2b8ad28311265c54b99972f11014286850888cae5f21fc3ba864708b23ff443590c109a23f14a6885152e4f3fcca69571591025c54b99886b173e5c9c94188930d9e42c46028ccd072e576c58b84e70f0e0ac4162922f270e534caab8aed0d421a7c544972f17663dccb8b93b918e65bdc8078ad72382532432386490cb22a7c72391c515c62a9c8e48af91d223b5c7768b0f2b26591cb0693b5174e2efcaa58bbb23a2572c8ed9737108a5be4b989548ae6f1d943678f95072e223cb9b80ef2e86223c7bb83972e6e321465190b1180a4134410961f2c7e5a3c6088c2723ca47a48dc8e29237641ec64d8c8b283e3b446118c0d17f22fbc102828f2602405c0c490b7064605e4ba05743a6f24f0c9808edb202e0c6c18c8188ae835c0c888573f82ce2272b9ed4772c32308ab9dc34d06960d44955951724620624039930ba61639baa81d50327b155660879558ae2b5cccb938f95111a1fe43b28edd11025cbe1cb928310d64104b9b888f112620a436784e70f0e534c9c3869f1ee6437c9e1972f2442463c70f92511b265c5271bce3721f5410644986cf20815ce675486c5219a1e3484650a18ac6438c71b85a4ae6f36bc6d19146ae674a0c4498f95072e5ccc43f87752e6e4284440573789ba)) (q (ReplayFast.packedGroup 6 0x3ba644687f90eca19fc76e888125063ba41cb93810d961d9444687f90cfe37fc27387870ec23f1c9fa869f2d4e55bc73a8ee31cda3884b32909f1e3a221a878c64921e154ce2e5926ea32349848c850f78c82159c87b4dff9bfe219c449953305de0bec447919f0d9622343fc867f1d8e220448b95ed0f0e398ca4884b51e2a5bfc99e56858c8e5a1443f5571aae25b22b89c6cb0f0e5c4a753ceb11d2954ce6ff86cb2a665bbc3c38880ad6b58fcb5a96151d4e3b54acc5533aa661e1c4405533aa663e246ff886711260f644358eaf15124ee48e091c30d96245c1cb910117661d945cf8fc702322c5c1bf93972e8e4e048588c051946333c4328861185e40243509197110e2bb47bf8f9f1ea2391c0bd95f517de3c641fa91c91dda365cab08c73261e1164717904921ea5a2c2f38fbead175a2c5cf8b171c8e3abc54493b923822b5c5718af9161e591c9da95b314363b92b45cf5d1c263804a71530f90d637fc617891710ce333c6518f89072e4e04ba391011d5e2c5c3658bb311260f64a99876520121a848cb888715da3dfc9cb8fc702323e7c0bd8f511e323014858837f15122e7cafa8bef07ea4ee48e091c31c8e47247768d972ac231cc641837b10ca218443f8a0724e63a449878ae5274a591c9da95b32d161a7c35086cb2bf65b042ad9482ad1728749bd968b192632543f292db1f7e456c2f394838d5643d2ad9c397162e44045cf8eaf15124ee48e091c31c8e47247768bb3177e47447db91db261e320c65195b329062ecc9f58fc92b2606f4b06952f174e4dacb115561973e2a249dc91c12386391c8e48eed17de42c460283272ac219fc3658567107a57ac70c8dfd24963f8aab0cad71f922b8c0dd81bd15f254bc58791d52c8e3edc9da91db177e2f54ae78c11184e525474c956128ee308c6068bf92c7e2eec5d3960d2b263a449874d9795da221c9dc91c12992191c320887f15ae4fac7488ae32d9e4c3c8ea93a52b263edcb23960d23b64ed45d3954b2c472eecae7963f2c45465e6ff86cb072e21ac3b29009122e4e047fa9197072e37fc7c4886b27025d1c8808eaf10ce224c1ec95331b2e31cc365876520123fd454489171f8e046458b9397194621944308c2f0c8e190431e861d10fe3a444408b9f2772470456b8ae3261e2b7c57d90a52c8e4ed48e191cb1dda2ecc5df91d110a2224c1ec90b1180a333c25c8f2d2e5a1c94b0f8bd52b96476ca3f92bf1efe3e7c7a88e4719062fbc9c794831d6d4afe7968b9f257e59fcaea51978c6e195c4405483862a324a6cbc6cb0eca40247fa88510d3e1a8448b886510c20c9c33f8d97210221fcb899483285a465c25b91951e5a1c8437c8e890c7a1874a81972d257d3a2631b92db0ca6158c7445533ad1a21ac6ff839710ce3e244478f7f110e1b2c48b8765270240247fa953310d63e246ff8867111e3dfc44383970d961d948048ff5272e3f1c08c8893250652cc7818bef15d63ddc6428eaf15124ee48e091c3122e2ecc5cf8b17216230146518ccf185e532432386410c3a21fc56b9631110e223c1ec839722020c9c18b968727ea087c8958f19201558c67488ae318e64c3c8e58af915be3bb49768af52c8e4ed45df963123a258347db8b0b23b64c44973947f2a26574aa99c6370cae2202a59c89324365d227c4cdff1f121b2cb77878711013e266ff886b072e3f1c9cb8f8910ce224c08c8f032e8e52cc4328861185e54ccb19888715da391c0bd8fc7021e2a249dc91c1238647245f78b17270222348068c71216230146678893173e19fc77690e715ae2b8c57c8b0f2c8e4ed47c5904d23020fdc6418e912b653e2e44686cb1f1656dab19d6330f0e2202b19d4b32a6621ac6ff83971f8e043cba39381122e2194430888d21021b2cb8985cb285a12dc79686f91f1554cea998787110154ce6ff839710d62c5c7e3810f2a66221c433889302f64e5c7c481191e0652cc651891710ca21844438a89277247043208ad715c63a449878adf15f642948e191cb2c8e473431e8bef111a403463886cb216230146678893185e2e7c3b2867f2c66320c1fb9181209a56dc92992e3211a38fcb628e070f8a5d0aa99d5330f0e2202a99d53319062234a5990811bfe21ac1cb8fc7021e2a249dc91c10c822b5c5718e91261e2b7c8e18b170c3e187431e93971f12219c44981191e062fbcba38c711946333c48b886510c2214480686cb216230146178b9f0eca19fcb898bb3096e3cb4b9692bf0e4a391c7695533911a52cc840861f0c7a37fc48b886510c254cc3c38880aa672234365867f2e2650b425b95331e5a1f1c84686f92d8952ce6ff86cb29665bbc3c38880a96721ac9cb8f8910ce224c1cb8fc702323c0c44792b92e8e4e0444686cb122e52cc43593971f12219c44983971f8e0464781888f25724404ba39381111a1b2c4328861272636fc9c9886b1bfe0e5c9c089172d1a1b2c3b290091fea18dc32b88809b7f221c1fb90972a2203bc0bd8dbf1b3a0874af9918127ea41341ea8d571e22442c0f39231202e5c541369733234238bc96d95b6a96721fc323876729665a443a19480ad235a446ff86cb10fe53bc446886b10ce224c1cb89172702223c95c86472e8e356ab48c88707ee425ca8880ef02f646046ce904d27ea4ce4b4891b52e4239d4788934f0ac638bc33b8eb120b2) (ReplayFast.packedGroup 6 0x4ea485b90e521be1be4b988f6f1c8a40f28a3c88f037a405c817821d228d4a0e74b8893250617542e98dff2e4d4a0eaf68dff1d2e224c96f938727b6223c17480ef2b164a0c1cb926f1d623b6c96b918f286a087c93e973702f241cc9288d570b1a48ec809933a9db737fcaf692df24de3ac49ed8e9711264e1c44782e925060e5c76d8e97112637fc9ed888f05d24b7c84595ed270e0e5c9378eb12bee03bc746958b25060dec99092df2bda37fc74b8893270e0e5c9ed888f05d2422c9378eb11d4e57dc74692830b1a48ecb7b901320a6525c6ce9147069e0d44b9d83151b9e0b2ca81944500e60b0c9b98e6f1a8e010c7a453219e7255340218045264249f4b9b90431cea01b484983f125e60b2cb9385892192404ca254edba7ba444488090132476414c990c88f0582525a829c11b111e0ba4077958b24fa5cdc821933b00da355c82993209d4f4f6cafb95ed1bfe3a5c44992df270e223c17480ef1d1a0e5c8cd82db1d4e569c76d94cb07e24c2c8a393bb049e0874a768fb920a6227498f912302e2405c786814322213a9e16d93db2bee4b7c74b8893111e0ba43678e8d2bda37fc941839724de3a9c7588043008a095c8a3918f06964aac81790e52a2e075497880b32e76410c7419497028a0ad47854ea7a506223c9ed82e925be562c75382b7292e49f2753c0ef2bda37fc1cb926f1d623a9c79c92df2bda37fc74b8893270e163480993db111e0ba494182b926754c2e1a5834f06a24aaca8b923103aa4bc498555f786fe101c0ee95f6a5bf57b474b88931bfe4e1c44353e181b24f82af6c4e7110156feadf826720dd4c86443888f01de3a3443f8397216e512c0df82cb055e4c7c880544b911e42dc98081bd202e40bc10e91269dc7481c86e533b911e03bc746811b10fe0e5ca4b9703208601b48c990b7032e067c849930105960b4476d4e979d2e2202991c27526453a5e74b93db1bfe0e5c99d8ee89d2f3a5c9ed8dff1dd20f64ad382ef081a436c2e985d52e4d3a5e9ed8dff072e3a5c77188809d2f21fc32384dd0c5e162c2c4902b1d2e1034a254ee39bfe3ba427393db1bfe0e5c206933b1dc642747e54ee3881a4f6c1ec82ef1bfe139cb5390db0d9e4ba478c972920263abc7719283072e5bdc937909f245e192432c888726424fac1fa9079111e1e1caf694d325be1a847f98f25279a4b4441094e31cf6417c6b28f43265644c416d82671b5243ba99dc40d2ade3f2a6d2cf8d1b4a43b2995c3d905de3d0c755915103724caaa25c87f28964f42771c8811dc616242c5839727b640ac2068e971bfe576a771c8811bfe3b8c2068ee89dc722049ed8ee305de37fc1cb933b0f2a1e743cf9101238e0c5cae156f38c8e5bca84ac4dd24755c2675897089dc722046ff8ee3081a3ba2771cee327b637fc1cb933b0d9e207484a8dff1dd1425627396a707b20bbc7e5811b023242549c392d7110d4cee9ed83d905de37fc1cb84e72d4e436c3658fcb2ade576a771cee3081a4cea771d3db05de37fc1cb84e72d4e3b8c774956f1f954cee6ff8ee8ae8b1e1c72b55ddab4e3fa2acecf7321b94ce67db91da9d4f48ec753926ea8bf320c19b8c849ffb348c6938ffca31358dca7a55338cae54ca72bd33d1eb53ff618493f4a7b7220444687f90cfe4f6c43f877508b21abc3238ffd1bfe13448608e5723124f6c43f86470eea22343fc867f08b21abc26892811c2643046ff945f2672467c17d888f2b3a3b1c41a95dd2e8a1af499d5339a7b621fc6ff94b1081a46242688647072e4ce4a19880f2e694ce643f94b1081a4e0426896a70c8e1dd444687f90cfe11643579281251e4ce482691811e325cc43185339911a4ce485094109caf224c41494330f3a49847f48f712142203428a8511268a577299dc84d267546269ed887f0eea191c22c84d1218237fca58888d0ff219fc3578ffd0d9e1b4c49a86cd2312224c93090a1081a577472b8e4f27da467c7d08f192e9618c2795c0e51cdd4f6e9ed8893111a20a4795867f0d9e50144408765111a224c4148dff0d9e52ac4439041111e5994941839709ce3ba4b9382c11cea1754a4b90dd278649bcb81919f2a323ac48788f38a6a301fc88450f191265994446879d29e6011402188290d9e52ac4439041111e1fe4878867f2776087c10e9043202e4d4440685d50b823dcc7b7926108a21c94390922f0d5e397c44687f90cfe1abc9158eb102925344b9c90bb29923c549c4819321c604cc71b4e5f9e1a3ee4a76878d113e397c362971ca6a3224c86f926f1d624ea2938c1d7151155ae80b826d2a2d4f6e795840d1bfe1b2caed8880a0df2c04581906f1daa072413693da9e573cac6ff88811dd31b2caed4f2b911a37fc3658f2b233e3ba47958309060e49f417d888f233e1b2c3b2888d0ff219fc44087872ad6221c0bd92712ade0ae478b83b1008a44dc9a88fa923421b24357527182f61b2c6ff87651102139c3c3876105f6223caf68309060e49f48cf888d0ff219fc9388e051dd53ba644988292cca43742ea972711013cae4468dff072e3cac365888d0cfe3ba444795ef240a2202795c893105259947e3888111261b2c1cb87872e4e39d425a85d52e063cac8c790dea40b1b2c3b2888d0ff219fc6ff9283072e139c3c387611f8e5a9cab78ee3251e45fc9028fdd1e3254d496f855d1fe5))) (q (q (ReplayFast.packedGroup 6 0xacc8128ff7123e498473a8e071c1256bc444839727b6222c8a4916f1b3239ac69d97052a6a0aac38d4ff7a7921d447fb8887058a0b0c74f92211aee41544488f43233e0acc44493db22de3e546cc830d24fa220443f86472de63dcc9c788851126223cb5783f705f65ac4077940f043e5cda70fcd592b4e467c44493db111648d48b78d992e0639ac4408d3b2d4e224c70f90e4a97b027493e9093217a3664447888d297a45ba7ced04508a63e72910ceb1244218c47b994c92bc6412a82ac891111235dc8cf8e9f0ea20b0c16282bd05664f241cb93db111641540c6914922de397c6b78f951b3236b493e888110fe4f04449904b1f5a5a8c78c888f111a21fc3a8873d27921a8434f84591eba1fe49c786af1d8e3f6482295af24763ad47274ff7a8ce592aaced59d11253ad67498efca78322241cb9025270e221c0dd901700863e349918d4d2ae63f8434f8f7321294156445919f0ea21d2c82a923507ba224c2e98ff2a0ab41348cf8e09246a4374445830724fa124c43f4d7785860b1415e82b327921d2c3a888891ae635e46bb8e77233e3a7c81288912a9a3ff492d9055111a223c9e088871d6a38247f94eb59116224c6b98d791aee467c86e90e524de48cca8592d722de41446d6888511123ac475a8ff69dfb424469f8efc9e8f22247a388b321dd3adeb7c8892a71f223443f87f91d763d7476390449df73e541448efb203942968528888a57f22240879025072e3f1ab8bd2612e2d42961629025072e3f1c08793db11053f8e1ee817b1c33222c03c916f229236146d68d64a06322341f3888d040a40c2af5c88f22562334893562385de3aba9b5cdb11f0d3f264418e2f2dee11447b9566f9c4659ba8adc2cd059253c296dcd6f1ac6441aa41c20722655b067ca916ea6db3ac49b68880abf743c41fb9436a55f306ca3192aea64f043c44150c7a18e4c9aad9c0431e5135b6441855b26fd3a2e2038e8aa743222c167806f1f7e4e848a48d6d27393efe44582cf00de45bab45c07703194c3e758922b1e51558694a8e709b2f23fc35a51a582c24692aface71205257fa7a8c88b07ba09e48b74f7f82f6545c0c84f2b9fc242440218f2a9a7f424469f8e94a32f18c4491862c9f135c24b7fc8cf22413c86321915d1e42115424c923ca923195c4404e639d263a5281ec8890086508c81e5585ab0a221a9c8c89310ce1b84a558941272138869038892aa6b4eec87652c1910e4b042db92429fbb304c8f0947f23d246e471491bb20f6481664d8c8b283e5254af7d67318514d76087910ea00b1ff48024f13a09a20acae4518ba3163c4c8ae8e9f26ba45ba775c72d0e66227aa94cdd51ba2374ca944e059e3221248bf51a18cea4f9aa87c87f0ed64a52878d0f1110147fe4448391043e43b28d7d1af23fe543cb8ed0b117e138deb30960ca1c74e5498953899d3e01e49e85739a7b6222272fd4c926be062a878c86b081a1b84aed566582e644827bacec11d8a3dd40705041a846010c7d450199a52358c80c4f2f8f0e3cbaa02d3db11114f7e9ef902520be2222ba5c2672a2d50460228fe0a30b461473750a1a04a4442a19c15d28655cd6aed8880a867039484855c39056481c40e51c780de4e82995ceb12145417e1cb9556a9c720ac9e7c6e1279d4f3699891109d0744d47498fe1210b221c32b90849d6b3ac402188811cde195c80d5167910a043c1cb95c4a6170e5c98550b983ae405c6b280d3200d40c644680d9206154c66418c79191254c464e90b8a41f483c4494e5b90d6219cae44e4f9c9e396c8b34dff9bfe1aec75a52f190fe01d416a80b5227d3b5e8df8885153e2a9c76b52ed95be4e9457d92ec9e1b5324ad3862ea9db39b49a3925ea6174f6caab8882a897220c1c080d9242e043c88c56619d2246fc553964115c2468cb309648a1270bfc17e927ca6e7326c9b0d07b26c1511622c87f90b495cee4429091286a485a6cec3dd10d6219c8c050539122043c1c78ea786fa443a9a8c8872086405c9a85275a4ea223a990c89105fa49d299dd0250d6d596e8d3965aa76f2bb49db5583ab06324a88cd1191105404e03693e0a5a74b4c2fe4da3a17a368a928c89105d20e4c88a5361a37a4d848dd886b1de93b6e25590d6a07b222488188e51e8d4d76169935ca01f3474781807122814c4e5588ab3110a4c4c80753c1912617349e04e4591262114aa451a582e641229a9d35311054d5644181d726a957160b080431fc146a656b888715da391c8d7561b95ae221c5768e472c3558066429601111d592674891bf154e59048d88f612c922b5c8d391a92b8a4692b98d5a724dd553e4408f1907ee221c25c8e56abbb535cb2c4dffa5821af475a53dba7b637fcaee86cb28e157762738880a41f0fdc7a053db91023a5c9ed8dff1126483c3678641297e3f14b935147a4c25bea907c4e711014f6e9ed88809dc7224c4148ee2a7b741546ff8ee8a0ab4b7c44055ed9fe6558a96fce9725be224c4228e971bfe224caf685d30baa5c9aaf6ce972bda37fc96f889320aa1e9436796f927b65c9c44953dba51212d437c8fbca5074fac6b252dfa5be3a5c44995ed25064f6c2ea8dff0ba65c9a9edc87f0c8e3a5c44993db111e0ba4367958b1bfe0e5c91d920f246e451c0bc95dd1cf25cda8a3cf390086451c43f86472a9e3a7c44986cf241e) (ReplayFast.packedGroup 6 0x5572a73c65929cd3e067c08892ad475a8c44952cda59a22328fcd1f92a6156deadb888a9f63224c7d8917ea1d3224c874893d21b93eee7dd8892aa6b4094a9a4faf910e3ebc8bc558b85e6562a867d0cf11014ade12292b6a9df1b44a7754bf8da252fa957d2af183152bea578892a90b10344484d739a5a34a498956f39a6634bc9894d598b82190cb7b517b910e410cac24da18dda4a6a6cdcd9b1b4245ea88bd13b242d431ea5b8e6ca7a74f4c91b512fa25e431c88b4d41a1de35048764d519aa23564b134edb89163b6aad7c8911f8e23448804d75911a1e54415927ea65b3b446118c2521622fc48fd564b91221d443a582c5204a4f24b258887265a224c6ba95af0c5e5bcc442864110fe027404d8d731112349cb2593c91aea1d44ad7862f2de621fc04d888524de3ac4996889311220b0c3a582c5057a0acc9ed888b00f2521491994bca90b190443f889127b6222c03c83971126221c8128fc7290a45248b795031b5a364c10290ed111a010c0a3903f111e1e547224d73a4fa5c0c6d1888d2df24134ae08891204a540c6b993f511115be644988912df24374447919f1fa156be99688930baa174c7f956a98f2a52ba6bac88511220b148128d75233e247c99688932c96221c44896a90ea21cf43a593c92b5e4cb444985890baa3fcaad7d26f2b5e439496b8e9721ae3ee46bc946905fa5262a34d27d28d214444404e97a65a224cb2588870e96467c3a890e525ae247cad7889124c239e44448e97110a221c17f80ef1aaa5cda74bce45111d35d69c08397111135e66bc8d74a65b5aa49e89025058a4cb44428891013a026c8169381072e2222996c8912d521cf49e4932d1d2e027404d902d2046592c443932d1cf622443a882c3056640949e492e92046592c443932d1cf6224416182b3204a3b5ca64864710fe22047fb888525be222276bd02315ae4714b258aed110e391c8e4817b265a54f458b8ca311225aa4161873d058a40949e48dfb013a026c50d8ee5110a2a7c76b9113257e3a9457293a52b264cc45448dfd2c8e58348d88f43239a53347b0923f2c3639e45d4954b17824744ae59365282e3c72974c62f2de62214a64887f1fee220496f88889d2f21fc3238dfa9e3b5a3c78e50238ea24f24320862f0b7a16fc7f9532dac96221c44896a90e8a1cf43a5932d20464f2474b82c3058a05ec9748f191c364be444050238e7a5aa4448932d2c96221c3a2874b111a4f2474b8de3058a386c78a902311024be478c94369d2f0c1c184927d110221fc29594689c37222c16293c902f64a3ca1b95fb1e32223c70d888b07ba0b0c1598079110245242578e969c3751a470d8e0c9d2f1cd47de532da65a2222aecd7031fa54cb6b25888711225aa43a8874505861cf43a582c5204a4cb44428ffd27b6222caec8891058a40944428ffd265a1d4474b919f060e0bbc17d927d111a223c43f923d2de6202c9f64e97912222141cb8751058a40949e48fc71d2e170484e4e97912222149ed888b072e0b148128ffd2c96221c3a882c3057a0acc9e48e970baa174c7f94e978c5e5bcca648e9710fe3f8c93e80431b2643b2aecd5d905860b14abe888d2792467c18382fb24fa223c43f9469110248f4b7986470a6214bc9f695a70c624134288865920963ef478c8e651ca239c476385630fee4992aecc3dd2b914cb6b5493d11f2a22443a8874505861d2c16282b3204a4f2404e809b205a22149ed93f52226222c74b932d266218bcaec888f251e203c405921527093a5e445935f1ea1592e448875105860b1481293c92c962244b5487510e7a0b1481293c9123e221474b8e791c8239244449729111a1fe4a488ffd298249f4447888110fe51a48af852b1bf63822a48c8930b9a52449374e97a7924984a998880ac97516c323887f013a026cb2595a70b9a5294449888907ba222c74b8884a70b22349c2923d108a158c9f68e4d1ce14c76428931ca14b39fc8655565904655928afc5930b2a457a7fbcfe311155aa6b5488849c1348f487f56a991225aa43a88e092b4e4f249378eb11fee3a7c161874b058a0af41599025214a222c786839711113c369c0862f2de63c34320887f013a592c44088872d4e410c7e38889290a45bc8a49503040a080c6c9888d207a43b40a3903f111e1e54722503f910e4f0c96d903f2aa94f0e96b93c312824392b54ce090ea24f2444996a7110138267fb82c511224294445928f0ea24f247049387110138264488e091fee1d44162902527922224b548397213a3f1ab54c8871fee2244852888b27921d447048e9f05861d2c16282bd056640944448397270218bcb7994c910fe026c9fa948522de38646c9903ca90b41341ee96f921be223c96b821f2a313c764498ccf251e3c74a42888b17de301463890b117f230448ee96a89c1322441628ff71c124294445928f0ba63fca7fbcff70bba35da7fbcd77233e1d443a588911fee35dc32093c911221d44317858d233e1cf43a582c5204a124424c8fe91cf2390444483972e52443c44693310ace529c87f94c11ffa223c93e8ec70fb248f47ce88809fef21fc04e809b217a40b4a53888c9aef35dc7fb889127921d44ad3926f1d623a7c161874b0566387a7fbc6a10d3e22448cf87510e963fdc826959d07ba222c9ed88889fef35dc4488e9f0ea21d14161874b057a)) (q (ReplayFast.packedGroup 6 0x356e30781c1110d5bfeb7f8e94ad97328c448889302f6333c78f966b05de5b2aa40c89310d605ec6cc82fb11215a4617d8d98ae6747445cf93b4a6e7507c9b94ea7871a3a9ab8ac2692e9549d682f888cadcf2124b734f0b821e467c7858381111a1e5493a510b8d961b9444583dd1e813c46206886b0eb557ce443888f05f6425a7a0d04b11e63d02a0ec10f283936fe6948d3123054e4e7a18eba9d133a244424da9a33e532c1d98fbaae1b21fc44192652e1a4302964c88d2e8e56bc964950ca14b42949575097910a223c84b8f351b524e9a775ceeb1831367e6cf8d9527ad583e447821d069e57aa92ec30524b944960ae80d3224958e61ec82eb230147468e88bb3177d53a650d8ee529d258e4b0752199106075c76a803b24313b4e4488397220d46c674891b0ae875cac95c522181de4882b55c643093e20f4b554d3d9a7a489a727d4cb1c9d58469da91d5177e3edcb0856c5ad1250ba790c88d0cf61f648795011a0223c8290cc88316024e540c392189c7f2a9cb20508d962e591a879d0f31119583e0bd8b172c1d4b8e3ca8e44a28301bc8a054839a6234cc696888d07ae520a813ce9f204d3e8e43f90451f455436a86888c9f171a14338916ca1cf2be45874fb5aa7a3ed28d5cad71c8e46aab19d0672495574e24f850ca623193442f93aea017532cb2f55ada08a56b2b18d04d2b8245baa59cfb111153a26072815d1ec54656ace9142abab5674848567f8242453aa6cc86729b135869259486ae3f010c0b0815aa74f221c0778d3f274e5c7c6b08efca95f52bc44955ad8c8656b2727ce9303564fe2910d2211109365e33d8d96a4cb499444157459102195c25c9744ad6322441c896b09d6b22441218fdea78312e43c38e50abc71e1c98e56b184863f1ab57ce71255212c42fe538f83423b3a82acf43019e43d2715c8870cae12e4715522187363a52b82c0bd227d34ee441845921f154ee371953a9b33224c1fb8fb0a2b34564449525981d249628aac20322a944362b5910c9c0f1dac43386e1215156760b285ab1105564e7368ff32b25387e60c82a118353e7633d8e70a10f0fd41ce90869aef22245d9952f23a9555644985d31c8943fe44085310f064362879d0f3123643fa81ec61522855a9e3ac893b0ead3c362b385a49c9b40b4706d19f1126391443386e11c194b6e4428f6325b6485a86ad0d511014a6e25a929a9cc7398ca444eeb9dd6306a7b5c4591ed556b624c95ac9c13220c930915f8ff2159c9bf557b8c824d7caa151d7a3ae1dac445957b2b6952460b6889c9b03360c6bd8f629b17362c6c08f62ab6722140b095b2ae53221c2e693f89c93220c2c48d6c9c833c94a57538589224f12932c45921e949de443860f24ed47e62b68e56a19b5254a3b8e992c014b0ead792c31f8d408681090cd1c0639c28f7d1ef23f139962b3903e9fc739144474e0da472223a97cce912c714dce64591eb26e5386e48f90f89fd7467c3ca8fea9e332fe4b2e963e9e3b21ac273926ea82f4d1c7f987589acf0344693963707b2359aaa5cc8306763212909c2792425586e6e88ff324bd36f6812925ea20f22448628fc69ec7221484888b31ec5370e0bd90069e5f12e44288f2ea0c7352c6d990631b8535ae44084b90f0e195c27390d89abf357c6b591069f6b4c147da93129b87370c6de54a7a19639ec9574efd9dfa039c73753eda1e64fb49aed33126ba220a76bced71125481e90394a6a47f4cc48004f61a99621247d85593a85e54c296fcf251c893b8e44986cf1dc53b5e903882b21d14ba682683d7295545f6826880922f9408e49686b6a4a30e049284d55a09a45aaa4cc8930dae3b8aa34c7652db135e61038eb322993a5e13c840d1e2541ce44882432571478e44983d705d6483a902cbf918264784a3f91e9240a478ab17d62f20e54b5ead392d6a95f2114a57892521c95a66b4c8c24a5af0ef4872525f8b16497ab50c8932d42412aa41c88d05d62234737902f29053f467e09582a07f220c93090f4a72f22441239396a97b22441c982fb222945e62e08643246d5afe9ed8882a41b53247b853c387ee4f0a7acc88d07023d629b7c88507264dba6cbcd970d714c5e0eb9316a233220c06a815d22314dd699a8e6aa1af123425390d69c23060c0c290c4ad170f9cb455683ad06224aa65d4cb10a6223a70ece1d1c2245ca973ce4725ce221a845c3d92116224aa95c2ef05f62234447952b26ea090c44453758d9e4dd434f920d05de223441482fb2a36223a906c6cf1112090c350937585de223433f82fb111e467c9ba886727ce45a29bac3bb06120c1c93e90f126ea483443384ed215a1d829bad37509ce22029bad375058e219cb5f4ea59d4a2ac48e093b915162a2446a8ab2a2ff221444181110b1d598699883869d9321fc7518ec8aae355c44454efb85163bea9d0d3a110fd5b2eb658892a7874f0c4494f2b9e5622129a8cd2526a153b67f994ecacb7596cb245737ae6e2212a95c6d72a5557ee17d95fa9dbf3b7cb304e379dbe38da985d30b11215ad6b5a8888ae935d2444953f5a7ea2242b55cde72d554dd64339374a03334c480c55c5ab8a221282fd05f1121403e0c0900ea86750cc44255318f2e468272fc6411cbd55661c99558aaaf555c4484ffd9ffa2242b77c2432ddd3a7674e8880ae230c14b88555d85ae) (q (ReplayFast.packedGroup 6 0x224cb9597a3110e598c32b8880acc71e544498dbd1106598c92e8884acc75e8cb3187951126387443587c90f8a45dc3cb8799281222444448247048640946de8883110e1f1c86297a91e060f74038958f2c4e5a9c307940329ee56047f357a99122222470e886b0f2e1e64a048243204a222c3b296a69c3b5e8c4488dbd11061e5444987990f2e467c70e97a924ba2212bd4cdd128122224123824329ea222cb8988809c3b221c3e487c50f2e519c84790a29b7b5e8c44388910f921f146de888b1c3a569c85186571101387670e87970f325024bd497a32f3e22443e387c90f8a1e548cf8db92f46221c32b88809b7345dcac78e6711260f7444388892146519c739858b215a36e410e8337277a3674885840308125344a2e87130c9218f49af818f23363c6c0e481d32b563e34743826d113936e644990ed23361c4c88583f307da224c1ee888921da3b648cd8db90e261b94b50840310d65344a2e935f031e072444e826904e256aa6dec88927b62212856d0ad2e5938763cb879928125e8c44387c70f921f1470e889111121fe43ca88932e56091c81287c92f461f143cb87992812221cbcf919f211e428ca33858b1b7a114491594691116224c1ee8885021e4974a7a8f0329a23d0472f8339024644d270ece1d0cae220270ec7f9204a45dc44390a328ce162c6de84512b1e3874b1c90fb1ce237e46fb86b50f52386a87dc5631c6a43eab1cce551cb21ad2ab5ce7524c15ea63e497a30f8a421444054719e065d3aa30d4610c655e9e847926eaf47467c44897a32f4e1e5c3cc9409111251c4bd4979f1f8e4c9c44250f7a1ee220aba5d74b04e2405abd4c8910f2a224c20687992f465e9c3cb94092f5222043c3956b0db242fabd4c8910f2a1e64bd197a70f2e5024bd4556b8f323fcaba5d74b2ad55ea6449840d0eca5a9aa38c6cb28e15e9e3ca889310d65e8c1fb888911225e9c36597a92dde1cdcb1c971aaf5321ac8cf97a311125e7c4488fc7264e2212b8dc8911112090c812879511260fdc8cf9181209a3ec43cb8799281224fcb8d88832f5239d49d690c4af535c4c44057a78f2a05ec44957a3af461b943e287c70e261e1c44057a5acb64e92bd1c7951122222cba78892aae3434c6f79196ae9f0fdc0bd974eae37222c33f87f92e3655c2bd0d26128e939962288e64af3f22441c88888af3b2bacb10579b88b21dac3594fed89ce3fb2bccc88715da391c8e8caf52de13b9677295cd153e5a7a946d05711155d4e77c96252ea62a2282bc67f107a415c946578d9de6596c8e593a52f19398e3cc8e629ddf5e2477755cf97ae573ab47cbd72d1d572e5eb95caa99b53348e85797a99a2f029dad3b523a15e569da8bc0aad32c34ab4560d961a5832bc9caf916213a967528ae2af233a9457251c39d4a470a8e0d1c115c5596e8e08ae49de747048e1537ba6f63bca77bd37b1ded3be69bd8ae09d233a4477c51bf9d2246fa772cee51df13e2e7c58e6ca12f425c44353a7a74e221277ecefd11095c9e4339726ada70474b6951c79a4a471a720ce4111253f567ea8890a217442c44952dfa5be224a6bccd7911154d4669493509dbf3b7cb2d4f4d9e9a2242753cea711215076a0e8884a0ef044c83b56d7adae2242959d2b311215aa6b5488929b7f34bc6df52e3a5c6224ab1cd639112555eea64957aac6320a4b18541b9076506ab0dcdd32c355a1632096849e833d04449510d8f32443292cc17724b154ee3c3953aa5af467c96b4d679a3e359a906d3c924195566aac8890ad5b1b34b56578f8f0e50bc3b05787a85e576a97cc69f2acf1b7ca984e65910619047325781953e3a947789781162e559cb2392f92f0d5e36b239566af17221c5768e4723915e2677291beaf0f2b9457095b0af0b221c5768e4721cd5e0e4438aeb2166439abc0d1c315ca472abbfcea515ae470c57191ca9c37386c441577d911e0ba4b075557a4c2555c441577b90d64e5c7cf5779a09a0f647dd56df84862242993d3db264d469e8d396dea4ef3ac493b57778ed61374b535527aa4e220a807cd23201d3e264428eb11d263e22bbac4e711015dce35586ad20115dc60bd93ea9d5f3abcb5f53b780f20f740bf93e2adbf5b7c9db576f8ade428abb6d4d7294d5dae6928d1d2c6e404abb4d3a1059e4c02995ce9326555d9e6c69006aecb1ad43598f9527ad44be8a8912ea9cb47f4a7251519b5e4542bb1ceb124dd5d863c39008ad235a44449575f8c6a245c31b4f4d8702043c85d569997e247f4b4c4e0b9c163d32baec88d10561e546ba8e71125a522a8e3c87f24fa471abadc4d1270d5d6643f84591c25491644385b70cae4912babc58d1e715d5644482431f0d502e6498c950fd6502c7da88832ea74bfc4425429a852223aba8c89307b20bac0bd920eae9f0f748fbcf4121e20bec1e555d1aba22ecc8fb574d80f23612b29d65302f6221ab29c8851122219c1db83bd2b4e40941cb92c3213e2202956d5991b6f35cca9e9612a50b224484e9284aa23223c10f95109aa74f6c4424fe5911601c47f24e1b9c3643eaa4fc27b0506527c44551d39122043ca5e4e8b87ca07641668e8aa567043c9595077861241daa3ac4dd28e93fee0eb90349fab42f494950599e4a224a819c0792065495e446855f24ad4d3e4418dd51ba21fe4b90c451207d46d6a6588451f61) (ReplayFast.packedGroup 6 0x409434f86e3285e2fc4998888f2aae39248b38b9f255e4ecabebc8893002224cbeb8b9f1102195c57692ff14362a7cbc48aa726b648ac758889126aa4b7c1218397021e443c0968a8b2d3e589457a8887024a5f9c5d38b1717665e94bcc957f23865e448e591cf2e660484bde83072dfe03948b392af2fde223c95990c32716328c6678c052ba6222c5f882791f6e476cbed8c112f5641d450292b724fa4d2c726922705ba0b6c747955f0352412abebc88911224b7c1218eb124560e5c4408657110e6004321888327b6222caf4888d2fc637bc96197570b12467cbeb888ea5bf3ac4915889111120e5c4408657110e430c28d86550cb2328cc008ccf11262ecc6028a1b153e5e24553935b185e4e1496f96ff1f12043c9aa97ef22ce2e7c07296d702ca223c957888d18e2574c5f893b310c22c5ca1096d12c3e15943ed903ca5bf195c443891311220e5c449864311064f6c44592df0c525f8c44682ef2ef54b7e3b59385112236e4b91979f2b1a39229d9cc71111a1dac6178eb12eee565cbcf941b2496157c58b9421178e2f248f386c30d464ecab59c88d0cfe5acabedcb172f965a6ca74943f2a5e0f7403b81bd0329574e3b584dd111a574c33f883d0d96528c78a948b2fb64b32c01d0252eed5fb6879904d2d81568eb1f93652b465fb2c00c8673002195c4405801911222441cb8eb12456221cc0086271bde5c6c7039221111e600c87888811f1e4b7ac01c8912e363f2ca71888cb003190c26e862e9d0f52447438eeaafff3be457a57f5afea432abfed6bd2f95399e5d38e66a8432a7c8e1979123963bb48ea8fb723b651fc44397a51e72591c4478c832afe4034a1054919832306c85282a905425242be3d6252f8d5fee4339094aff35894b3357f7854a4c4abfac5a91dd55fce56f91d0afcb55fcb4d8ba71f6e5f926fbcdf71be643e2bf8d48b1e294dce6089372afdf03bc1cd96feafdb41acb6e4e67af2e399abf5cf951ea15fa62b09526afcf2c5cbe257e5977658fc902cbf124095f8e44185671f39574e6fa8df32ba55f8644882ef20bd50868f4969b28415f7e2b39444afbb1fe4bcd57dba33e48fabecd44724915f5e9c29248afab195cb3c53edab5e467c9f654898f32522292ac79924a94d560878f78aebb377c6f18de72eb94ea644390172751416e82d84930e1e1c22933c8831cd6499c9aa57d3af122a7c5535655910e2bb47239654afa31034af457cf82362212be6d0cb184d515e61395ef28c63c627e0cfc128ae1524ac157cba6d2573abe4ce4728795086608942126c15f1e57a97c59c8e53aa9b9cc2728fe52549b957c395ae3872a72d4e528ed47f68fe94e518523b448f29372aefb223c1c8977c9e772fec8fe4fe3a33e0ba47f15545aa8a3cea98dc07926355f065cf907f2d2e573c9024fd59122348c68f81131fa95efe1778e0ca233220c1c09118a40f481c449511b82c2010c88d57bd91220e5cad757bb9122090c7fe5795974e5e52ae9c6432ba55ee61eb95c8a49339b4a17868924915ede0eb80d907023d560878f54af6b1d5cbd9d02525722222a13c4d3284d5ec64338feca9cf539c44557af9a3e489c8cc55adab5a21fabd6cba920fd5a666f986b4ab8f0e04ae351efa99e322c8f754e5a9ca5a62931d45b2e36498aa7fc8810f0e139c32b94feae47409412187589b1b3634b9157ab97e231c4b4b8bf92bde30348f2966b1da2308cb4c8c191836518caf887352cb95c6e08e8884a76310349d850fb99261fa464a552faa5e222278dd5cd2b9536e6268923b1109404eb4f9620aaeb06ecaba5779aef2404aac0cfb52c41399eae795cd97662eeaa6cc4e729b14b3e3b595b4a2034c7c44e840722015c268ba970922ed418630086031ce2220c72893450e721d2483086030c0239c44418e55259d418683087149f3b220c3fc92649bff224417d86030c024afc8e993310ed637fc35986b908aa3e729d8c89124163f4a7bace6f00763dd26ebcdd71bb217549d85275a33e1e5493a4e919d22573454f91b0ac0331c460891e128fe22346428c0d2bde3f74a4a8c93192a4c0cb0093591ccd5bfeb7f8884a9f753e4a7d912caf534134415904aa90b1e54a428892ab2b223433d95949c3b599ca75960d1c7b391cbce4e67a8ee529c61154e7859e4852851c88114364e2c853535bac824b647725363a99e4d8c9ad525d8f021d8c3b05663ac424b6477b5503911648541f382052a06034493e4ea185fa087c9ab4dbd911e0e44af5579f9fe65dda7d0c7c70f8a22047d0953b24953e86440879511263e84435979f0f2e1e649a38dbd12161a84750944f2cc6222abd1c8931c22478ab31c89109725d3c4434fa191025e7c6de879511261e643cb8fa107ee39cc6e8934711225c4c9de888a9f4312e4443579f91225e7c12188889ccb220c3fc8e64af3f22044488795112610348cf979f1f8e3e84ab788849f4322443ca8893081a36f48cf84b9110e0fdc7d0579f872222226dec8911b7a220cbcf810f11095e7e3cb8795112236f4441919f2f3e598cad797a3110e1f143e4925d2146519cad391770f3250243e387c322224cc47fa888129ce2204449886b081a563caf196a72eee42b46b58ee90f0e399c372910b0ec61da443f8e3d111637ac19b83a7113e01e476c86c72ec94976bd1908f110d598e44488910f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2244736917f08b2537c729888d1ce20e047e756698d9659a2724ce231c923ebc9598dff1119574e443888920af5b4c1fb889105f64b2c07793971d42489c9bf8d9911164c9c82b8fbf11194dfe44882fb0b824dfa809c88315124c1480952cba5962244ae993271111574e4448fbf2ba54b2e44592cb2da6453c7d98890a29f1374b69980111220bec92396b111114b2e26e96d3300222043c392cb11165b4c8a7888d29c64e14ad3969111214e16b69914f111a3e841fb980109ba22043c39291270a1dac8d088911c120bec95f91d32ec2528499886e522fa49fa965c8870b6e2144a2394ff09724b2cba290852cbe4d14b6286df0f9659bc6f88de92b1e551c72a97918e721ada8a7c88b3002453c2df9790ada71374b6956bf91224c9caa64fbf91223efcb5f56d3ada660043218e0711225e3c435864329a218cc6f785bd0b7e3fcc7b2578f881a5f9cbc74e079112381c4484fbfadae4a4c8cf8f329c0f5b4c9ed8883264e223cae992b3a5665b5c70388929e1348ac7499134a40b333c90254bba97639b2a0ed22b1d2650727d5d71b021e5f8a805c88d24fe3c8480597a8a94357fc49694a0ada75b4c44985c13002190c7d556d3ada63c242068890af7f57445fc5629954e4d6ab69d6d30b7e4e1444052cb910e2144965566d98e230149d190cb29d6476cb5e97cb2cd956b66f295aca8af2ecc4448bf1174e399c5dd8c1128ae4784b1456d3911e5b4c2de8ff32f7e2244ab395791c12043c73995a71e12170444595a5112609e43b584dd111e60043218889072e090c780958d233e40b4aff906711023e543c3929124fe41342ed8fbf2a715efe784888b2da6170444985b7110e2234be88890afb704448cb56d3b002190c44788912da63c24444839704865534ac68fc7233e3c84bed86432f7e600444788912da622241cb8f0904863f1c8cf91a11c125534ac6876b09ba6014aff97ab2ebe18cc6f7966f0e8e49242af92912c6648f493f85e322855f6e443885125424b2ca7f8e70b00b1d4431951a18d3e1b7c8d057bf911a3c24c00864311122244b69954c9e13600432184dd1e1221acbbb8df10d3e55e43194f099e1216fc9c288809e13600432188911e1216dcb69888f10a25efc446876b1112601444897bf111a3c24444888f2fb6538c9ea8247111648ac81e93bca7ab224444698010c8616dcb69888f2fb60e5cbde958d233e3c84baf8def249250844405805a5424b2cc0290252c6624b491f94a1233e223c4288e710d0e521c9ea966f2ebd52866fc94a0ac6722343b595ff1ce219ecb198f20abff37e4aff5805911e21442db980125964a84448888d0c865b4c44497db072e1dac26e97bd2b1a467c7908e711bea37e422a850d0d663fcc2b785e11f5d40f60d381ab28395086a7f97dfa5524c92784cb9f1122190cbdf888d1e1216f4bcf862b2fc6043c58b8ff3110e223ca718ccf19461dac617922b11120e5cbd597df28ab2a2c9dc8889072e2ecc08792ff110e31c46028bf1153e57147f08ef102ba5e94bc692af2c8e5cccabf8fb723b651fcb359495184e3044be591b12f8d3c26c00864311225b4c443888f2f7e2234a718ccf18e2328c3b58c2f180a2fc4915888917660e5c5cf8f09204a5f6c97f97ab2fbe2a2c9dc8ef314363b94b2d97a52396473c54f8fe12b8a5a7c0ae92af1f1255fc9da8fb723b651fcb359495184e3044be58b172f8d3c2644797bf111a600432188912da622245cf83971766221ca718ccf18e2328c6178c0517e248ac887958d1e124bfca2a8a8b27723bcc54f8fe12b8a3bc4b2d97a52396473c0ae92af14365a7c7c4957f276a3edc8ed947f2cd652546138c112f962c5cbe34e4d910e30147f095c502be0574957947b162e5842befc64329be4984bef57aba45605947f057db91061fe478457ef9bbe378c93f5455a45604b47f04f098ed6220c7048e490cea3c22bdfc8911116223cc008643229e221c2db88512da65efc95092cb111222443b5839720024a4c7e5933111064094bcd955328a94dfe448876b09ba219c370888921524a128a7c89111125e44ad385c10b7a3eb4449979f04fe09f4177862b2e064004949977b266203a48a78f4326fd5e464488889072e137432196d32f7e3f2c9cb90251c0e0904449922723ae2202bf3c5c111254dce8ed8e6726e55f1e57697c7110d4b7e77c92d92c495236bc497a51f124bfc5448ef92f315846bd2978d2c8e5842bc7c86b0c65412eaaf94f107de412abf2d6772fc9538e2e0886729c54e7e7c490b32de13e26b129798b00348ac75898012b4e16dc2e085bd0b7e189444388911f124e7c79c811b22b23fccbbb515991260bec20691589f1322444448f8927b6220c9939801111e170444986250b7e16f4bcf840d2ba6588e121840d2c453e26c0085b71116224444785c11126221c31186210c4a16fc2de86432f3e5f4444697e324563ac4444935502ca0e5c7c4810f048610343b58ff31102144cbc78de908ca143424c85d70bb248f48a1958d29194ece57a97c49afb5b7474251339b6a44ca780c2432f7936e65f8969aafaf58fcb4753af8c86217c41393aeb003301450d8a9f2f122a9c9ad8eb1245622245d998011126333c4488ca3072e220432c86551226195c28d88872fae21ac20688f31b725ddc85f95971e025bd48018d7d2442) (ReplayFast.packedGroup 6 0x5eec54488830c821fe42b38a9f236237dc9a78e912cfe30bc4458c8324563f84ab3919f05de4684790957919462c5c8618e71095e43dcb5282ef11120e5c5d98bf1140e46fc74a8aed2f4a5e34b2397331f6e59b457a8a1b25bd43de7c186e52bb63cb4a5b886110ca1cac39890f6aacf1e1c27394e311120e5c617888b237e46d47d88b1719463f1c88a9397204a559cabc8df51f3e0c9c8cc50f7a4c23fe487b50c39106190497d959d1d8e162487c942f2ee53a5672781a71d2937d6779965b23962e7c7768c05199e2fc4445900d18e237d43728f031cee430c73681a721ae12d4bd28e512c8e39c4b9993051f6e3d6a6fac88b07ba5722bddd24d1e12223ca718ccf021e4bfcb3f8c2f17e240346418a07237e48ac4448bb3072e2c5cbdd8ddf1bba37d4a898a2f1c9a0bbc6388a1b29fe3bbc7f09641194605745cf94a7180a5842726d7bb021e59fc4448b17072e4934784888f29c62fc444591bf1f622e7c6028ddf1bba544c5d98889111e538c66792ff185e48ac54f8fe124aa2a9c0ae9641294e5e94bc696472e6655fc7db969b23b6304461394951d32328cb6b966aaf7759fc58b924d1e12223ca718ccf185e48acbdd8e4d233e0bbc4408a1b19462e7c6028c7111120e5c5d9810f25fe2fc4447900d1906281c8df887f153e3f848b39455154e057485287f92c82584479097a52f1a5854b6896472e6658f46f18fb7214e3d6a726c889173e59fc9268f09111e538c4458fb107ea0fbc08797bb072e21fc5d98c2f17e2281c65196d7222a31c41c2837d24e6223ca718ccf25fe403464191bf2456286c77796411c993d6ebe39456af77043cb3f8889072e5eac784888f29c62144b1697bb1102139c32b88810f0e442c7ad57bb872e48ac92a567facfe0e5c444567f910e3c2444788512cfe3c24447888710a216dcbdd86e5110253fc9228e2b278239c2bddc8812f760bbc8cf810f249a3c2444794e3199e221c42885b7185e320c43f922b248a12e47158a9f1d06544c0ae965929fe281c8df92ff154e5904b2d9783110e31c45d98ef321662bac8e48bf1201a402c3fc8a8b194646c45cf9625239e286c57a91d5235a5bc4bf2567f910619043fc8567210237dc9a7942f1102221c2db86572782597a786c6410ff2498478657bb9e12223ca7188811112222c7d8810f110e21442db922b09ce12e43c38e4f1d065eec13f86e5213659fc76957bb91160f7486d54bba85e52ea92ac1a703565bfa805c887248a16dc32b900aa49b4934576888710fe222c13c8889143622045d982cf17e23c244478a07237e139c3c394e3199e56946388c0524aa1d443a6886110ca328cab397bb2e36043c4418a89162e19043fc85671d225e346fb934f2a4e5e94abc8a9f1c76591c92397f52e66144c28c8fb7145e3cb48ed8ef915ea5f14b5e97cb1822309c8f2966b1da2308c6068bf926ca41d49828fe728295eeebdd94e3111609e44408243072e48ac8878fc72b1a0c1c93e934b05b60b74bf58dd11cca3f841c2904aafd7222ca7195a5233e3c841678279245655e4bf58279070a412c7f057eb91065fac3208567209a37dcb608e6d24c2398c758975ea4ab22241cb824324aa1fe49ae5255a49a221c43f888b1112090c1cb82cf1e12223c91597bb24aa37446ea8e731cca043c780910f1fc20c1c782541587ba5052b60d4b7278a39c474f96c11d8d3c1609281291e09495644084e724aa42742de85bf2b254956bdd888b29c6569444084e704860e5c915910f1f8e467c8d08f212af249541218279060e49f49a582dd05b60e5c1c2904b1fc1495644197eb0c82159cbb18df71fc23a547499255249250bca5b93c51ce248f42ef9194a49b222c784888f10a2222444084b90cae16dc121839709ce3b0c3c394e329fe5694926874d2b1a3f1c8cf8f21255247e42fe524d9e12223ca7195a5111222043c38ec309ce090c1cb924d110212e432b9570a49b5634a7f88811d86139c42884b90cae16dc12183971f8e467c79092a90bfa4c942b6942f2e893c264488f09249a4a84443969128562202950c88b25425ce44414f0991223c24950888327b62222950c10f2542493417d92bf0eca19fc44493db2d325b646f48ec908c647d47668f618d965d82784cf091106159c32087f91bee222c2db924d245622447b0969110ce4ffc3cf96cd2f4d3d8644488830ace19049a787f911160bec4408f610736220c32085b70cae12e476184e70f0e5c248308639217e1624a174f09912253fc78452a1a66252f29ffc5b71056219c9ff4f0991164934784969128562202784cf0905f6222c7d883f307da3d84087839323a60e1495088809e134934a158880a54316dc91586571c564fe49508f091ce246740b0812529e204a4978524d9122493494b888327b6222294bd07311115a666fc9698a49b222c13c8891249a4a5c444524dae9e221abf5c88b059e220c3fc8567203a01e4bf5529791223ad47618880a5e33a049788e6e9c6720f433f8e330eca1b2c94b92a32499574ec0096d309ba574c2db876b1122491c7e99025297a4cc4aff888926fe3efc44696ab2cd14dfe44596d31122222417d939726fe415ca6593bca0af5b4c26e98011122574c2db92471fa640943b596a710ca2184a23888920ae52f499895ff0c864a8431b8def1d9647d42c88e492662)) (q (ReplayFast.packedGroup 6 0xdf41c292c907ee0fbc1fa8c8324e63014bd797c0ab6b3ac474457c1973e2e9cbcb88810f0e3a745768a1b185e2fc4be08e6720ea3044503962b0ed6306c85295b50e1614b486752c9912221ac43392c92965468687e91a1110d4246968889110ce224c435888f05f64afc84888892a22222cbd78880a12343f48d08886af5f1d947b050fd90ce224c43595d2a49b462444951d3a5a222440878867112621ac48b864123a64be4926961b2af243f4bd790fd23a64be448b92d11122043c433889310d64934b0d95790ace1904758862911120e5c9ed888b2aba42440b2816302be04b4093812b288a44548878309218a01bc13f8f8307de0fd41d494f1269a45246dd913ea12322441cb90911e523a4c074804511025224a768e75205a441abd7d75f24c239d444483972f5e0c2481690c5008a443c0968fe0af5f22441cb810f2f7a4454769824102665eba87ec867112643f444351d38ff24b44448810f10ce224c435888f05f60e4c8e98fd3257e04b469e88930b6e221c79a8fe104aa222269ecd3d0b2e51a4445945701de0fdc7f08d9b1b31515e433889321fa221a69ed2d110d6219c449888f23a604b44488641021e34f4a2b936e9a7b219c44990fd110d366e6cd8d3ca5a3220c96886410ace4d3c44097870b1216f4b7b4ed79126170476b52d190ce224c43589171122220c44493db111622043c392d1110e544497c978b023a18a4930924d2a395e2e5448a9f14365a7c44186410ace4d3c433886b111222449ed888b25a2221ca8892f92af25e2c44083971126245c3fc8c2f1bfa5be48cf82ef1d765f8c08d80451fc218dc97d8eb11ce2398ca1790c6afc72244433889305de220c3fc8567233e3aec17d886b0c825f8c5038dfd15124ee450d8ee52cb64e949a792f92af240345768887199e328c8168e752492443460296a51df2523457a91cd162e5f145cf966aadf321ac44186412fc65be43fc856721ea549c433889127b6222ca8892f90f0e224c4328917269e5b8cae48e771a4e04640748ffd2f5e50bc7369001204a0c9cbb99761096a54343b190d3106e3ac47fc8f62ab93220c433886b11224f6c4458893272e3c0c1ee95c8aa23224c448888f05f65a449cb9510a5a3220c43390fd11254a9644184572549468644091b58f0e3a72ab3c88724424e9c0229226acff139c32c8865232d43f644087871d3a5eecae9d5d32f995fb6bf690fcab0b01fcac24df7af22429274ec88109ce3a727e0c381021e0e5c949900310d65dda8e8c88715d642cc8e84fd19fa2150c7e057b9912609e4bdc50f3a47a43ca9b0d0f1199a328c9b05231a4624dba969d2c706ae49ca75ed6d32df15e2e8e1978aa1f70c24bd75473a8e643ec75e92d2a4b758dc92d8e6a9ccb22343fc85670c82569c2de85bf1e823fcc826950d0cea55e4930925f1cca114408797ab0b495eee2db97baab035604acc57bb8cae3c729bacd87224552f643594bca59b1f748794d5591260bec69397af03063d0c6aa920eadc72184b71555d870a5572964c397111a19fc41e8893259238447d892cca76716dc32b921ca49b4b2c92652df9dca589454f969e9f4b3e94879524fa37e2a9c92790a725be4ecab00c6291c5d5486206954caa7b4c14a9e9520adbb1e043b18758ab5b21fc2688de32b595736ae6968eab472bac44393652c7e568cb6e8de32c01541ea839178a61b0c3c98652dda5ba4dd2b64d7912be14fb65818d5b16014a8e6998d312a5d5e466ee8ddf2a2552ee6f28de72a2546366948d2b2a5d5be6be696f90dc2224ab7cd7cd2df22244449882b0b82219c84e90dd231a1e7ca0456f9af9a5be49265239911e224c86f9239299650d2b7cc8911126219c37096f904862222b7cc89310561704b7c524daf9a224c41585c110ce1b84b7c902529b222027a6c89107260ba47a657cdaf9a05ec926524fa49e3a42be6c88729fe4934be6888f2b4e220444888871d8622241cb88510972195cb44878709ce597c343867b1be6409498e94bb268a37bc6f497910c5937ce7e3958d1f96467c79057cd910222444438ec311124934b958fdeaa4354849895205985e50ac902507f973e3a1483f968ea8af3ac4baf555f911653c4aaf921700ea0a9c8a4566b990631c45f897331cce3edc60891e128fe59aca2b94951bc65f32b71c769283558069c1965ca19b303460895ef23c24334b008c232dc64aba6fccdf91be61aba969cc93192a51cc9be87e926514ac6a4a8ccf25615446a889226a5535bccb2c569dad3a309aa5dd42f0972214479793c129764aa4969533b90ce5bea784d76311054936448924d1e1222241cb93270cfe1d9499d4f09911249343b2867f107a3c2444786cb254648f49f68880a59b4c9c33f883d247e4b34b6453ed8d964f6c4419327072e1e1cb6b96ef27d95b269ed8883264e1d9433f86cb257e48fcb64533b9bf237cc357933b2b194936440924d1e12223ca718ccf11120e5c5d98a072f762a2444186410ff2159c54f91b11bee4d3c748967f185e2fc44458c83237e48acab381192e36046c7618f03162e2bb4bd2978d1f5a591cb998fb7236a467c81691a11e42328c73a95792492286c96896a52ffe59b28dad4e311163eb458b878709ce159c3fc8c2f236a3ec4789950d194619d4abc8df4aacf49343c38f09111e538c6678889072e) (ReplayFast.packedGroup 6 0x52148cf8ebd1112223c07783930f3a1e7c441888129e6451c9c396fb213a5d8c37497571a7e437c91c804529964f1c7508d8b1cde410cb3c51b5a36a3ecc875919f25a2222433f883d04860e5c993958d203a157c44094bf1fe638ca875c2ef05d2224c44785c121d53ece7d98e972bd222241cb92d104863ecc44582cf236a467c4408ebd25960c1c184827924fa1e1c16384e729c60b6c16e96e3021e4adcaae902d244e412c95d8e8f1f72433c8698eb11ec63cac0d48e812f525634bf790452a12471ab71c88125a2222c16795e91112090c13c84e7236a0c1c184927d0f0e3ecc9658397233e3af444186410ace5b8c97c87f92c363aecabc97ed0236011489b8ea321f240fc7f0959d0dc652dc95257ed9106220481697ed1cea1964432927aafdb220c2b38641060e222c8cf8881205a489c73a806f1d1e4984bf68fb928ca1f543eb93289d2f538c44952a5a54a39c2994d329219d57a67d992d111163af4a7195e89f674b4444591b5111e0bec7d98e0ca36b46d49688f01111157ae370886727855ee643186590c6546d644191b527b622228dac88b25a23af48da97b929c657aa8dad5eb236a57ac968888b059e220c2b387f91d7a3a5c13c950d1f2a4c6a8dad4e3112557ae44592d1111e0e4c44188811d7a57ac44991b5048622228dad381267557ae44782792e9d5c3ea65970f2bd53af696888871d7a10349c84ebd910e220475e888725a2222444093911d863ad275ecebd23694b2e96597cca5a322444448a1b2f124b4497f8a9f154e5904b2d909111023ba45f895db0dc61b7ca158ccf1126139cbed8c2f22ce2c5cb2c900d28663ac48cb926119462a2cbc08b9f2d3e5894ad89647276a3edcb9190250d423fccbf0957924962ecc638957f26e6222c372974ea6e7320c9b990f31d024a8cb4d8fdd17f258fc5dd8ba728425f1ab91d09111023ba45f892d12fb650ac44995db0dbe1b8c27394331d62465c930978111122e7c58b8a1b2f124bfc54f8aa72c82596c545969f2c4a56c4b2393b51f6e328cb2c900d072e459c08786e5199e30bcbbb96a72e465f6c440942b11264244aed86e51dd25d3c445572399064dcc95797231afa5eacb378d60a6e7286cbc492ff153e2a9cb20965b15165a7cb1295b12c8e0e5c087888109ce1e1c0ae91191fc231c491590ad1d3a1c2cbe38c0518364dcaa19d659201a4b44bed88812856224c58b8889072e459c0878a1b2f124bfc54f8aa72c82596c8488ee917e2576c37186df199e139c617943317663e8464191c3204a1a847f997e12af2492cb8b8ca318e22a2cbc08b9f2d3e5894ad896472e6655fc7db90f31d024a8cb4d8fdd17f258fc5dd8ba72f8e53fc32b97dea1e72c5cbc48aa72c82596cb4f96252b62591cabf8c71201a4b1c7378e7d21e65a6c7ee8bf92c7e2eec5d397c72dd638da879cbc92f221a9c35190f2a387220427390912d4e5ddc7d08c8317664b44bed888922ce043c1cb9433255e5964a158893162e2a7c8e18a1b2f124bfc55396412cb6472c7748bf12bb61b8c37286df199e30bc6518b9f1dda5c8c91597ab2ba650749aa8d612f4a591cb99957f1f6e557c951969b2bde2fe4b1f8bbb174e5f1c8d88a8b2e2e1144786555f9126100c204876d140e4abc58b888b199e139c97f92c71cde557c8538075053e35f4a018f7b15160e9c73296749ac3220427387870b6e2144a7f84b90cae58b4ab88d612d5d5c8e9578b171102139c3c38a1b1d3a3ce4545969f1af93ce6b0d97169f435964444839725a2043c84888811dd2222caed86e52856224c27387872fb63e8417d936f1e72058c0af922b008a3a74b9188810f0e4b4408797db1e7248ac74e942b11260fdc07796591f4222241cb943322ce4244774888b2bb61b943b68daf072e043cb7f8e6f25b64e9c120932100ea0eaca015723ad4e5c8c95f93cd2ab21024b8c9567244e36bc90783cf26995c6617d8fa1072e087ca4b97191f2a4b326d7c89305f60e5c445821d2e321f741a794f91b5e355403794972e6d35f65f891c32f122a9cb20965b23962e7c77696252b62591c9da8fb7140e222c57697c71cce2e9caf78bf91d0a41d4963807907ba53dab2cd7db110250ac44990911dd2222caed86e52e9e223a969d2d306aa4b1ab7fc397021e22043c396ff2ace43369158e9ca6c74f24b5355efa3ba57bab3ad3ef2e2d57be60995ef292a4b54b3a9362afb742449688889110250acaed8ee9199e2fc44488a1b2f121b7c44385b71102139c371865724f63bc4b2d978321662a7c8e18aeb23924bfc545969f2c4a47448e697db097242b43c38e9d276630bc1cb8b172ae250fc65196c5299a223c7db919d180a2e7c5458aeb110e2c5cb22909f287e281cb378ba71cce3ebc866860117f259646be51d389ce195c9375091a5a2219c43588931122043c84892f911021e1c44483972dae474c3658765297e54a4b77958d2d65474e433889311224b4454f91d3151643f4848900d234221ac58b88810f0e3a7477892ff14365a7cbe393b92f4a5894bcc978d299a22248b38b9f174e5e5c78d8e1105f6320c08796d718e2328c48b8c2f17e2399c90295b5199e377c852962b180a3042adacbb3177658fc5e494bb2da256d48104e1190ce224c448810f10d65b5c638839711022c5c6518ccf25fe4afcbde91151c22))) (q (q (ReplayFast.packedGroup 6 0x3ccc968888d1122546444493db110622043c386cb2dde5f82799cf33233e4c2a8a3cc73228e2232a8cd2d1111a54644488fe305de5f9abe9cbf92c0a324c64a83632fa55466a8c888325a222344448f59110222440878381072e400ca6c960911225464441810f11120e5c44592d1111a0e048019293223222043c384e71eb20f5c84d913322ce39baa6cc89321765362be9d1df28fe3034b2094952b3e47b4b028eeb192a38a43f29129294e5f4a7acd51911064b4444688891eb2221c2db888109ce1e1c32b84b92d1222440878381072e4a4c85d95712f0d426e13c944ea52721ac94951339116223410391329eb34b44446888f1eb20ba44484f5991021e1c27392d1111a223ca8c8883111622241cd8891021e0e047ac900321764444928909b28560904123886b0dca224cb5397a329061db444393b3223a01d47bd8d6f28755466968888d2a3217048f58fe3112147ae44095190dc2219caed889111120e5c44086412a32170443391eb2c1e21143c384e70dc2222c968888d059e5b7c84d954d2a423fb49f7926f21e20aec160840b1e4a221c7588eb7278a01e4793938d040e3f6c9fb92df05420aa473792d31e55583e968888d111e583c1748890ac1f223c444839b2a3222042e086e110ce190444592d1111a22448f5960f25d2411c44394cb231e4f4c91093c704aa0c449ee933aac1f220432095190b82219c8f5888f11120e6c968888d0f0e139c370888b213650ac16794c72a9a3fb493782c1110e3ac4077960f244234fc022902f06265c3c7dc917aa05f22346b4902f1cde360489855a9a37256a29b0d1df23f64794b5d91e92b3e326c9b0551991021e1c27388912a3230bc968888d1116224c3208bf118e622241cb8ec3249a55f443597bb0812100c85f8b1715da1b9437186df153e59d4b8b92611e72569c2de86a12b2e3a6c318967f176648ac50d91e3282e5b7450386550a265e246028c830ed2560c51790a71dde493cbc6948d2ffa53347db91df28fe47a4743810f2fea328ca1c4e879fc23a1c95e94952b3e326ca038e292252328c83d557d9d862244444888111264b4444682ef2a32222cabe86e52bb6562cbbd524d8f0e139c447951110d642fc37286e30dbe478cad396749d87221c8598aeb25a2223444488931102224476197bb2dae2a249dc8ef3072e3f2c8128b9f194612e432b85b70f0e54643208bf118e62a7c58b91d32ebe3bb443088650b12162ca1790090ec63a448d8965b2f06591c9da8fb7249a4b044288e6923ce59f49fc946f2c4a50fc5d38e672632320c902963f17662eea98cc7cb2639493644982ef110e0e5c76197bb1f9609049cb888f1126221cbdd82ef11165c449265147a28e4c6483d91291eda38a288bd2d91c7d5cfe8948e28a923524473d973ea3c34af47db949523ba567c96a941f29e54cbe120932eac0b477c606947f2c825812969c167263d3bbe77292d91ddd58168f494952c093c667338ba723be2eeca3f91e91dd63bd4894907b1936567ca4a92bd2392306c60687351e315466968888d1116224c44088912fa210344438ec32a9a222296fc88b00ea0aac7bd52b1a3b64af4a3f92b0a9e73bac64d94f31de9548644890e523d65482a42d48520f548768099598aa0f56848a3513b993638a4a79d07b225150e677592bd1c5250e48944f6d9eda4d6e8f6941f1eee320abe9d47920f631dc98c548599363af663b9146a3d71634b7b573f9832306c95782a905425cfaad4ce2919365fa683d91baafeb220c86597f52fd146ce8d98c252b513b866118ee0a403480464c54cfa99e47aaa5fd4cf1919507ea0f91eaa28f507c6465641982630a28efcc1123bd47266088c289de73bcc8e451c5a38a47228e5cef3239546e666691b8a37b33348de51bb999a46ea775cccf2371501e66791bca253333c8dd574b90ce224a880d1011121540e45e9502aef7219cbbd5189a312224aaecd5d911214ec69d888909c971b9472556099a625822928c10f24a1421e0f390869e033c0444855c7ab8e22327f1c2ef1fc5488691088849b43135c6d0531ba636222ab8ad7152e95442e370910aa6a334749a851a39df2468aaaec4032ab95f46be88892ac5f58bc4434ea19d42223a9bdcef926f53a2e1c28e8aa0ef05fc83b561b89da586a77cce911df15c3eb879128ac1334a40eb80d900e605ec1ec9608a877075c06c9637287544ce8999406a5a34b444485477a8ee3bac6114eef9dde5902beaceb12fa943a67db91dca36b04847f0566580865992bfad0cb0b4e5fd2968d2d1236a104420688930b8220ac874879f1102451ca5f9726a28f4b448da82c511124b448da840d11261704208882b21d2467c8a38b9f162e222c50d97891de63af4a4288812fa64d6cb2d91cb1dda0b3c5f8879f0f3a53cc4478393021e42ec7a68c7125fe328c203840b22763ac4a839763243a2a2caf592df2b62591c9da8fb722ce2a7c5038a1b021e4bfc602888f01de0e4c6428ccd2a324f1ca1a92d31c6e399c5d38c1123c2445c7f0922b04a22ecc86a8bc71776480cb1f953f17f247f4af8907527222bb288bc129222d44ee96882cf1d7a46d420688930b82104441590e9233e521444491471102223c1c9810f217603bc7b18129024a57acb9d8075227602c4b228d5ea28f4b448da840d11261704208882b21d2) (ReplayFast.packedGroup 6 0x5afc442888d2dee5b5cb01888aadef5b5c44696bf110a21fcb7b96d7111a5afc4458889110a21fc9979746adef220cb7b8888a65f16344498891265e5c4408d886b28e251d4443574790fe223444288892dae222cb5f889305d60e6c448932f2dee21ac4409747200a400cbbb56bf910a2234b6b96bf2d1649d443f888d110a5b5cb5f864708b22224021839b11220ba412196b12e362204bad9525110e3ac407793991a9a46947a482bb20f15ac643f888d110a5b5c93a96bf1112010c44882e90c8e5ac4435888109a24e1c7e28887244248dc2ea8fd0ad173d3444156bfa856220293ac88111165b5c4448885111a21fc93a96bf2d165bdab5fc87f111a221444496d7112613444418891265e580c43594592ea2221c8e997a10b923754bc3568b911a580c44556f791260bac7e08890ae8f580c43f888308b2224c268876b11224cbc4358e432f42221cba886e52bb5580e4498891081a4cbabd0d5332f4149d644696d7110a49d47a6887f1102220c32396031a625b5c445888d111249d4a63888507362244bad82e90486221c077958b2e8e5bdc43f888d110a2224b6b839b111649d4a63960311220ba4121888111065d6c443968b2e8e0f9c9ee82c12d7e0ac4a6588451ad20c4c9e3568ba72e4b0c83c968aadef5bdc79e95a72b0a5cdaba3c86b2e8e4e5c961968ba0865a2ab01d275110a2234b6b8f4d1512281443f888111062a7c8d88647111a5b5c445888924ea531c5f891bf15ae40ec5cf8b171dda4704442944925da591cb998fb7176655fc56f938b1eee31cc44882432eb6221c5768e4715ea3014a759609174e2eecb018bf9181a5904aa2886b14363bdcacc937726c25f9cb5f5545911a0f9c44882e92a8a4cc41cd939725864fd4821926500e23d0caba93aaaeb75d6c43590c0a4eb50ac440532fae220bac9cb82eb23123c0c9975449a37e2a7c88b559795ae2a247488adf11064dec7739442a1832244aa6971b0cae5492a21d4eb272a2b5c70e94eb25ce54f2824d18d1bed5b5eb6b88932092510c5cf88811112221444691bf15ae40ec8e0887f112210344798b170ed6134c7768c052eee576c7e08787204a1a7c3718a9f11065e8488b84591e7e191c860978515be384cacb56d791122214b6b9049112243c4a21888f2892090c93a887f2a922202b6bc87f2dae510ca588880a8932244b6b88891aa6220ab6bd6d710fe220444694492886223c4448885112244cc12192752a932114aa495550baa3f42b6bd42b11015126824944310fe22044478889110a22344418891108a5afe2689427270e221c864839711160f9c15893891fa21e1c37082c1057645bc73a953b2ac608146d180452a694126a21888111122214446887f2092569cb5f889302f6221c26886572e62512444181112dad5afe82495a7288622044448885111a21fca1384d124754126a21888111122214446887f20925afa7b5cf6b10fd5afe8c1888b2d7e3ba2824c87f11021344a21942711122214446923b0ba617547e8c7870dc257b2b01cad72c7e3a1495193132ca948ee448923b2a99581e50d8bb32c0e5362a21c88d10ce224ca2188852c062222a21c889110a220ca2193db1121510e446888511122204433889310d621fc26888830c8e510c445887f10ce21ac44688811112460c442544382f6221c32b8891203e0e5cb9582ef2585460e44988912b4a0bbc7d691d704fe09f481293f4ad1734c46978d2907ce5a2c8c18f432885455e5d9960d260e5ad29bbd5f126ee455ab01c86b2c0555c656b9570ab2f2224448888d11260bbc7e0888327b62fc422c8647072e328c26e876b185e2ecc58b96472e6655fc7db95971106191c449888d11220bbc6518c83111e31cc435886110ca5d1c9618fd1209238bc700951321963d62acbd7772b2e1d6c34f942f0dc616247f497a11fb2221c57692651c8e2bd435394eb17922e9cb2697d2aae3599c71e51339122043cad0580391220e5c7e5954d3005426e4488fe31f81440e6d39102ac075b5c0878890ab43224487896d6a28f224c4358c731122328c2069147185e568281dd1c123955f4e641888f18e62234bfe97d2a157374c6e884db2155385643f90451ce2385481d4fd591260bbcb6b8fd5022a46229fcd5a702f64fe2a6ccad7140a21fcaf894d9297639fca6b9602a2335a548225293976655faa6ccad72be24a8c8c6952f1daa5362b04d69b2f964a8c8c68ed529d5455e502887f1102286c8ab54d9a7063ae2851ca05214621fab0cd4792da258628f7d1b723dd4d9e9b38f1aa9e7223c64194f29eb35a6c9584e3dade238f4ab457e7908a32129e2c49327895a2e0de968aa2af4e2c75c55a9a99e56a2799d41f23da4034642547d9eee51f2b64d6c921495bb6b1f8e852dda56627f2c88b04f63f92bb6d3ed2ed9541e6069506afd332247148c9d2fd147265fc9495181a4722a36cab1156651b4989816f1e6544eea0f8c771dd652fc89d52438972490ab4ac7870d965a5288bd1171d2150f671f943c9e5f1b7c79751e38dc21b948f14f679ece455aa7ecc1928c63c626e6cdcd05b653f2a18d34328614ddeb79952ea9e7567c80694f2a68f4d1c9bb512382ea448aa42d48522513cce14e82a311395b26b6491faaa334abc0b89490a9e747a4a7952d1a5a22234a8c86cb112222043c388892dde)) (q (ReplayFast.packedGroup 6 0x2e7c8df8ad720764704abb95b1239e301444292ff2ae24ed47db8aeb15ea5b5c44384b90cae21fc268888f252253fc856923d236e223c58b82bd262a43b486593bb29c146de8db8b1726294d163c38d6b0ed612e426890452e8a19ec9a2874b0d7146de44390cb214a15b496e917700e2356cb135315a3b62e7cbe18e67257a4794a7996c7181a455c5fc4e85a57a3a12721ce43110946467ea9381110a3c044444e85a3ca3a148c852efa14e328c447900d19062b5c57696552be247ec770965719364bbc98a8c7718f231c48db95a125d6047c54551ef97f23034b2096c71d3247ec77091ee9fab4e0443f876b1faa2204bda888b2f663d82bdac76b09ba5ed41ee96a10dca5ecc96757b590ce1b84bda4fd59faa2ecc5cf8b171b32391c78c8aed15ae28144448891110a4f6c5458e9115be2bd4a758ba7237e40ec77691c12f0a591c9da957f26ce4e04440887f1c4e475c63892ff19465b5c6178c052392561cb2a4fd591122ecc6518e27162e36647238f1915da46fc56b91c12f0a591c5f8888b180a4e047ea8c71110a40ec5cf8eed276a3edcb6b888f201a320c61794fd29d62bd456f8a9f222d3c6658b8f19110a4e0497f8ad7237e2a7c88b8adf2146387278cc88f10a2220425c87870cae389c448887f09ba1dac9c096d7110a043c8eb8f190cfe3d8436594ef204a1a847fa8ff31112492c992856f072e521cac68e31208a14a46fc92fc9e3321fc9c088911c4e220444291d718e24bfc8df8ad720762e7c58b8eed19465b5c8e08bf1180a2a7cabb90a32b6255c49da8fb71e313f564488fad04fa3f544444fa3aafe53f49da93669b3346fc56b903b173e2c5c77691c11122328c7138881110a2a7c88b92ed2c8e4ed45758adf15ea4e0497f8887111e21fc3b596d710a21e1c25c971317e23edc60291d718e23c6470e94eb23624fb454584590ff2191c6cc8fa2a3af0bbc95f91d69e332e7c5f88e67111e40346418c2f25623064a31888917663c62b89c88709ba1dac7b094ef2e263fd4b44571da9fa5c7495854fd973e399ca7e92b09c4f50ac440519197f241b4a794e4382c2010c89a557790fe22049c58a1b140a2b7c7778884a52322043c392909aa322446a894dd019e04ccabb5381adae22449c0840d11061fe443f845910d61dac26e8e430c8e3cfc44097772bb61a8470586e323214e069c088911c4e5afcb518d531115389e4488d53111221fc448888b09ba4e04b5f83dd04f24a3c54f88851f02467cad28c7117e2223c4418647140a1dacbac8e27180a220450d938b270621fc3b596d711061fe422c81a1034e3d8ca8f858d1e8649929c1caed173e46fc56b903b23822a2474892ed239e391c8d89383276a3edc9bd96632cee399c8ef8b1717662a2456b937b1c8e2e7c8ab959917f25bcc60691fb2c825aecaec4e2790fe222c26e88830c8e1dacbac888f2dae4be47c094cb0ff21164443888129fe1e1c25c8d991ce25c34713858b2e8157668f296ca9b3319ec9a286aead7f21fc441864711224e04b6b87f908b21dac26e97591aa6222cb5f83dd05f63664b508fb1110e1b9413e827f2996222444295d9272e409486290a924b65e6c729908f20aa4a04738862b1f9d5afe441889111125afc43f96d71106223c444888127162a24502958714362ecc8068c830ed6191c26e9759185e328c9c08b9f15ae222c5f88885153e460c63895691c8e4e0c602957f2c9155a64448bf115ae4dec5d98c2f173e46fc8e08e9125da2bacb3195692afe3014b244d539106354c4445649ac925a6c73392a329763ed476f5649973e46fc56b903b23823a4497691cf276a3edc9588c1928c654f4b248f18ad7f4f6c44251c9911e40346418e8520fe477c958947f21624724a794ebba3ca53ca8e4cbf123913d8e442887f09a61dacb6b88830ff211640d081ab2a3e3d8c7a18d3b1d7656747d14f85973e455cae65381a70243c4448538191064e04445888911224f6c442538190fe2204b6b889127023e14afd888f2d7e1dacbba879510fe220c32387f908b23d7cbac915d2dd248f4aef8ec70ac6389c7c991430b5219d481f92792aca1754bdc55df908a116482295df10125652aefd0451eae577a7c2c889110e220432b887f0b9a22449c088830c8e5afcb6b82431f0a530475f4f85910e195c43f84d10b9a220c32387f908b2223c3ca88471f9e5b9c43f84590ed63e14b748e151eae56547cd88091edd4c564478c83201a4c52b79ca8911062e7cafc95f12de64c14b6852ad95ae2a245758ef7110e220c9569692a70321fc433942711015afe44888892d7e21fc1ec8885110250ac87888830c8e0bbcb6b87f908b20e5c12184d127b64e044458e2f24ca09e490995fb0f621eaca65888f2dae1fe443f845922265494192918b208a144428a8687268a459439794d50d5d5afe44496bf110e220487888851106430443f56bfa85622028f0ce6723c153563be94d4adef281450d90a32cc548c68c68e2d28f55b9eb738886a923306460d8e1f29220aa49185383a37e2b5c8e08a891d224bb456f88832ae25bc4a9e938326f55b5e44288892dae5bdc44996bf111a0bac43f88911e9a3f02b5fd6bf110a222444193db11215bde44296d710fe5afcb7b888d11123d34a5656f79112220c9ed8890a95b1b5ca56902511220ba498556bf9112) (q (ReplayFast.packedGroup 6 0x1dacb5b88852eee4094350869f2e2e22347448891110a48dc43f92552b465ddc81296b70d421a7cb8b888d09ba4bfc4459511201a5a446418c711766328c8df8a9f222e596c8e58c2f17e22e7c58b96d31dda4e0454591b12c4a56c4b2393b51f6e5f54b228880afab5f1c7338c052e393a26441864f08b2159c3fc8f69207d48deb5b9255110a21fc44895a32eee4094350869f2e2e31c44468ca3237e2a7c88b965b239630bc5f88b9f162e190c26e95791dda3eac91b863330024e044418a8b22ce4bfc74491b12c4a4abcad89647276a3edcbea888f1906403483d96b710fe5914440507baf8e399c7ea947f23d23bac714912920f6326cacf9495180a4af2beac87f09ba2214bbb869f0c861a84abc863330024e04441862f246e4094b8b888d1f5623cc1cb80ef07ee4dbc4409461220a5f540b292172a1e56b4bc390971d0248f42af8e231ce207048a1571790fe1dacbf088830c9e116426e9716a5034a0443f509d8b6e137484e86e1288e2124c0190ab2b862232ad1d21f2d6d50fe5d98b9f140a21fca1f8ba71cce2eec7ea95a32f7351fc5fc94f32ce6525290fc88710fe5914440529ba5f250bcac99579253548ee1e783ef1e81495644092551122222c13c96b710fe103444284d1072e090cb228d590c8656b42e0923b22f25c6c961921f2f722234ac695f3233e0eb49d7975d1e4235d48228455252a462c3b88f951f494956440888511221034651887f24aa13445cf8a05237e2a7c88b965b2396408cbd291cf15da4e2c44595a518e2223413c8f1f111e0e5c1218bf12d6e2c5c32196d32c8e3eac9da8df31f6e3014a8792f92746286c851975315ea4e04a75888315162e9c733916725fe41d47ea90a51d093dae43f88831c1212447b5538190fe1dac32184592c365c5e7b49716a0475adcb22887ea503115494f928120454956b5b887f110259144434f6990fe12447b4515fa2be220ab5bc8892d6e224492a840d10fe21aca588880a4ab22145cf96b711222c5c8df8ad723824954bc2964710fe1034435888721e2222c5d9957f17e24e04204840309ba5ddca26969b180a40ec77693b51f6e0f747238aed185e23cc65196d7021e0e5c7e0900318e2365c5458e9115be2bd4a758ba7177658fc5fc96052e9e1b94aed8880ac0b223c641900d2c0957d6a3e8c70a4ab220444892552d6e10344358ee8a4ab2214b5b8891081a21fc43597770d423fd426e938124aa21fcb5b889110d61034bbb869f0d423fd444588812f0e576c84f8e230dca442cba794cb2e8149564478881072e195cbc384b92bb642b4b4492552215365e9c48133026a062a857d2dd1cdd5096a1286bb215d40a68148d972be959ceb3996409c3b2e7c7488adf236238745d391bf23824bb4b23979715d62bd4b1091572b9a2fe4b20903b1dda4ed478d8fd5292a3a645d988872276507c60c8c1b28c63bac39a872f1d6659746028e291dfe46cca42544d87ba2f1c5e492a3231a5134b8a86a528253f5660291dea2774774a3c947f22753f5eb1391491fae45bab5bd6b71faa4e048398888ad935b1cb6496baa9df068457556b791125adc8588c05173e46fc56b903b2382224444293db15163a4497691cf15be53bcbcc93b515da2bd44438e471faa4e0458b94eb174e5e5c78d91db2c4631c497f91912dae328cb4b96b7216230145cf8a05237e2b5c81d91c1112222149ed8a8b1d224bb48e78adf29de5e649da8aed15ea221c7238fd527022c5ca758ba72f2e3c6c8ed810f04860e5c88783852c4631c482992ff232221fc440938b19465b5c7c083f51436561c54f964f1f4e595483e96ed17f641fc9b2569797de399c95e91e529e65b1c6068bf92d2e595454f91b0a9df5adc44888852702043c7ea8243072e588cac68f01233e21fc44096d7111e2144a7786570cfe4be48339593268a519c7189324a5eb356c97a5191ad6e5b5c414888f1faa2244121867f10fe4e04442810f072e563483392f92a355ade44496b72322222c5f8887f11024e2ca248885140a46fc56b903b173e22447ea9381162e3bb40878243072e443c82992ff07ba09e46028f8107ea0bbc6388e8b23822a7ca8b91171c3e0b2416d8adf25da0b1cb238a1b21464ed4be18fb7174e399c8ed92bd23ca5b2cb638c0d17f25a5cb4996551516068409a8d50a6cb303475dd2bd2d8e3aeaa24d6b7270222448b38a9f17e228148df8ad720762e7c8c88fd5110a2c5c77691c1110251249769647276a3edc56f83970486043c887905325fe30141d98e4705de31c44458e8b07ba21fc268938b19465b5c447900d19061dac433878725f21b843b08bb30d4255fca8d8f731046207c50d90a32cce5f0cb0491df26ca1e1c43383dd0cae12e4b7b92112e5a0b7416d91b51efd4d96576965526ca2fe4606964123ca47a49488bf9181a5904576886725fe328c6418b9f15ae3ac432a86592036587c95795f12d8e47bc7a592eea52349bc9349291151640e46df94d9255e59748f75517872e043c1ee95172c4e01c4abb9411205955de09281211efd3d2e9c48a8aadef12e432b8867215a48446d29670ad6f22244408aeb112246441778c71060e0c248cf93811faa222c1ee8bf110fe4e2c651888f15ae090cb5b96f7110e12e432b887f09a2223c2e68f4b0dc25d12b7bc885021e0e5c54f90a32dee) (ReplayFast.packedGroup 6 0x223c442888701de3a847469167275a043c1c9889326de59e4882962f2e6e5cec0df8d4f1cea09ec919915b1dc63f5a9e2c88b278a5262a5fd1a923b64af460691e52d763b84a5f522191125b5c43f888320ca5adc449888111061fe443f8647111e221444380ef07261374433876b0dc21e1cab186a11ee65fecbb195eb244234fc8829679008a3bf474094352e1a55aca54531190461fd498854bf98ee52fcad48f33201a46e464297e8a9b7224c422879510521b3c7dd50658ff219d483254dd9282437aa4bc277292d48c6951918d28f648c41f094dd2c4e034ca6d4e41912642ac7205251a4a2556443590a8ad6f5adc92a96d310ce224417795a5110a37b44458889230622026f6c89110fe37b44448fc11105569644882ef10ce21acad2888b1bda220cb61956d2d055b4e444887f2d6e4954446886b2da6190c44888851f560e5c7e3902504864a3437292cf11014a36b5b888d10fe4954b69928d10d6219c1ee90daada72224b698c2f2d6e41cc4468565233e495444882fb111e1f6c8b5887f1bbe5fc45f88c83061246fc4428a9f222e596c8e586431f56328c433928d260631c44358b9f072e530c602904f11022e7c44795d525f2320c43f876b26064fb46ef938b1ed657148528a05237e221454f91172cb6472cbd291cf15da286c8518fb1291a590a827d04f04fe3c0c5d990c5008a56348878fe12b3a2accb168d3b2f4a04b48e78a8b23622c5c7c497c71f45530e44385b710a238ac44056d391124954b5b9073111a15948cf889105f6223c3ed916b10fe1d1c41b8ddf2fe22fc497c88852da628148df8a9f222e596c8e586431f56328c432886110ce1dac9f6886b173e0e5c74e888715da5e948e78c051102286c85194c327163daca46961f2b8a4ed48528fb723b63ec45d38e671d7630345fc963f17662eea7d8c885140a46fc54f9117214621fc440938b14365d4c57a8b1729d5575644281ab034e5754b165073910a2224b5b925520e622447d882ef122e219c43f876b0c8621ac7e0888308b24f6c4458fad04fe09f49fa9703204a400499895529f632224b5b887f111a190c92a8891110a3eac4358fb1111e245c3b58397247e28148df8885153e445cb2d91cb2d6e49544359073185e3ec4446888f201a320c43f8c711946245c433876b0c862e7c6ee8de52b5a5d64865966920d628744418a8b17e2429c97f8ef9234656c49cf8b17239e4ed46028e3723c148fe91f888524aa2244b5b887f0c8621ac7d8888f0ed6245ca2390252dd255844405447aa2649548398891061222148df8a9f222e596c8e5887f2d6e3ec4446864310d630bca23876b122e223c4338b9f2502432cb348e7117e219ecb74928b218a220c54592ff23625894ad891cf256239d444786870cf6467c43f8851290e17bc2b795932ae63964ac752b19f124ed47db888d111e40346418c2f173e31c46518bb32afe5a6c60292b0a47f48fc7e39025250239c433d8f2120ce1e6494d8880a88f222443f888d0c8622444428fab111e4be444394471c12245c3b58dfb233e492c95f923f089e384a6fdc88f1bf64044a898b9f110e42cc8df8aeb1de6221454f91172cb65e0c8e7887f111a223c97c94471c124bfcb69885118e2328c448886510c2219c3218e712cd219ecb7494872fb21a1c5f890250ade1fe43f7916d151649acab991b10c521aecb128bb325822c5c8e891d509723edc50e943e9c27394c7094dfbab5a2202808c87f110e511c2db876b111a245c43288612022190c9408dfb1fe6157cafe856f22d618a42ef8fae9f63223443f96b7251a4954435886711220bec7d894cb2d22221c48b92870dca5d12943d6b724aa219c435888d10fe4a341ee96a0a0e7495443388892d6e41cc44895a511164954177886b250e137443f5287a50e220c1c096832ada4002839d25510ce41cc4445561ab5a5582839c88d10fe5adc946827924aa21ac44890731e3e223443f886b0486190c4428fab072e3f1c121887f111a190c4428fab10d60e5cac688812b5a1374447919f1e42543c73856e9911a3eac1cb8df2a023404443f507391125adc446889124aa21ac43f84dd20e62204447888710a2090c2db887f0c86195c4428fab072e37cc3b596e8a0e741cc75a971b22bd5ba6b74965eaaa7554c709ce13253e39c28c1c87f24aa21ac8c18884ad870e0417796c322295fc6446883d111a1b2c33f97f129455ee67ea97b8afb3223c428867b290e419c2b797d8a4ab495444451f7879e0fb48fb4ebb98e23aec4465255ad6e4954a5896b7293a170443f8643213a137444895a12e3618ba84ed49d2d6e223484e96b724aa5274446963b2e2e223a84ed09d112152c66f68882a93b4954b5b949d10fe52c4a0d94b11122588c442541b910a5ddc81297e0a93b37b444154b1a4aa21fca589255111a19fcb5b883d10fe190c3ba849f2e2e223c448840d251a13746fd949d2d6e21fc92a849f0eea190c448840d111a4a3426e8dfb28364fcc36886cd1e1e392cabc92570c665a0432c8880a93b527478a948b233e4a3aa58d4b111015c5e448840d20e54956b5b887f11224954b8b951511225c5c92a909d2d6d545644684dd10fe1b8485582ef21e21dac7f890a92a2a4a14442509d90fe137443f8885072e20ac87886430b8242748bc8fab279e57cab8bc87f24aa))))) (q (q (q (ReplayFast.packedGroup 6 0x477e63c8c889dd7328c77551b9994646e2b70d6e123bd572eae591de9f6f3edc8ef51dbadc2476a8eed6e123b95a3eae591dcaba35744b47563fac7e2feabe1d4c90c5d446629691189ddf3bbcbe157a189a65e82b31d6631109349e69390faa6a334c49a84eef9dde5d4ab33ceef153e429cba988852cce4b649bd4df39126207c41f90e09f1f30148d956b791261b9c3ce8fba9ddf3bbc44256d7adae2222b64cc052d915b5e44896d72d6e569c43f8f8f1be6220c22c8e09081a21ac79f96f509221624bcf4e099f1e37cc704887f09ba0bbcb5b8885072e5cac43f888308b21dacb6b86431ed240ac83c8e2f1ada3fcc7094e099be6223443f888308b25b5c321876b20ca3da47044df39f1e5adc0bd8df310d6487cb6b4df39f1e37ccb9596b69be73e3c442810f2572223cb6b83971be65adc43f84dd0ed62204ab0817b29853e3eb6b96b72b4e21fc4498f8f0ed642ac37084dd10ce190c70688851fe218cc9ef98012702220a855c87f2dae3e3c855888c9f1f090cb6b96b72b4e21fc7068885072e3e3c44057c3af864bfcacb5743ae862242b6bd6d72d6e569c988888f25c605ec931971d0d42594c43596c51101594eb8e86a111125adcb6b95a72622223c9719653110a2244b958d532fc231c408792ff24c630bc5cf91bf15ae470454f911725da42345d9957f072e2b7c0bd8aeb15ea40ec8e793b5162e06040bf8ca310fe3b4c887902d008a3de454594e923622e9c9b3962122ae3e14bdc971311015b16b6295da9ef322140878397110e2144840812d2b263de489a84b726555c7644488852dae5adcad39311111e4b8c448972b1aa65f8463892ff24c630bc5cf91bf15ae470454f911725da42345d9957f15be05ec5758af52076473c9da8b17201a320c651887f2eee21ac433971d1112221444896b72dae569c988888f25c606046a9810f02fe21fc931977710d63b4c8168045072e5cacac6910f02f6221c42888d909ba1dac22c864727a23d74bee812d026604d472997591d3e380c7bc818924ee39c2b8eca8b29d246c45d393672c423e14602971caf732fc4bdc4d53a4c630bc5cf91bf15ae47044428a9f222e4bb4b5b96d72b4e4c4444792e3211a2eccabf889111125cac56f817b15d62bd444388512076473c9da8b17030205fc43f84dd0ed6220c5448d5308b2191c9e887f91eba42048d88bf12eb2510c7db9609174e3f545dd96012ca61a847058ff3096e5c2444187f908b21dacb8d90951c5e4e6c3a18e011ce23d5c7cd871eae135c24b468f10ae1322441cb8ca31da63f2c8168c71008a51fcb8494f31f265254a8996172ce5580644187f90c8e11643b597772fba394c7018e712c023f3a931d6b711225b5cad39311111e4b8c444972b110a05ec0c0887f081a498cbde8e390ea21d2c3a2888102f6221c26e95a70cae12e4b4495ed0c663e64a164e3991122214971902d008a39cc2068397021e5634440888710a213743b5865709725a2471596c51c72564c7d48edb2051498e988888f2d6e5b5cad392e302f6221c428887f09ba1dac44186471eba5d64931875123a62202931c8830ff211643b597dd1ca6380c7388e2b11014c4698896b711222224b95926325720edc435887f110a569cb6b817f03024ec484d8c7125fe30bc56b8a05237e2a7c88b8adf02f62bac57a8b17110e328c5cf8881143635aca7f90a32716474c774852b26fa58845458bf11c3a455cb038f3aa4c721fcb5b95a72dae2214444931103022244b95817b110e236426e876b1106354c3238f5d11165d64931886b28c1498e44187f90c8e116444882fb072613743b593f52586498c13e921b273643d471793431f2a38042ae90670d621abc738942f0e864d029d8c8910ed64ec420690952e064c9c3a8949711154c465d98889112222141c98ca3173e28148df8ad72076470454f911725da473c56f887f09ba5b5cb5b95a711264e44971931110ce1b84bfd888715da5e6464294dd278605e40bb8e4701de2bd49da957f108620fc58b94eb1d42220450d90a326ce2e9c7359737271650acb318bbb1ce601140f393d32ec6455cb478ee3180a3f8431f88831516477c4458bf102c6587c97f8fa71d1652448f74ee391261dd436788290cfe3b8ca6e84d520b5537644994dd21c9525e448839105fa525cad78f952516220abc8ce252a7e5e449ca959aad6f5adc44850ab912620ac2e088670ed61b8485592071efa437c3888da0ad6f5adc449886710fe1dac44292212a92390443f876b2d6e1374aa494192441390644696d70c8617043708e0d1c824f7caa88f68a833224c370941925c55526444888510fe5adc4498397048655242e08e0d1f1e2202aa4d6d710fe5adc44992210f2a219caa48880a443221443f84dd2d6e224c433876b111e0e4c91085c10dc2383444490a911023e3e44988671f1e3f446e98ddb1ab23b5caab888ca4435b5cb5b9391111221fc443888f244222049c58ad715da281454f90a3110a286cb3196d709ba5adc44988670ed61b843c3942724a2328cab18c710d421a7c7b995eb180a4f144478885110e03bc8448b9f1c8e46fc54f911715ae2b7c5768af52cee2e9c5d98bbb1d1a596c8e592ed239e5e649da97971e36286c8b392ff1d164dbc758976324d22a2c58b9231207246acafc96b5255e41fc5fd94bea6df) (ReplayFast.packedGroup 6 0x22049d688870b9a212443386e12dae4b440eb87872e52139c74996e7111a4e44813840d20ee427cbd88e23211654ac44582cf04f245bc78083bd060e361493e946b09fa3d3caf64f01a75a221cb73888d272210347808888aa5754aca69508b87ba0eb444594d3a57e534ab73d3ad110e173432b96e71092219cb6b908b1eaa4e44b1188889eab4b440eb838101b23d547f184e710ce4544ad59007031201ccb98944aa75b4eb444692832b4e3f8c0bb81792416417c44453ada50605ec44988670dc2569cb6b92e329ba223ca6580ef11124adc7509042a5075b5c96881d71112090c95b88812506223c9d691590dc2219c8c38d291a5e34c403993712b223594446904d29565b5c9688d291a62075c6978d65209a223c9d692b722b203bc12182bd05760ae478592bb261257aaa55d4ab1112223c74680ef275a0e5cb6b92b70486075c0878e6b29523a8410f83f1261236f48778feb1e1604bc1c282c50562418a8c3d6d711024a0c44793ad11124adc8ac91872dae2204941888f275a222495b915910ce1b8407783970486043c972977d204e503c8cf94a91e8e424c7a98f4325a25b5c4409283111e4eb444492b722b24b94813821d10ce1b8407783970486075caa0819326ae3cd44478889043a219c3708243233e0beca548da92802437473a912d2c5e5cbca5c85d31b6a355c8779727055a451279acf3521c236f47858db3057643ba7a9c88f05760ae4156958d2a163d4c98494fa9e8f223c444821d1a6643bc7a38dab297236a48268829293e4ff28c3d16725a25b5c80b8e6f230e3fec813888ca957026c95d82c11e2e3c2ca55930926a1418e83180b0abd73a84735540f911e222410e80ef072e090ca078dbd2bd636cc2e985d521de5c9c15c82ad29f14d5e4478889043a090c0cc819726ae52e4a5490ef0572464a941d6d711124adc12192832a1a223485e905ea5074a0cb6b8889256e496443386e1108a0e5c12192d103ae043c3ca9027206a063c9f0818b27c63d0c872809b29b6103478b96fd2b1a066c0cb8f532e3e222c1678e18a9b7026c73a878729b655547dd888b2bda527cbb450e5adae4b4444492b724b2409c9f181d70f2a219c37088450f0e0e5c1218e6b21ca090c206902d2b5d4396a6d955521ca222caf682cf1e0e38648b780432846364c7c3550da09a5de482684e70f0e0e5cb6b92b70486043c206962307ba222c365867f2a1a349cac6876524a63c5c88795af233e40b4ade809b2dfa48f47dc8df91d524342bbcc89310ce5d02a86c3970486043c7a1958d2a1952be04d92bb04f63c5ca6d888aae835d044495283adae4b440eb888d25ca03641c08f552505496696881d7112610346bd94a5205a49626bdc89300da0a0c04d96fd031e067c7a052e5911a4b94bbe8888a5cb4b9485e96d71af62222972c88d22a20f9c445888904864c2c4425151911a0e0406c915125c942f6b6b888d233e0bbc85e889302f2219c42286e1295e5de26bdd2b71109360e6c18d7b2269494e82683dd24a6385cadb5631872e2222a85d50b1b5a58c2b54cdad2635438644990e12d52463c10e888ea8831b8444957418dc25aa2ac0cad72b015ef64448867112621ac6908d25205a5ef4442539d9dfe53aaa34cea328d151ae8a4930128d64e72ac0d6172b024aa2798c88710a23cc4ba04eaf85de090c757512783824bd44434d8f9b1e37146e4889ca1cb224c37685d521c95fce4438e4715da2b5cbc491c12f0a5fca727ce4f224d41be6bf8d7b03114b4696896d6ab7f56fc134906e9e8f3d1c6a09440a1c7470497690e721c638fabf9cee52fe5539e445820529cd57769f695dca66b093408d9334aecf219c8e9560b9d224a9cb058ad72ece46c2b82c03b2e094d4e441838126a55d9e9688a9ca0632234441903124cd5dae1ec976a9b0f361cbb3561991160b3c98d535980f207741f2818ea6f705c49bd55e585de5a0a92cd2591e2d572eb4d96172b955bd64468c7126065bd2b4ad0fb2d2a5792bcfd2d11109572eae596732f3d4bdeacf91ed1dd63bd489490fb2bca324c64a930325ee4d64b0c4e2997665ff29b4d2bd292a567c87d91291dea5d4c8f4947f26d2572a8d3d753234e38a2a67ce67260e4af4b0b9495181a51e474c9657299e3cfabcfd47f292a5bd68f4959f1e7f3bac87d8e29a2523bd677a886b1c515906606886b2c8240348a34e0990a25742954cb9f2f59574644084e72e8948ee91d8892af8b5a7cbe2512f911a0e0406c912f25c93ffebeb8fff2ba1404e50d8a892d3e404c50d88812c424aa4b31543d95124ee444192bd1bce306460d9463260e1cd4a9e943ca6f705a473757bfac2e560695194bb2f8e5602b06d6172f8e5662b9fd0fb2bca57d497b5641981a5904a4a8e9928f2533cb2b973e9b6f53ac6db97c4af3b567c87d55f5abea31cabe2d7f92f8a5e74b0657c7a546463476a532d980a58fa6f3d2bd2ce642c46f3563fac7e59cc606932cafef3edc99c8e671832306ca3197f72f8d5eb6bd697bead1f42c4b4756959eee320c97b573fa1f65d4cb9f4de797e2585a83ed2f72bc9469e64b9082ab973014ae54edf9dbe469c5d4907c9bc337846f39694a22f46fc88b8884ac532214bc49628a37b32748de5407993a501aaf2cc9d2bc9420e64e9082a5b3326c8de57539936501a87dcc9b2bc9)) (q (ReplayFast.packedGroup 6 0x46ecafa9201210558d60dc96349b9b2fc4ae5579da3d25e72b7ed6d701365bf2bced79d1dd5372e9538db69b9f373c6e58dcca37746eca0391bcaea746ecba992d89dd746ec77591b8a2c3532427f91609d5f4b547579640a06f40dc441552daa5a4ea2ae0d5c12a16224a818d0312dad3f363cc8fcc9ddf3bbc44254bda97a5d2aa49c3f72925403e80796d6ac335864b6b5437a86e5552912c2f91d5e4892727ce4f225546ee8dd8ef4aeff2a7c44292d12efd3a9654f888525a22b5c75251bba3763abc89455e59d5e57926bdceaf1af554b64248892adeb3abcb7a51a79d5e469a97bceaf25ed4da67579368a99f3abca6755cb9d5e572abb3d767112548ee757923aa80f3abca034eeb9d5e3baaba9ceaf2ea5451e7579146a3133abc8c453a9a752224abe8ceaf2fa1375e6eb8892aea33abcba84f419d5e3d02a40ceaf2901409e8138892a5af4b5c44956a19d5e5a829b6d36d11255a0e7579682ae933abcba44f9f9d5e3e7a947ceaf251d5706ae088929ee73dcc449542ba856224aa7aceaf29e9529675794a4a7cb4f944495349a692224a9deceaf27793eb67578faca45f48bc44950c9a192224a7c1ceaf1f053f0e7578fc29f8b3f144494f719ee2224a8c0ceaf2301575e2ea8892a16b1e544494dd99046224aafdc9411125436e75790daa86f1e94449512f8ba6224aaf2d5e511253abe7578890a2eb2a7cb4f5537880a54dab72cd852dc93abe7579174aa032204a808886a2eb221c2e688490dc25d12707c881110e12b47079174ad535aa48a457459102139cba24d67911a0f641778d671106044c897500f8136403a757ceaf2e52220c43396d7286e57ec44786e11bb21db416790b52bae222c37a92f90ff254b476e8f729bb337644448eaf2e52220c9ed88849bb33764757888904861b84afd888f108a05ecb94888310ce5b5ca1b87952eea43c4445827907ba01e4b0c914911023e546d693870f0e51acb8d9261110a1a241cb954d0ff24b0c76383b32e0151ae75796d7111622043c388672e52220cafd888f2eea5e7c03c83dd04f24524b0c8dd90dc22114a1b946b1d5e5b5c44582792c323e543709729110657ec44794370f2a592c9f388851d5e5b5c04d809d205a2224445807907ba09e48a482432e52220cafd888f286e1e54bba90f1072e5c2c9068eaf2e52220c44482432dae026c04e902d286e43c41cb970b057a5e7c445807907ba09e48a496191b5a05ec43397751d625f0c44483971a824fec9fb57c39fee405cbe18eab2e4151aea3594c91ee23f1497c8ff32b264a643fc925f1f923f9c28c8718a8d7222c03c83dd02f6220c6c2818b28d63d0c3238f9ca41b5e7c44582792c3201e40bd88670c5a3dc4906880b2a063bea6ecceaf1112090cbcf817b2e52220c43396d7286e57ec44797751cea37446ec85d522d2546c937888b209a570475882791ea24524a858881270e2214ab783971d5e090c0bd96d721e25c6c9618ffd07660c1c80d901924fa42baab7d7c31bae55bc80a82bd208155be44580792f86375c6c2946a9d5f50ac44057018e261c747dc97011fcd5c8644185d51ee6186cb905437910a50dc44096d7111a43c40bd81bd2856222496883d905de090c757954d2226222cab78f37059e35a2a1bc881285643c4442888925a22234b6b83d92ee2562cafb817b05de090c757888b286e09e403c83ef07ea5864a73820724fa39bc9a58043266a0b6c73592f3201e05c40d281a9273144beb6b888303ae44ba9d6c0a1031557eeafd942b11015e7ebcf96d6abf72224b9488832bf6222c9ed8884a67b5ca444155e1a9fe578499e4ea182f6224c37095a710ce4b8c44793c301de05e40bb888109ce1e1c85f972911065d8c444888f1d425cdaba2c887110238acba256239ee6224a8c2c4e7110156069839580ae535ca44425335813a4cd281bc1d7021e40dc8c2501591160b3c7fb5729ae52224c80a888d2c46222280ad0150486222280ad015275a221cb9488932dce1d1c866922d24da1d443a9873f081a043cb6b8fd3110235aca7f865709ee4cdc29596d709ee224c206810f1fa6223ca4d91192db658c42b6910f233e4264a145337911658649478f950d62467cac69099266d40569d688871ad640541218888a02b4b44b9496e7202a19fc9d68887112610343a390cd0ea21cfc0878fd3111e5ab4b18902d1cea37a41cb88889bd3563435888811d3a37a479856319126103408796311f8d48b620682bf1e2e3ff444450cda75a221cb6b824d219a48b2a4dc8512936381280ac8932dae075c4458079059e09e480a9705274249b693697bd2c6d5b9eb9493ad110e5b5c96881d72dce1b9436586e30e821d3c36f888b00f20b3c4408d6b1d3a195c6f784f92e0a40544458893081a5b5c9de94cb2742569c9fc966f213d4e86449888b07ba01e420681d7294a361404d93a09bdf516c3198def28cd5b9eb948893081a4eb4b7392b705f64afcb5152b7adce223c97c88892dae4eb44439729112622046b58787256e195cab184f91fea18ca95bce9d2456214420692d103ae090c95b8397223e1a8495f96b91e61447e3b0876d0eca222c03c93b704f20f747a894f7223e0af4970927ca23f447c9018e6f1cfe5742b51c893110e22043c3865709721d843b2888b2d4609e41ee95a728615b9e2738880ae53) (ReplayFast.packedGroup 6 0x5e7c03c8fc32a863c0c372888911222234177933d272e21acaed88809b8b57944358dc50b161624a17933d2bb622026e2d79f23025b5c03c888d216e22441ec8f411b8a5794201840910d6062c7a1931729a2549ca2d8eb1110e06e40de819d11120e5cb8a96652f3e4604b6b8079111a42dc44883d91e823714af2840903160c6c98d914b269a36d491195baaccb5994b6b888d05aa4d3498f9122accb599470c5223a6f6010c9cc502ba67a1b9443595db11013f0e58b933d2f3e5dfcad38885173e3bb47528a9f02f62bac4438181111a22441778bf118e62b5c617888917665cac1cb97e11c522a247e1817b110e569c43591d311013f0e7e193f52056488c8aa94c528b648a4baf8c0528be438c447886110ca287432996472c525a7c9da957f254e5604b048db7181a4364b3997cb28fe5254b3e947726b538a60bf83b5272e3c0a871cad721ce438c76a93b92f6e2a228c0c889230253247148917110a361c0bf8181111a22441778ed32e3648a44405293973e5eb45f893db111138a6b6b81d711064604ad3817b110e474c4404f979f2e2fc471490d89f2f22449ed88889b0f5b5c0eb918102f6221c44195a710d6474c440518191125b5c0eb8883230221ac6c388812d074cf4b414d8791024cf46178d871f2e222c5f88bb3173e5b5c58b979f03ae2a248c0886b2526591cabf88872e6a5a6cb39949518e6223444893b915ae47048e58eed276a5144a3f8c05181a10240ea81dd2bb6478c54f8c832ee235cc71f97c9260e37348a38e1f20b95dc6bcf96d7111a0f64bb892af228d361e7cb8bf117665b5c8c0886b173e5e7c0eb8a89162e2b5c6c396d1267a5b5c0eb88830b161624bc38880ada3517427388809b0f221cb9a9617260e3a44be45735a67a5e7cb6b888d07b25dc44489181081221ac0ee9734ab032b5c9538db72b015a0e27395db2a66517436f9260ae6b514c1f7910b2e694a4ebcf8ad72772470474892ec9f2f5b5c0eb889111064f6c4425181a67a5e7c44696d723022fc47cb8c83111e301458b81d715124ee456b91c123962e7c776888307b230bc74892ed2c8e4ed49499683192632546c387e50fc60d84b6894a71f6a5144b4d92bd292a2ecca3c97c92c164e72949cb9f25255a0e5d9918117e23e5c641933d2dae30145cf81d711062c5c6398c2f2f965a0c99c947f23d23bac87d959f292a4af4b4d9609254652ec7da960aad074604445888d2dae22441779683162e22d41ec8c191836518c1428d792626582cbb694eaac172234b6b889105de5a0c8c0888b04fe09f40eb8a89110a4e5c6d18aeb2c155f2e99e8c2f260e5f2cae5904926d14606b6b889103ae220c9ed88849f2f223444882ef2d063e5c4468891048e46044458f032e2222127cbc88d11223e5c8c0888b04fa09fcb818884a3035b5c44881d711064f6c4424dc9881237248c0533da67a2242be2ca9f2c52220c54597c49ddf2a7c50d90a6acc72b5cb318eef260e583495455dd95d62b5c80995dcaf8b221454f92ff2f894cf64448243267a44e4881840d2dae5e7c0bd9405059e09e47c183dd00f24a3c91d83f506120c1c1b2836924fa54dc9a58dcf25e6370c442811b2e063c5c95d81a503524dec9cc804304a64dd47374dc3adae5014bcf933d081a44e40bd928f060e09e47c183dd1b86067c80797031109501699e888b264e221299ed33d1116501444251dfa3da477a99ed33d110954deb6b81dd2a6d4cf6444824304f25b5c206913925a20e5c0bd83dd00f23e0c91d928f07ea0c24183927d1b9e443c99e81dd25e63704206913902f64a3c183830904f25d3c4478f8311120e5cbe8888d22065b5c7f08045205a3c5ca5781a51e554cf620692d1227205ec94783092dae0c1c93e933d07ba222413c82cf1fee35ec96e5139881a221c4429139111609e4b0c88891f2a090c1cb8fdf110a44e4445840d2e36046c9de94cb2326569c44388810cae5b528c9d13911162224206888504863ff41ee82792dae0b3c03c91492c32440ca7a95e5294a0c1c04d91931d8a358c7b382149fbf3f7caa68fc72b1a223c446919f2e52220c8408ec71c1250bc39d8edca2732214a02d729280a220a99ec88927b64cf2b4ed2ed2d39440eb6b97291106440ca0288849d473a8c22c9138abbb286c44095992bba4ab29adcc73111a3af49ad96951dd53ba64358ee8adfb383c738574d87ba5d3278bcf172dfa39aab38d6712d1d43a673390e8a8a330148ed4eb9ac7a3ae2a29d45328a25b3c45a92f2aedf221c73694672edd4de60eb87ad0f5e4de497556e1817a35aa9d6c0a3275940c6445903111215edeb6b97b7111941f660292bcabeb52548f292d4a71f05ec365910b271e222a96acc83111e2234638900d2f3959c60bd95cf2fae2fbc951918d2ce151e69839617181a51e496a9657299e47b4afa907d1dd5476e8ed96e1216236e27bbcc73111a223c6428f772f3943665f88c051f6d5f264438aed2f914c3e953914c9b972a244418e912362372ab9ed6d1294e5cf29dfc8812d4e1e1c25c876d258a4efc98790d8a727589c0c5939325e95b56b6a9744a21344247dc8e7f01ca57847385103911601e41ee8279059e5aa28a6cb1729d55c1eb83914d1b6336c4881525da4ba48bc44f52c5a58a13ec89f522982f648a480f51a7a8ce474a8efd1df234e))) (q (q (ReplayFast.packedGroup 6 0xe5c8128ee9221e5b5ca9a8da523b24c74443507dace241f4afa51d9af3e075c442817b1fc2476490b57afa67a5ebc4404d1dadae222468e8f1111220bbc445901310d65dac691818129e95dae78888911a3a222cbcf901310d64ef4a6589172ed6220c17783d9110a3f0c91286e504fa3c0c71497031b464fd406897112bce4094803888f1d2654c444088870cae3ab425c8f31278245cc9308e9b224d489678888911a3a222c809886b277a532c48b8885072e5dac44182ef07b23f0c72d92252e923eb444397e1218a39e4102921b256a569cb8d93fd111e3f3444088872a7612e47988e2b1fe6563c74d8fe6a027404c2738880a0275dac4418fc3202641947cf97a111013e7ebb5888308b2191cbbf8b9f162e3bb468e8a891e2222441778bf111164cf4bcf83d91d4a2a7c4428ad7185e221c57697851c8e05ecac58f9f28e24facb238f03180a100c2048c83276a48eca298bb32afe5144b4d943d292a3a64b2b947d1d225f22a3ed33d110a3c44448958b1a3a222ca388c8305de3e7c2048403180a5dac4418fc30ff22e7c1cb8bf128fa30bc98394cf2e7a4abca8c8e2f00865a12809cb172f3e2a7c56b8a07222e404cbb588832a86569c8e98880aa87550c68e8f111116224444281191e064cf4bcf971b28b65dac03c888307b23f0c9ec832927ae5a9c34f86a1234e2202809c88715da5f24bcf88851e222244ac58d1d111651c4641888f180a2c5c56b8ea5153e445c9769647173e2fc4733976b11065dfc77693b51f2e0bbc7cf8e471102286c809959925264cf46179673292a3a64bb58a8911063c445f88a9f2f3e2b5c75796571832306ca3194e50e6a1cbc759953d1d715a16b8d8fe0aa875dac44188851e2222441cb888b2f3e01e468e83d92a865a1499e8f111122550cb95976b1116220c73b957b28b6162cbc38880ad0b3c0c86296852d0e5a0c4405543910a3c44448839711165e7c03c8d1d2ed6220c17783d91f86550c78194c51a4a06048c484092aae223c8fb96852d0e3644a2e93dd06f64d34adc568591220bbc99e83d91f860ca419393d721425a9aaabd33d030239d4bb5888311220bbc1ec88851f86420497c8ff32aae5a9ca2d93d706525a12aa1cf1111165e7c03c817f2a865dac441968311015316788888b267a01e468e976b11060f647e18f031cd65314102888f27ae4204b538ff32a66220268ed76b11062244177933d110a34747398d1f023622241cb8d35110e5f8444091a71bb65e1a69acf111116224499e88851112046c1cb8d351a3a347c862948f27925dac44182ef1f865f849c4902b267a22441778d1d1a3e221408d8889072e5f84bcf817b1a6a4314a4793c907b23f0c3b696a721420c9c9d696d6a05740ac49988810f0e513cadc9110a0575dac441933d1e22222c9c4889105de347468f8885023622241cb97e11a6a4314a4793c91f865a9c85095b920563b4a69ac88911220bbc99e88850236347c68e83972fc234d437295db110134d644882ef1a3a347c442811b072e5f8469a8d371a725dac441916f2b4e05ec44391d3110145be4428f1111220e5c445979f2dae01e41ec8fc322de22147888891072e5b5c445979f00f23f0c17783d9014a062c1939110a2df45bc8a496a9065241448038e6f1b1235fc89a57e190d6441abb5d6d72f3e3c444458891110a4edcbb58889218a5f82788d6d7110a3f0cbcf889105de3c44441810f07024d4c3b286cb11120e5cbf090a12e564de4a344f11912222149ed8888ae7f0bbcb9f4e5fa76a5e54a284f43980a379a987cad7110e2bb4723930e9b3b4cf4448910b1b3a576a9cdc8831c364e6c7a18e5eae7f0bec96a5049adae4cf4bcf81d711224e3caed88809bcf379c82492bcacaf595c8f6973f1dd53ede99c8fb7255e399ca6b94eaaddf2244b778f1125715ef612097bcae8721acba150379106485c81b558dab1a23cc9e64fc3af3e3f0c441888d11220bbcae396d72ed646046b392671b2a40c4442930b11113f0e4488fc3111622249ed88849f8722247e1889127b622127e1cfc309ce2202a77d4ef15d93f0e7e1891f262e569c0bd8887216e21ac84f8880a16f223444882ef262e42dc98b95a702f6223444882ef1b8a0f644439343110238ac25c93f90f0e3f0cb6b891f00f239e4102914b2f9e15bc444972b256a54ec38a8ff3268e3f9a85bd0b72c6d5f3e448888f11120e440bf8181111a0bbcb959107298a5f3cb1b50b7910a4e5c4445317af3e22341ec88911b8a5b5c98b918100f242dc7a08dcb267a5e7c44683d91122371458b91bf15ae47048e596d7173e3bb498b8a891d224bb4b2393b51e82532caf2886b230201e46c290b717e231cc6178e6721b251fcbd69673292a3ddc6028c0d228e306460d9463294e1cd46ad93e9283e3bac87d959f19065d44443856d22ee1c2c38690be9b972a247488b172f3e2b5cbe481a115d62a7c6e557adaf3e2234b6b93171512460403c83d91b0a42dc5cf8b171f86191c5038bf115ae5eb4a6892c71dee2fc45cf918d2c2e2ecc9834ef7a02e3b54575959914363bdaa68d2a32c2e2ecc9834dc5a67a1b946e2886b2bb622026e2cdc51112223444882ef1c5222126e2c27f111a224417796d72f3e01e48c0954329ea5f3c444888d11220bbc76988849f8722147e1888d1122371444691812dae) (ReplayFast.packedGroup 6 0x4bb49f696f1239a5ccc5f88e291cce4364a3f955d17664fb4bcf8ad71d4a3bc497696f12afe573c8a69306ab9f5ebc5f895cf1e855576a4a92d49c534fb48a64d2fa8c634bc442933d1122043cbd7888b2f3e4edc17d972b1fa638b471495a7081221ac0eb955d00f20e5c7c896ef07ba2fc468e8c711f8630bca01829f054e35bc60294f103124bdc0978c8511024efc35096c4a8075ebc445933d00f25bbc1ee8d1d18e23f0ca0196a70d422204a7f96c51c4a3214bce4e2d912210241be979f03ae5ebc44580791f220f74b13974d2dca38b473781c7269a51648a4572baf5e222c448972b048e0d9ca7a555ba67a224417d88832f3e075cbd7888b276e01e44428397021e3e441ee955b206e52f4850972b218a5b946ae827f2282500c9b151679a3a31c499e8c2f2f5e5dfcbcf8ad71d4a3bc497693ed2de24734b998bb3173e55fc5f8918d2d364364a3f8889110622448b38aeb2dae22141cb810f1c86222c9db92ff15162a7c4408a1b2d3e4534b1093072c2e59cca4a973f201a2c5cacc95f129ca4e547498c852cad3a4e74996ef2f5e222c1ee889110a20ce49fc8f40a72b347496a53ed9f225bbcbd7888b07ba22444428b0127da4e5476a96d72dc25aa44419037021e557401d837d243222241cb911b2b6609b4adf8d8f1b92442c17d8e09111d4cc637296a0ad534cf49f697af2d525dfc7528e4715d65e4c8e693311dfe301464293951f864b9c9f894d7294e5f1c5f88d1d18e230bc5cf93b5267251fc8f48bb32afe5a6c95e94952b3e43ecba94eff9dfe5bbc37193ed1c113bfe7e192f91f865bbc8408f911dfe1a1c4288ed51cf62c0ca048e6d0cf63fcc2288edd2c724a7435a87692b1e50942f685eb10ca49baa0fc39711113956bd7888b07ba1cbc72a91490eda3b72998d6d711224cc47c89395110a3f0c3fc9036ad533a947238aeb2f262c5cb23536997664da2b9fd73f11213e4658b8fc31a6234b4a9f92a31a665bbcbd78bf111163474638977f1d4a2a7c99e979f15ae30bc95788811f22220c5448bb3173e3bb46bb96a90dca576c602933928fe445c8d892ed2c8e55fcb4d92bd292a4b54a0f94811dd62bac87d95812a0d5aa644084e70f0e5ebc44596d700f25bbc25c8657110a22248568891072e3e4444183dd2d5253dc8aa9397111e4cfc99e888109ce5b5cb7784b90cae221444490ad2f5e222cbcf807907ba53dc7e187871f22220c8aa9397111e4be484090bf2d520b5c6998d312efe2e7c7768d770ff222441cb8bb315124ee469692af25462fc468e8c711d4a2a7c56b8c2f285e1d247398edd08a24ef47ca976527fa4c8c6028da71b623b6499c8dc72e5651fca3690db2e7e38fcb4e9494a17f1e1c85f86e3282d4cfe99f90252cf64ff41528f2ca2ab5bbc32b933d09ce21ac78e8ff50eb14e5e44882fb2f5e222c1ee8885272e5a84b1b972b22a93e46bd7888b2dae4cf4bcf93b71122221408780791102139c1ee88891f225b5cb77888109724cf432b888509ce222444883972f3e075cbd7888b276e043c03c878707ba34747e1885125f24024372827f1e06576c86297e11ce65634a7f8e57233e0ee4a33856d272617f2804d6ef110212e432b888509ce22248568891072e5b5cbd7888b07ba4024812967b27fa369c9b55009adae5bbc44084b9267a195c27388892f5e222cbcf807907ba53dc7e192f910a21e1c6998d312efe2e7c7768d771766075c9db8d2d255e4a8c5f888911a3a31c47528ad7185e4024b5386e3271e21acbde976f15d6374c7399189180a4ce4a3f973f292a4af4b4d957f2c8e4bb48738ef1268e584a7c8c88f05f64034a7b8f912d4e21acba196a09f232224447821d11220becb7784b90cae221427390ad072e40947fa8f911b66393a806c885267a22441cb97af11161b9413f97e12bb54d1e9309346addf5dfcbcf8ea52f0a2c5cb2391cd2e663f0cb77888f201a320c5d997af180a2fc468e8c71153e2b5c5cf957f2f965f2450d9628addf5ebc4458891110e0bec1fb817b1b3a2202bd7c889110a22449ed88830d965ebc3b2888109ce1e1cb77888f2fae53fc7fa865710a23784b7e8ea7173e2ecc99e979f15ae3a94442889127b63bc49768a9f1516286cb4f888325fe5fe471e957f2efe473cb998fc31102139c3b286cb2f5e1e1cb77888f201a4c9c1cb90251dd2443c64196d703ae42c46178fe1162e476409097c5254654149838bef2ce23014a6756fd9c565bf2bebcea7173e2ecc99e979f15ae3a94442889127b63bc49768a9f1516286cb4f888325fe5fe471e957f2efe473cb9997af264e0e5c81288811dd2443c27387650d961e1cb7796d703ae42c468e8c71185e221c98791d9260e4a8cbeb4ea79d4e2e7c5d9933d2f3e2b5c752888511224f6c77892ed153e2a2c50d969f11064bfcbfc8e3d2afe5dfc8e797331102139c3b286cb0f0e5bbcb6b81d7216234746388c2f2456094c74e8bc7110e4c3c98397d7afae41f2753cb9f17664cf4bcf8ad71d4a221444893db1de24bb454f8a8b14365a7c44192ff2ff238f4abf977f239e5cccbd79327072e40944408ee9221e0e1475384e70eca1b2c3c396ef2dae075c8588d1d18e230bca9a922b1d3a221c576930f210e2c5cb1093071ffe41f2a9ad33d1102139c442889127b6220c3b286cb2f5e1e1cb77888f264e)) (q (ReplayFast.packedGroup 6 0x38a4ae057679c525d9a6f9ce291be55ade71496b6a9bb38a4a6e552d9c5254b26ebce291bad409e7149026a5c738a497154379c5250da96bce2925ad4db6714936c9c8b38a4722542b9c5250aa9f2ce2927c94d267149348a19338a48644e219c5238827e2ce291f89588e71496229ee338a47b850599c524162a20ce2928813d167148f44abaf38a4aeb50b59c5242d26ecce291bb157ee71495faae9738a4ba5512fa25e38a6714979f153e2b5c88b8881267a5e7c0bd88912f5e222c7e1827f110a09f4b8186e5283e5b5c9898f912dde0f7468e86570972576c4359481111e578c44490ad1fc24f048128ffd221e5c948ec8dc11a9a405c9ac90072cc2360c8f853c1a67a5ebc4458fc30dca5bbcb6b979f2bb652044478f9110a24f04b1e8e2915ae4b3c5038a1b2ccd445e5759117254d47c68f88ec09f875b5cbd7888b2f3e01e47148a9f1f862b5c77887f92e9e37446ea845129de5ebc445979f00f25bbc1ee889102f63d040d08eab1d9e589ca64903ea9df2bac88b92a6ae9f5b5cbd7888b2f3e01e47148f912dde0f744488a9f1f862b5c88b92a715d605ecba78f41111e532ca7790812c4e50bc54491b111025fe49e08fb49de338a4bcf97af11160f744488ad711063bc49538aeb02f63d04a779626a627139c4404e299f8638a4b77931321024fb499e979f2f5e222c1ee8bf11a3a31c4bbf8ea5153e2b5c6178c05143653fcb1492ed2de24734904973110d6574470496ef2626220479784b90f0e195c7e18e292102378c9fc8deb285e39b29fccfc31c52158c98987db2dde15b4448979f2f5e222c1ee95d110a222049fc8f412e6221acb5090db233e458c84c914326265bbc2b6888109ce1e1c25c865721a648ac4288e290b5638d48bb81ab034e44828a1d1431ab63cbc25c865709ce35ac7f78e5d21fe3ef443f86e300f23b3c9309627299245c27f7cfc30ac6219443096ef2f3e5ebc44583dd2286356c7f787f128cd382670490cb285e39ccb1b8bb32e665a8499c947f25aa525495e97fd162e53aaae8d2092dde4c4c4408f2f1f8638a484088512f3e5ebc44583dd11222214372827f2ba2507cb818de30ac615b43fc93f91d96356c71a8e6d28cd3b2e98996ef0ada3f0c3ed8e290ac6220427387870972195c869922b10a2450c8bb85ab1fc1519e70d962700f25b5a736c88109ce1e1cb7784b90cae434ca7f8d6b2f5e5e7c6f58e6d28ce3b2c944846b09e647cab98d33d11025cc437295daae635bbc44086571c52139c3c384b921a64c4c79797af11165cc49af8deeae635bbc44086571c52139c90487870972434c9898f2f2e6235aa8f9d1f329695cc6b778657267a5e7c273973124563e44bd7888b07ba224468e88852f42469c6f7887f1be253249ec96a711125d34767876d072e4c6c8a492c51ade5b946a28f75023235c489a5209a67a220427387872dde12e432b90d324564c4c7978d6b1c523e44bcf97af11160f74448888504fa4824bd7888b04fa22441838d211a4a5bbc98988811e5e12e43c3865709ce53fc7e18e29210221441ee886b1cb65294ad38e0f2a0238ac371942f1ce24984343901f0e2a4d7c3fc8e54a4135e848d397311bde21fc6f894c926be5a9c444974d0eda48249eb8d9f072e4b14b728d931a8e3b62a0fc891283e2212989cc05267a30bc98994632f5e2fc45cf93ed1b3a2c5ca75979f15ae3a9454f8a1d2c524bb4b788e67257a525468e8c712efe3bb49da90e928fe39f464296f52a262ecca3c4d9da626518c73e8d29173e32149f697af17e23474638977f1d4a4cf46178c051b3a05ec58b8aeb29d63bb4bc996f1276a3edc733947f257a5254b7a9513176651e26ced7af1116223c989889105f63674bbf8b9f1d4a0fdc5759793239e4fb4b7893b5180a518c6948c8517e22c5ca758e672f2a5bbc99e8d1d18e23f0c61794ff1c4a4da2989cb9f2f5e222c99e979f2dae01e4448888f05f6321471493ed1f225bbc1ee8bf11a3a31c4bbf8ea5153e221456b8c2f2626220450d8d6b0f0e58a497696f1239e4ed460294731b3a532c1fb8aeb1e3a3fd48aa96ef111e51ccbd7888b1102224417d8d9d180a5dfc5cf979f15ae3a9454f8a1b2c524bb48e793ed2de24ed48b387870cae32145f88d1d18e23f0c372954f162e4c0ca758bb32f954556b508b1710d64554a7597772d061db47338f97140e5d340c592c528fe4b1ca9781311766429c54495dd2b025874af891af29ca4cb475e91deaf975e54be54f1d91025bbc32b97af11160f7478e93312e8951ce714888f11023014bbf8b9f267a5e7c56b8ea5153e286cb1492ed239e4fb4b7893b52dde195ca7f8d6b22ce3214bd78bf11122347463888851f8630bc0bd9731162e2bac430886529d651cc7338f9728fe47a477590fb2b3e5254b3992bd11124a4c86597432439459e27388809c532e7c714916711064cf4bcf96d703ae5ebc44593b700f22ecc9f68ad71d4a3bc497696f1173e55fcbbf91cd2e6622244488885021e5bbc5f88d1d18e230bc17d955b2e563f4c4359049162e53acb04930721b238b4ad383af1b1a34bc5d993071e8534bea3f9495111234bc27388809b1b224417d8885072e043c7c896ef2f3e5ebc44583dd1cde36348ce906f20e222048929333211e490a714cd1d18e24cf461797af2efe5e7c56b8ea51de2) (q (ReplayFast.packedGroup 6 0xe5c9ed8243111601e41f39215040a081c96897632dae3c8c448888128565ca4441888927b6222c750888d242a08141f3807904860e5c78488872b1651046a5974b25a2569c0bc92d720863914b8191071ce6011482c82bb2b1254eabb1d763111d4b46b6b92d1202e562c93e9575031a39bc191830d2176444cb8182c125754856b6b888b059e48547f2827705825032bb1d5a702f25d8cb9b4ea191125b5c448888128565ca444193db17e2222c1cb8f09110e3a848138a8909ce51046a58b9f2e962eccbbc96d7173e3c244438891110250ac58b92d115ae5ca454493b923825e14b238bb32afe220c9ed8bf111163a848138aed1c8e471477693b50f0e139ca208d4b2e964134afd93592dae4134440942b11225ca444193db11160b3c12183971e12221c75092d1204e352cb0d922b269e405cae082b91b494d669ac96d7209a2e7c784888711222204a158b1725a22b5cb948a8927724704bc29647176655fc44193db11160b3c5f88243072e409c5768e47238a3bb49da8d4b1a664a8cae092af2d36286c13b82c1057209ec8ee8ee5180a5c0c7e58fc72e0e5f2495e8c71008a4c1c8f294a92c2e41b496a5359a02e063c9ac94c903aa3f1454f90b92bae3fccac995ed1f16223c6428a072c7a3ed47468eef180a3a4450d96631dbe5954a3d97f71bce3034afc96c923f63a646fb9656aef35de46428c051d56221c9688c05190a2c5c56b93b923825e14b238bb32afe2bb472391c51dda4ed46998d3125465df4957953f2d36514450d8c71257a3b948f297c923d24c1c77596172ca13aae80b8eab07ce31c499c9779111e3c2444388911d422204a15972911061e1c27394411a965d2c60c8c1b255e429439a872f2212532c9e196b72bae44bc7f99346a673286c5cf8f0915da4b4456b88871c8e4714448888128562c5c776972915124ee48e097852c8e4ed499c88831a963b94bc497c9257a5efc8f28c0d2d8d3aaeb6b888f01de220c3fc92d1202e42e40c68eab269e575c8978e212692524c98656c795125b1cb2b959f1dc247b48fd8eeb21f6502cbc891752c415efe9838b172f7e2a7cb4f5651aca243ea6fbcee11bee46ca85cd0b929b94d3eb6b818f1d5653249a75789a5a23c2456b978923825e14b238b9f1cce5f2454f9628a8f75b5c56b978923825e14b2388871cce5a6cbe4947b1dca49c48194d4badae22446a591851112090c1cb971b1f1a0aec7e3919f2e52220c9ed888b059e4b44a2590271a920af475182db05ba1fe478488871102010c6968d292e96510475090c90b163f849bd81731a8a490470d80b120ca077491a8e291ee548d691a9522a1931e1ca2090c924823f827c6d71b1122352c44482431e12221c02183971f1a35347f0571ba8825b5c44881192e36352c444972911064f6c44582cf04863c244438881230a010ca2590272e961e1c98096d711123c244438d4b11021e1ca2588911d425ca444193db11164cd408c8f072e360b3c3fc8243230a352402190271a5634a4ba590b525c65d0497c94371be6575cb11904d1bb23fcc228939b0ec25d94730932324ba3ea432c82bd22c218c292ece2924b94c0644780ef21924c0415e91ff24f94c064489301248253247589398a19343246eb4d4ba85622026a4c89111023524b94942a9a9322046a48d4b279622240218891072e3c24443974b1106463450397f3048643247c68fe123365c6ca208dd6afe750ac4404dd79bae57b28c6d6d71112224444193db111622048c682cf28554636b6b88891122220c9ed8bf1231a2e7c5d98f0914364b4454497f32afe5a6c7728d2b1a5a4b1c773930f260e585cb398d2915da2b5c4438e47238a5e248e09785239e35dc86c88811a92350c6a58043072e512c8138d732e9650ac1219755162e3e349dd9655180a0af49f295f1181a44f4b1f8e99153e3f847c7971b2cae4db4aa59398a8975b5c44892d11a5a34a4446944b11124f6c5f88bb32f6e2a248c68f09173e454c617942b143a5fcc602957f2d365254a158a1d1dca4b447848ad7162e5f22a4ad3071bce5254b6b8c7322a630bc8c68b9f17663c2496888912f6e2a24a158a1d2fe655fc6958aed15ae221c72391c527724704bc291cf1a5235dc4448c0523b651fc7729635111e34b4446944b27b62fc4641935b2b3e47b477590fb192632543f2973d261e4c1a8a9d6d72c6a223ca1b944111224b446968d29111a512c44493db17e2222c5d98f0915da2b5c4438e47238a2e7cbdb8a8927724704bc291cf2b1631cc69592c7231a35ccba5933511023c1c58b91530f0e539cb2397c91cd6397c7339307180a39d46f396172bda286c8f28c0d140e2a7c8d48f8f2d764d6ab1ad6d71e122bb49688ad7110e391c8e28b9f11225edc54493b923825e148e7888d2b1634b4694944b18e658d48c6839305d203bc4408a1b2fe63b949da888917664f6c021957f11162fc4b4d807921b25104a1587872bee4cd47838e8d0486531c58b8c051cd6410c9c6927d2f9241a49838fb91bce585c8f28c0d2e1e1e1ca208f231f7a1c4c15082a92e4a09c4880570fae1e3ddc9558e1f2d8d3c264408f091e8a5d9a784c89111065ca4a158880ac6b5b5c0ea816d017258d285cd6d725a242e4784952c9d633ac47b857bf95ae5efc9544f239c523c8abbcce292ef15d067149740ab83) (ReplayFast.packedGroup 0 0x2214b6b974b11223c244438d4b1102139ca15972911063a84446958b1112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008806000080040000000000000000000004010000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008806000080040000000000000000000004010000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008806000080040000000000000000000004010000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 76, 86, 174, 187, 205, 206, 215, 219, 234] 0x40008806000080040000000000000000000004010000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
