import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f478881)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11b806)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xd65a5348)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758730c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1a631461883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0xe25bd24e)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10e1e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xc05792f0)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdcdb2362)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1d239c728e3)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1762d459833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xe75c7250)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xbc5712e0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d45689d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12581a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba1540e815)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcb58f240)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be35c678c7)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0xe45c1380)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10e1d9)) (.fork (leaf 0x14224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45b8a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc3d802fe)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d893) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045f8b9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xdfdb824c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x105603262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xd2d9e33a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb355f2bc)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xea5cd252)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb956b236)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x116a2b)) (.fork (leaf 0x110197) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x120890)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1f63cc5d8b3)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b448831) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf37c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x11218f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7506a)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11e88c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101bf) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12689c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5983b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xd159b244)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762dc59893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x129822)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11d80a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xdbdb035e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e2d459833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xe65c5250)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10d1ef)) (.fork (leaf 0x14227c48821) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11f88e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2023045c8a1) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe0dba24c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1171a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xd4da2246)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17e2844f897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8569236)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227448821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc8589310)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe37a)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x10d18f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc157b2f4)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdd5b3364)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62ec598ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x122894)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc738e3)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14685c))) (.fork (.fork (leaf 0x13224444809) (leaf 0xe7dc8250)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xbd5732e4)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d45683d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a452889) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xdb5af24a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x102159) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10616d) (leaf 0x121812)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3a473867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc4d82302)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2023045f8a1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x123896)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb4561234)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19623445883) (leaf 0xeb5cf252)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x85)) (.fork (leaf 0x17e2e45b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xba56d236)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x114197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10e1a1) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xca58d240)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x11419b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1da394668c5)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xe3dc037e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 7 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x11518f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x101153) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc357f23c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1181e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1161bf) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xdf5b724c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10e195) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762ac4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19226444809) (leaf 0xe95cb252)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xbf57723a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xdc5b1360)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1be36c6b8d3)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16228448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xc6d8623e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286))) (.fork (.fork (leaf 0x10c177) (leaf 0x12781e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda19426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xd5da4246)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb6565234)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc78881)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x148860))) (.fork (.fork (leaf 0x15626c45883) (leaf 0xed5d3254)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e478881)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb7d68236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141852))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822c456891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xe2dbe24e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xc0d7a2f2)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x108175) (leaf 0xdd5b324a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1422741081d)) (.fork (leaf 0x1762cc5589b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc728e3)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xe75c738c)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbcd722e2)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12589a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcbd9031e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de39c678c7)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102a03) (leaf 0x128820)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc4581300)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xdfdb836e)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b452825) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x123816)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11a804)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x13623445883) (leaf 0xeadce252)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb9d6c236)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846e8d9)) (.fork (leaf 0x111197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625c49883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc9d8c240)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x10f19b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ba354668c5)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456831) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc024e)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11318f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x79072)) (.fork (leaf 0x1722dc5a899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xc2d7e23c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1111e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x1121bf) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x143856))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xdedb624c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1121dd)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1298a2)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 30 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11d88a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822fc5d89f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xdc5b124a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xe65c5388)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4c839) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1101ef)) (.fork (leaf 0x1822844e899) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xc658523e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x202304588a1) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe0dba372)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xd55a3246)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f88f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xecdd2254)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb8d6a236)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10d197) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x120810)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x17e2ec5b8b3)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0xe35bf24e)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x11018f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x73066)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11e80c)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x17a2d44e895)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12681c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd0d9a244)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x15224444809) (leaf 0xe7dc838e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5602c)) (.fork (leaf 0x16e29c4b837) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xbdd742e6)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x121892)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1a233c668cb)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe5dc4250)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc54839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11f80e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xe05b9370)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb4d62234)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ea2d452895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12a824)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbbd702de)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x202384688a1)) (.fork (leaf 0x115197) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45a8ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c71867)) (.fork (leaf 0x1422744d895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ea3946a8c5)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xe45c124e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x12223c46889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc5a839) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xc357f2fc)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x118a2f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xdf5b736c)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x111195) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb2d5e2ba)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xbfd782ee)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10115f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xdcdb224a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xced96242)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1161ef)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xc758723e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x18e31461883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12789e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd5da4346)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb6d66234)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xeddd4254)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28da21dc28104d610e61128227068910be21787f3086f20641b441eb83d60d1202dc05b0bf510d606280c706cd10ce4d88a2288631e943d4834e885f28843f7827d0fe5108e1e58419843a08641a243cb83da0f2a110c22304420d1220aceb11d810eb61d68d0a88270eb4684440f875a341a206c3ad1a0910261d68d02816b02d46104407816a307a1ffc0b518390ff605a8c1a87f702d460c4105820a304a1fcc10518210fde0828c0e87eb041460643f3820a302a1c9c39317e90fc61c98bf287df0e4c5f843ed87262fba1f5c39317d90fa61d98b8c87cf0ecc5c543e587662e221f1c3b3170d0f861ce8b6a874b0e945ad43df874a2d621d5c3ab16990ef61d58b4a87332cf41de8399165d0f761de8b2a87b728442c243d9942212121eaca0d08d50f36508842283a7283c0e940f3941603ca0f3c1e706810f2e13d826a878b14d429b8a368783289436d890111850efe36d89010e190ee605d8a14875b33fc0008d0087472fdc2b98bf8874320dc143826e8737016402943958902288a1c9cbe906e62faa082cc071812040e50c8103020a28742c18a26871b2fdc5348bf88717308c092c125143102d660a8381182d02b65de80ad177d002e0058bcf177a2efc1c5800b07620ecc5e780b516fa2e345cf800b17a22ed45d4438b972229845c940b5977e2ef45b98a5716e9002e1df80b507662e3c1d88b81075a2dc41d28b6107260e341ca839b07420e2c0058ebf1d7a2bc2005c00b15fd0e2e1c58b0c87430e8458b439b87362c921cac39516690e361c68b4487270e8c5a940b587660ec41ce83a507562e8c5d28b9117262e345be8b7f16e62dd45b68b5b169a02d41cc8393165a2cbc5948b1d025e2c6a05acb3d166e2ce405a83b8877f2ee45d443bd877a2c641b58b1a877b0e4c58e43b98a0228521d9cb8306f62e121d8c39d075a2dba1cec3b107660e741cc8393167e2d0459c8b2d165e2ca458e811116350ece1d58b4e87630e945ae43ad875a0eac1d18b50875b0e945af43ab968e000c5a443a596aa0db45ab43a3871a0e745a1438d872a0e34599439587360e54591439b87420e6c58a43a187420e8c75e8ebb15dd0e8e0058afc87430e2c585439d871a0e64598438d872a0e34590439587360e54589439b87360e7475d8eb915d90e760058afa87370e2c5844399871a0e4c58f438d872a0e345884395872a0e6475c8eb715d50e660058af8872b0e2c5834393871a2c3c1c983951d6a3acc573439580162bd21c9c38b16050e361c683931d6e3ad4574439380162bda1c6cb050717283c580400b94162bca004c009153a002a1c4c0091536002a1c3c0091532002a1c2c009152e002a1c1c009151e002a003c00914f2002a002c005148e001a1c0c005148a001a1bdc0051486001a001c0051482001a000c001147e000a1b9c001147a000a1b6c0011476000a1b5c0011472000a1b4ca11141a28ca1b3ca0f141628c21a7ca0d142228ba1a2ca0b141e28b219dc00b140e0022197c00b14060022196c00b14020022194c00b13fe0022191c00b13fa002218ec9f700150bfe4f9800a85fb27c400542fb93d6002a17cc9e900150bde4f2800a85e7271c00542f1938a002a177c9c300150b8e4a6800a85bb252c00542d79292002a164c94700150b1e4a2800a8583250c00542bf9282002a155c88f00150a9e445800a854b1c2c00342a38e0e001a141c705000d09f6381800684ef1bfc00342678dfa001a12dc6f9000d09663658002849f1b24001424d8d8e000a124c6c50005091e3618002848b1ae400542398d6e002a11bc6b3001508d6358800a8467166c00342178b32001a10ac597000d084e2ca80068407164c00341ef8b22001a0f1c58d000d07862c5800683bf162400341dd8aae000a0edc555000507662a9800283af153c00141c98946001a0e3c4a1000d06f624f8006835b127400341ab8936001a0d4c499000d069e24b8006834b125400341a38926001a0d0c491000d067e2288002833b113c00141998896000a0c3c44900050616223800283031114001417f8882001a0bdc43f000d05b621e800682d710ec00341638872001a0afc437000d057621a800682b710cc00341598862001a0abc42f000d05261ff8002827f0ff4001413387ee000a098c3f5000504be1f9800282230fc4001410f800e0fbc002410d800e0fb4002410b800e0fac0024109800e0fa40024107800e0f9c00240ff800e0f9400240f780060f8c00040e980060f8400040e780060f7c00040e580060f7400040db80060f6c00040d980060f6400040d187aa0022067c2a70011028e1528008813b078c002409b83c2001204cc1df0009025e0ee800480fb076c002407b83b2001203cc1d7000901de0d6800080eb06a40004073834e0002038c1a3000101be0d0800080db0434002406b82160012028c1090009013e0838004809b01f4002404b80f60012024c0770009011e03a8004808b01c4002404380da0012020c06b000900fe0288000807b013c000403b809a000201cc049000100de0238000806b01040024033807a0012016c037000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa1c428826c8d0f288c37a845a8cd3048450c466593b2275c134449189222892330c87d0e221e1a32fc2b3068902f605e8a148b9f173c59d43e587ca2f1a258c4b11d0919562588e828ca70f945e4438b87162d9a2ccc59916ed194651086df10c61fba324ca1b08c6191650d862b0bfd190651082870dbe1fda31fcca90c5e32aa31dca1b0c5215ac30146399b82206c6e1463780ce288c43c8a148c47106413f82708c3300141b3461799ca0634671460f996e32e46548cab193a29dc64a46079ade1e4c6b845f98c3228722fbc26914b609ca2f9c6850ce90d7e49a835f144d178e08083088b2706e411d448588720e3a210c1b9144100c6018842114290e4e51283b105d60e4a200c787089a0c1c37b8a2287cf118c43183e1888e164c1b443b39316261c51b43b1944a26444ca8a2103720b921cec817102628da1c9c97f0f4e28820cdca1d08fe12120c8c40b0e9d06360c68191033628620c8c6a31429063650f818d032228743528a14871b11fc28b430582be05ec3a641058496206c51040b5860a289a056c36b080102ae50d898f0ad217ea04fca1d0afe18a430e400b871a178c05a8105074a30141c983e707c2002c1ce83b107662f945e98be717222ea40558b9117a62d8c04f8a1281572dac5bf80ad17262e445ea8bd316e62dd405584f3142902b65c68b7b17162e845da80ad17950f861f08b9b17522ec21f3cba907ce2ed45e6800b17cd178e08f8c2c871b310461f85e3185e0e3461845e3874a30041fc840707e3047c61543a587e2178c1f28bcd074a0f9c5db45e397c60f945e38bbd177e2f845ea8a6517a50f961d28bb117510eae1cc8b96874b0e641f08b9c87330f942f185f3074a0eac2e783988be70e2c5b445e38b322de22e7c5cf142a2cdc2108b388b9f2cdc0188b388b9b33c40038cf28b9734ac0028d2c8b8b34e438a8d3a899f133c50a8df1053237ca267cdf1099e37ca2ddc5bb144a395c4948e548b7739541a68e56896312c474085591cfd12c651284b08b473a841c48ea287d33aa40048eaa87cf0f845d083e90b320ec45be43e187ce168c1c583e08b4716645bd438b96c6286c5b284691425047e08f838b143e168c611411f942e308c08f8a288b67288c68e86f71a3d059e0b38a1c8b57289415481f08b53286c4c7859b8ae217ea2cccb7300d22dd22cbcd691af635f46b78d711ac62a1c6ad459586f60d9a2c9c6d90ead164642f885b146d16363158629088d07a600081e90b19163e0da823a8b0b1e542c2458d836606ba2c5ca1b0ae2286c4c786950c0116263008a1a865738e41958e3a8b0b1e641b44583944a230c56788c48af3158431f849a8aef17e450d45618c82191422341e794520d6c0f3455b8b66285a092c1250b46287a2acc9a31435155e4c688931305155637a880e8aa7021450a4031806228622a8c3130a9f0c541b3454d858a0b0c1a2454b899e28520d1ca150a36068c28b45498fde28822a3c397055e0e3a2a2c8bf1449150e71c89051c750d361a68a2882ef32a40bb8caa8a83171c2e18a368a7f17142e58a3689071f14241453d943e167c2f786748a771c5c1a744b19cfe3a042588993144114de50f869d0bd619e229ac82b104a0da2299c639146d14b6483890d146d14ae24e89788a532024511452798ba31ca292c4730c3d13ee513858109f514564078aad101102fe05f8a1489ff1fdc51044fd901e2abc4064331866228d227dca271366112425ec8f315a623da0edc4bd142d075e0ed81d689ef167c27ac5670ab913c651389b1089223ca277ce69070a39aa276c9d313f513ae71c8e3b1222244c1b444b794461bd44d884b689d32854273c193018113960608a1489c70da436c87f68177285452a80ba89c325f45648982872b09b4544826880d301a41ca8a1489bf36446d344dd9bfa0e0c6ff44d79d16135a26dca15031e02ea26cc623143912a62548e9489af12a474944b5896a288226ac8ff11fa28da267c885144506ee0dd84ce89a71dcc3b2875089a3274c4d586a113f5133e3718a2483df285c2d981ef0b6112e625c8a168987289c4788ae511e912f610a82030b5d129e2538a16895f26c425744b9842e084c2d744b7893a201225ac23f14fe0902259ce39062e38ea258ce7f073e3a02257c6f5100912b63a78ad70e9912ae4138a3689533a3c1c38e90894f077c0f085ae894b17c42f7834e893b1efc24e44a38cee2b2433e44a1833e0d3a24fca2310ea20320ebc1d70b6112763de834e89371e343c78a368933071c1b4448f891e2872175c2e914fe0baa24bca23101a2b7c4034495854a0da20b8cca902e232aa249c78115ae1dfa248c6df131a22fa217c42f1441120e3e1834e80d301a450e84831445123e2f58484891b0da422386e70f0d11a602f8469144107c651282e505da01ac189836683d707c40f5405b80b2016c4c88a2084cf2014133880a890b28744da861889030dcc2f185650ab911ae080830088cf16041a744658b7a170c21b446194461bc4402445f901a2b54405445b944626c43d3880488b327344c5892d13d9114650d878d0f1e17ec301898b130e28dc31f844f8c7a111a226c78315a61e1a225c991132a08ea224c89f11420d3a223c7910f160da2222ca23043e20144d8444188221e443a9443f90da21dc51b4437902a10da21ec853109a) (ReplayFast.packedGroup 6 0xfec639411f823e313a2d9cc35189d102608f8c4887eb30d462443df87be1c2c6e343df87be1c246d943df87be1c1c6ce43df87be1c146c543df87be185c6bb43df87be172c6b043df8b660f7c1fa84091a2916ce2d98d4c87bf168c1ef870319b5168e2c387011989161e27d86ff196113ee27b86fd193513de27b86fb190913de1fd85cf18e90fee1f983fb18bd0fce08f83f318950e6e1b6801104420e6a08fc3eb023e30da14ec123143e045409485f3142d0226367829c80a70db40448059029a014a277c0e701b613ea245c373113a17bc27b44898d260e2442f892d133e27b2216c889085910ae49e842a88df2704245446d938211ba213c9e10d510f4e4f08586877b278424443bb93c2109a150c9dd08d9075615081d4838b0eec0e2425587a609520e1c3d303850e661cc8bc3077a16ec5ed43eb87320fac2d18bc4896313bc258471d89de1c72386c70d0e391dd671b8e468ee738d4723476f9c6e39123b4ce351c891d9e7098e248ecb384c711475d9bc2104a3adcdbf1ba51d666de8dd28e9736fc6e847499b7a37423a2cd911b511d0e6c98da68e8335ac6bf473f9ada35fa39dcd6d1b011cde1ff8d56875b333c1d6473599a20eb2399cca719751cbe6528cba8e5b329c65e472598f6323a005c00b18d51c8e0058c6887331c8c1cc8b988e472e545d743e99d320fa2203ce9707d10fe674c8e9c87e33a5c74e4087810e314a1eec08718a1002e043800b18a90e961ee8c38810f1c8c1f8840707f2021c1d28c028e470f7461e471f87ba30ea1f4ce9b07d112a674684a8896339f4258471d9cf612c232ace790ca91c6e73b865489df394c277470d9ca213ba2ccce4f0b3115d6726859889bb392c2ba44139bde104a207cded081d133e6f584dd099e37da26ec4dd1c051c2e6d787099b321c1e6c387059ae6185e6ae85cb8b6635221ffcd1b07fd0ff668c83fc87ef345c1fb45c59a260fd22d9c4090b8a172c68885b31a41172e2e58d2e8b8b171469e43ad99c20eb21f6ccdf07d90f8e66e83e28b9b33641ef44098e0610242e68cd70c2e339a2e6c5cd19e91c0e6608701995a1bfe64b86fd99021bee63885cf98b60fee62383f3823e30ca1f5cbd90779047e2dd811f07f60fcc5fd8bd707d5047e08f8c248b772f042d1cb9517550e2e594838a882b2c9c1c543e9882a0fa42d18ea687d30fa47574415882a16ec2d18ea48b770fa475644ef89de399c2dd8e5c89df13bc73845998b3239942dd8e5a8b3313bc73745758aea398c2dd8e588aeb13bc73644138826133c6fd441389ba381a207c40f099e37e2207c4dd1c09103620684cf1be9103626e8e0087ff0ffc20685b31a5110362e58d3687ff17146a243fd87fa0ffc2d98d2687ff172c69a43fd8b8a350a1fbc3f707fa16cc69243fd8b9634ca1fbc5c51a810fd61fa83f70b66348a1fbc5cb1a610fd62e28d3e875b0eb41fa861719dd0fd62e68cfc87db104c1f6861719d90fb62e68cfa87c7103c1f1861719d50f8e2e68cf887bf10341ef861719d10f7e2e68cf687bb0f741ff808717fe0fda1eec11f18510ef61de83fd07ea0fb45fe43bd823e309a1c5c3e30b320e2c1ef83bd07ba173a15ec57514350ad615e8a27056a226451246f99cbe0d7c73046cf9106288a320c0010e361bbc367454b8236287a22bc27f0c81114e13f8a21131a1902210c36d08ae114a176c98f144a26544c8842105d90a6637c82990a951be6419826e8d4f0db4040806700a50ec64c783b089eb0dcc27a44ed90ea220c440855304e1002600484ec8c0726c451389b5136e11ac50e44d1801213421ebc18d0d4d0efe00283be86c3263c44d897a81830d840048293078e0f5a016ca15006600b406046019436180c555860083af075c50b40bb817602fa133c26714450bae1758a248947128c50f407f86f601fa180c301144d18863108a1c8c3b187450e45ff8bfe286a2fec5fd14351b8e3018a1a8c3f187c50e461b8c36287235ec0070d7916e62dc8a16847708ec51046cd80021b3a365c8c114491b264788a268d8f23cc5134387870e272a362c0050e191b0e4778a26814f029c50946798cf2287a33ac675143d1b063fa8a208d7f203451146bb900e288a35cc80f14451ade3f88a2087b301a41ec43db82060f6a0d7c001035d1ad63f98a208887000c221438387062242172c2e5144908f611e8a20847f08fc510424384862882120c241144116761c0859c8d670db402940a5814a284a054c0a914251ac61768a2485d30ba451242e785ce2892181c303144d0c2e1858a2686130c245134307860e289a09bc137143115761b9855c82d305a450e4341868228a2357c8c314491aae4628a248b6b16d450b45af8b5e285a2dbc5b7142d16c62d88a168d4b231c51246a3871227b234bc80b144519f64028a228cf719ec50f45fb8bf6286a33bc8bd144902e605c8a14816f02dc50a451d8a3a285222fc45f1445194e1b684528a43148450a45178a2e285228fc51f1429146628c8a148a3719f450f44178a3628521f7c677143d0eae3398a1e863f00241eb431986320c7c51a4027804e105c50b408787de021c5ee8bdf17aa2f4c5d48a13019a2ef45e18bad07560f965c880911725021e1f28bbd0ca6284c5d48bad07562e440438b928d23370429a8dc283f307d40fc83448d1f025404983448d17))) (q (q (ReplayFast.packedGroup 6 0x1d92207c8bb081d104e45d8de308250d6645f8e0e863f22fc70841bb8dc206ec5104197876a0d6414b8197078e0c7a096c8bd144504ae095812d0689191e3078c7d190d190e323864306d1029e0548a49014d27a6377830e8d6b1adc56586b493cf26cc4a1c98d1285279650b85b91576156a4f1ca71026d27860938a2888d311a450d49df8bd626d44bc49dd8bd628724edc4770a512766510827f09690f961f28a128ce7287c2f58a1f0a6e1a745608672939b224c3cc86aa932b1c1c4ca834e9397048c50f49c99c82390c2a18e291c59271e36e8368938b38e43be8e3a93870e2c1d18c4507f5270643a884a91eb23d451149b9822a28a21f7ca1f07de19ec25f84a4936f12a438d84d7132d269e3878713069d17662ec8a1a934b09cc41881f30ff50c9e4828327144d268e3428a1a932b28944c686d70a891c8e36788750729002e1d187231346310c4cd89950015268e1ee800a933704f461748bf9452382415a8e0a87472fdc45f8bf717f2266c1d18a1a933703c450b48bf944a0af45fc46f98df228a21c5c38b142522ce45988bf144122ee45d8a12932f3a7c1f44995874a021a403c8071441247604788548efb247448d83688dcb1df451246d18da21b94366499397aa03345e9497384fe09d24a8c6d50a89253e0c2812f069d226644c8a20901b203450e425b84fa096c35c481b82b605b428c451d8a3a056428b4473943a11cc40d494d943618a42b78588925324a44a5c34d144925260da8944928f17ec10185fe928b073c0d74531813a09441b3439187220e3a297c5310a5e28da429c44710a60da2448c447112125064a08a1c9287224c4be4941936618d2447c88f0ead24fe3c888c6927b0ebc1c7406380c6015249dc343146924e6081830890cb19f443286b9034e0da249bca23136a11fc33e49359c661dd441d892f9c82390c2598e271c5924867168e3c923f315c0a38c58922b31141fa462b943618ac231890f943617f455c85fe8a4b2874223858d0a490e665d48398882b009c052438b882a009c1c5490d888e20b2485cc570b823162484ce39123a38ea09ecc57027a3162483ca23086e145422f86eb08ea0da247cc47b069d145628a8a22816b289c05a8a81061123de50b856b0b8216da47ac81908ea1a5a0e0ca210dc2282c0e048f387e2101a478cc7f190d23be0638a1491c7187c0f185f891bf13fc0d68548861f1b4c366414d944e05a418483110aa20c3c0b78a348297052c0a6834480ff019403f47838f062b443c248c7882224bc41648c58aca0d3a461c029026d23065138e2909661da47188e41107522fe68681bb1a1d22f64d883b7144d216642c8a22917737941458de6916734343708d0e906f0c4441b48af8d72069c33e48ad8dbe2322455cca90c8632aa2afc55f0ab9228e4da847f0336078c30f487b8c4e21ea44cc6d90eae0a8c27f489186d20f8436c888f95461d5231aca1d0c5218d206ecbd517a6037406f8366911b15741a7421384261622441c8831429222e1b4843711131b9c4084885824a285a441c18f016d21ee3168a3690e736e46e6405580aa1aca437cdcd1bb921b623e834e90cf0d6c1a041d183a206ba0afc15f02ae1462432ca230dce1ae4151878890b32164430c4370d2d217622383690dce1e2242cca23155e11dc405485584fe09aa429c6db0ea5058e2d881630b6d213670f88499c62390241ec2950bed0416082836690771c342ba84a90e360fc426b8406906f0c3c51a417b82ba05ec28c48338c560da21abc357144d20c61378a8304d520be6438c9c8ef71dec514482d8ea22b2c3a9481d88ba194a24cca23142a11fc34b82670932147240dc62b0c3d1fe623187f8901f077c3004357861e0d5c184480d8c5611dc30f480b944610dc1b486e70d7120262a282130d49138e208875102fe156a0b5c74f02d61d5a217ca21085e10dc23184e2900f10dc1b486d90d8120160918a288ffb048c514439f934a0e7c51041ab8bf606ac2c443d5944a1e641ea47ad8f5a28723fdc08b011a0d123fbc6850fde19fa3fac35f06c61dfa3f9c16d0b5d1fc60aa81530e111df62b7891d0ced18d62bf86208c630e5c3be40e3888e18d431840e181c6038451a43ab87562b0433c44d582320d1220bc69b0d4213520d1c1a3082e05ec3cc44bd897a289a3f7c5a10b3e0d3a3f6c40b01591fa62cf84f48fa30da422386e90f110f5651286a50d561b6c2b7836885071aac141854480bf288402f83d48f9f225444b834e8f971b5436647bb8246045450b8685024a146a3d9c3490ef51eb6239862b0f3f136455f861e8f3b0e7c1cb897e8f3324044818368884311c42104795856a0aa415b8a25131e25ea02fc05f1425062e0c6818b0cf11df61cf897a8ef729c41a0465f8562197a3bcc69b0d06128a3bbc15502a60d1209dc1b5035d04e609c813b06cd164e1cb838e8ab328841cf898f144a288420c827b0b250e7e2ac839f14491c2e25d865285170a2c4318a208e1307ec0fe83448e0f226c44e834e8c63126c31884468d27226c22cc6ed0d990e2642b83890d261162382ce191c5d1c0e70c8e2a881b38346f4840c8e0337146eb46ff9b3636da37ecd9b1b611bee6ba8d888d53352c6af45cd9a9635922e2c5cd0b89185e6578cc28be732bc66445cf89ee32622e5cc83193116ee6418c9e87f7) (ReplayFast.packedGroup 6 0x103470e8e2d1c8615d425884a911e6135c32a84dd1c7a38fc2a18e170e05244e71c8e3b1226280a578c98d13e5219e5148a6f10cd2bbe2dc8aa30b6d03c60788a1a8213042408688068bcb286c22e85e50bf52bb647a880a95d71a0c3468a3695d300141b44a0f864a283a22fca23086e284423b845e80d701ac35844f5913a13d2076c9d701d92b9e0328a4e95bb16042ae4365944e0d942354adb8f8225e256cc39f072e260256accd50306334a043c087188a3132501ce39140638ea446c70711192b3e1e48ac38436215255fca250ae21b7c55dc67715c2151255cc39f131a08fa03dc07900f609020e5c09d013209020d7c1cb035d11ae51383af08d5219e15b88669567020c1cd46cb944a1b2c56686aa8bc3178450d4ab1897612fc1a74aad944619f456c86ba908b211438a826a9553286c4c885d7121d2a9e6d18aa19c8236e47188dcd14ce290254fc94706d1118651187bd08c10f2e3e083ca903f37246e586391b5a1bf2255c81f09551bde37b8a2294ef1bd451147c18f82288a508ca23086e0da44e3c6eb0d711f363e685448e6728944c68799139a28442b689c68e5b1ccc3968ca91956328464a8a7719251d96512898f0a891b8642887af1095105e50d898f0355104e04780910ce905360a68a1c8347285420b81a2863f104c18f43f788261b821f1c3e307ed0f761ee8c64810f021c633431f863e1d924dfc31f1c410ffe1ac8dc51bb50ff61fe88b307fe356234ac3fd1aa9133e1fe8d5286b3133c1ac440f9bbe103a1dbca23137e0edc50e41838d2a060c5094695942e1a5450d4a61820e298203fc01f00fd2a7650980c7010602a24e6c9cd144926564ca8a248ab326442ac4a9b83e608644a44a5b8f4e296a4f4c70f13d1228e4518a1c95330d245144a97822a28a2349c7bd0d252a4e2ee845d0e151de63bc8a1e95232634449897a8f6728a40f687b2951f289c1d785e2873700341cd4a6983ea29a2501c33514051ad635a8a2093c7278c50c43ab8756287a545c5db0aca167c2ae4a0b8bba11c422a870a837f06ec50581be8b671c7c2d94a89942a019405e49f18baa27c2543c9b113052a0e4408a14950326444bf4a7f936a25fa53dc5df12f529e60d7834494d715942fd44fd89fa288a4a1c7a71362250a534c2b91289299e6ee840e94cb288c218834f04921ae2530ca611449298e51187a7136a1a5a530c7990ade1b2a52ec5690ab9267e4cf86a294b726442eb8a2c9497286c52585fa93e311744f84a4d852a09d2048c091142502fe50a80bd149a02fa3aec75d0dc1294e5298a230c722882527ca15017a293c2724a599b92295e1ac8dd9099d14fe62b853f18b1136e50a802f09b517a62f485e7069d295610b836894a737041288dc29393007c00e80dd1425265e5128e151c3638cc3ba870d0952265c26b871b139215d2528cdb910df21bc20747019ade2a1c6b8440d8e02103229dc7190a750e7e1cf8a1a81fb289c18a80fd0169029e0538a1294972b0c2bb4a49943a324c31f8c9d19650fae5098ba907d521362ba8177863e21320b8c17702e228d203fc43500fd01f6180807d0611291e512856d0a89291650e851d11c612623dcc7b50f720d3a4f8c7b908fa194a49dca25131e273218cc0c901960c6421a460f868e24ea2abccb90c1e324c64e43319362155a195ce391c760cac19846439952190c6554573889227c2078c0f10ae6285a041c08101060d12501c3170666289c1b389111405290e6e68e411bba38c42078a41863e387a51fc689124a1a8a51eca2706ba0c02482ca2706ba0c22192c325120a289a51dc4c7098a0d3a51cca21036e08f205cc0b714b202e2519c0690cf928c650f84c7141928be2f58a2d936a261211eca210486294411e4a0d81ca03645068a1e94571a742fc4a07940e2892015c02b01752846512898d1126281a234c4691425283e3be800306cd283634287ef0ce928262ef89911309281e3658abb0d4903b62f589b3130903ae07680eb142e286c34285df140b26442fd4a0380060da2378c6f10d9928064c789848de71bc437949ff8e2e1f2a4feca1300460a2405446f38de60c024fdc1ab0ef927e603480be8aab21d42aa4951944a0d3c3838950857b0af450d49f78dd614a24fac4c1142927ce44989f193622612477c4c111de284a15ec5df0b51010e1dc8043016d03c607882bd144912860a4824f094127be3038d788bb309fc10f883085471d5c0b582a306d105462ec8151143927b64c7844b037228924f5c0c9019628d21f5c39907d6264c5de493588322152460c4bf0b42107c3f6483b8376269c36646f990761be449a483b944a1be47198775139220ea1d2c3a3188a286450b8c31027a0e946268c60917f1be446048bb8df220ea3aec8bb0eb9103645f88bb0819137637c84dc899f22ec267471f87461c7a2e2c8b30b890fde45983f68b0f0e8c1c5858719910ff645983fc8e6f22cc39b43dd87460f7245ec3a30749047e1c583a3023d021e1d180868b9f0e8c1c585ce89f70e8c1c584fa88130e2c1d184088b470e8c1c585a28ecf0e2c1d1858719850fee1d1838b07f50fce1d1838b07e50fae1d1838b07d50e661d1838b073113de1d1838b09ee327a392c00b0e491c3637c870c89631be4258471d8df21c722ccc6f90b3115d637c85748ecb22fc3b346e1917e)) (q (ReplayFast.packedGroup 6 0x16043f441d38dee074a079c0f101e517165b885c4909b36e44264b8184362a7a5bfc85113812d1e50a89eb168e28d25afcc950c8e17846658cc7160e2d7a015ca15018e00aa5bec58114552dee10d827f1061203e0f1880e922324441b44a2b943a11fc5154b79886a0ee258ac067016d207623e881c8ecf1d9c2e241e583ca0a0458a8a8d16112d3e5a78e388cff174433f4b77996617ca5aeccb516b916562ca85e095e336ac6da46eb886e1e6437583688b0f129457843e38b0e0f8a4fbc9bb106610dc4fb4b758e9236e43ae8dcd16a3299c7138a27144a38542a18b5090931da44244b738a4e16ea5b8cc7d0ecd1bae37586dd0d890e961d28b2c96df07741268ab09667063433d4a9394822cca2cac59519650826140820881af2f5406b8bd28c2f11e454945958c7e325219ac6170b890cce71c8e3b09d60cd41998594963332a4655817382e62c6252ec193016d05d66548cab0c8605d40b98618814b00dc052479b80520ee21e6c0310799185e5ac86168ba7174c52e47979ade35c43cd879696c32864622813d09f52cc66188a171432311409e8b6093df27bc5984b6d9ac62d8a5b5c38106cd2da652c86f896cf332c5834b6598c22cb25b1cd7916612d861fa852696bf133c1f1817696bb331c1f18d4e969f2d3c71d4a439af61d24595875d1b461da46dc8a4296b7149c6444b598a4e172a32ac4dd09af195426b486f8b962c422a4c98d0a910f966dc886f07c92c966448b249487290c45d4b259926292464e8b2496af386c6da8a5896ab331c1f14b538aea26da2d1c5a30b892d463b48a411093212445d4b4f86660cd41b34b4d886e21741b4844715a21b643624b4b8dbe263446f4a5d8b0229725a4cab1069e107c0564b4783120ee22b0c56b0d0a07bc2db840b042a1774300444f8ac2113a5a2c9eb09d12d0e3428a1a96830d3c37dc47b15251aa635486fa967f1b4c3784b3d881616c259dc8190d692ce636e88c8817302e450a4a7b932229ea59bc4350175166e50d89a10b352ca6654862f19552bb6511888115d90ba635882e9073e2ca258ec6eb0a29276e511881913b5292e50d89a10ae2292a58dc151029e19d2488c9110d89116636b8458963318bc1b34af18f4e2bc22a4c6df0a9127365128107021615bc4e64901944a1b744804a0f825a0ebc4c143a786f60da21c8c3a707211c6e38d8a228f2f1e5c1b4471b8dea1c6a45fc52d0d891c6e511888108fe26ec55647038e36135a0bbcb1b163a05da37ccb1d137e1be445f8a0e87cb2c7458d870286b32c6c58c83e506b10eb658d8b1d0759265e58e8996966b2c7437c49c396320f944e14b33963a22fa45dcb1d11751bee58d86fa8b0f0f9458c85868e8b2c6c3a244df9636137a08fc3e5023d173e1f28b190b9d13ee1f28b1909f510261f284088b470f9458c85a28ecf0f9458c876687f70f9458c83fa87330f941cc45279632149a27bcb1907ca13da392cb190e49002e58c800b18f63242254cb1d0951135e58e84d696632c6c6c64b2f963231e2596cb1918ed2cae58d8d8e8af3220420e885c889f15e4227849a94bf09ac52f8272906718a44194b2981e217ea593c68f04d126de58e871d136d2c9665a8c7f0b952c8e2b4876496432c641f284090a4e266c1fd45f38be60f8a56dc97f15c62b6a58fc41106d10b7e16f82e104751ebe3d78a808e031c046ad4b1d94462c745138e87137a3a2258ece87076e3a2258dcd831636360c51187ab1b092c6e510821f1b09155e651855691db040c1db88ed016918c611b87bb143108ce1cb839f0c622b944bf42138466084a317c62f02ea287258ccc6d02a231ba323ca1d192a32843234b17811e0a04135403380660d9a58ac28115a921366e6884c962729047184901944a240435240238512008a26ac11d09a92c4630b85c48047008c1044b0f944a24045034b0d995205cc6554b0b84e22a1413749cb9592272a584c295010a09b256ac295010a09c21f9c3e5142a2efc4c983f294ab28a415783c90f6508a6114826887d70f941f545e19912327452a415182a2178450f4aa7899e359a426ca6710992a7e13f808504dd17762ed85dd069d22ce510826d04d2218c3e084fe8fff288442884fe8c8b10dc3ff88030a390fb6090812708710a36307834084f30a3413c826c87bf28941b381b703e10e8e1f18cb3198d0e2e3228a9e809308ec024824286b32b541ac83a311660e2c1ef8dda87c72b541f143ad95aa1cb465183ad196e1cdc665874107da137c26787491ace1d746bd87691b1e2a9c45d45c595aa1712583cad507d91cd656a8734960b2b541d64b038a8216ba580c6cb050608cc1b44a2d8f6e28b2186c10106191d0e4c887a712f905de6a78d690b2e1cec6c787431b461d246dc875d1b9a1da4533817711752bfe4eb87b712f123c665b85570c7e23c257eca1b0b1a18024d7c5eb13a626bc4bf4afb888e0f84208882c95f30c941938366869b0d3445882e5056b0ad45144af7944626ec23e8aac95eb315c2e48c5895e7288c373881509f91e6e6b7879b1ae1295665a8c7d0b95283e70a8e1a94070c9c50748f382c629542db47e18fc21f742a246c9944e1b0c57086c8801f005400784388e072b547138a270b7632cc66383e31a9e358c6bc8d8d1b3e36d46e48a57137e38c43ba85cb0c2e171435486fb0dfa) (ReplayFast.packedGroup 6 0xe4629d82a285e7130421e4109822a0d8c43b8a1b0d0a058c2d8840b07da07941b1834105a609dc4288a230f46286c34281090f46130421e86fb143a264454785df05e5042650a802f02110bce4eb85728213285450d81bb052a02144b9851702120e0459b8a1c84ef079452a812506c621dc50981e5022a288c50d868503760d8c1c88a1314361a14038883d142a09dc40285df12da2f1213bca1300e220f450a81e50002288c50d836306820b4c13b856511820b7213bc0710bee1b3c41e8a1500de000408a8a2314361a141b181630b6216dc20585dd05ba18042ae8215020610dc183827703560da45e482f2872317d450a834117b20fb41a38343011617dc5bd827910621b3c149828712ea15ac2b286c1132205542ef8bc9072210fc28b84ff146a273c4e98411102e001c0b6855a92eb288c50d868502c616dc2ef8bc90c02085428b45db8bb629aa43bc92906811b0650a8a23143a174434e847f136a10f45f487a5156117d61f6883c8a2f10bc21b86c08213286c2e88b8b0c02043c08485f5085d10fe0918bc4887b174434e87ba85e726c44e342dd88622d0213bca1b132107965118a1b0d0a06ec1b18a2517ba26842b886770a8a2b84092811517ae058c21b81e5047225d20f2c1bb144a0d8c5ee8a1b0ae2268433b854515c2049434285171426049c13b81e5142a0054037807108760d9458b809117d6287213bcbd902422aca11cca230f4616dc16e8163143626840d5858911e61df4179823904ee2a3c50e84fd10ee10fc21e89d1133d2fae2e8869d0a35145e6008a2503760d8c5ee8a1b0ae2268433b854515c2049451186850a2e28940dd836317ba286c2b889a10cee15145708a2700de2f64433836d0b62102c383451786ca2fac50e802f142a21e4260869d0a2d2fae4288a1b144628944d087a30ff22f742b886770a8a2b8451381250d0a0d945f58a1d0d9e17444a6886702c623cc21b827709f930065098c01143628944d0836317ba06ec2b8854512da04943428805178a25d2600ca1507da20f228bc47f0a2d2f460938bd097ff08443888793111d2ff60dd836306822f64494806f17d52fee2df839c97f307fc21b4bf7805e06ec1b1829517b201bc5f58aa306c612b4494834097eb0c6c1908b4697e728740c98be297e324544cd8b6497df1a6433d40fb81f624125f6c0fb158f05044f141ff8a82156a04ac02f06c6297c14a81ff04d2084404a809300de2f4230dc61b0c3a2b1c50e4beb84221c443c98756907b07dc41e4249944611fc4dd867d0d3a238c5be845f02f710440bd851d105a09245584be98d2e288c52288e3012210dc418841102f60a1c3a64517806200bc28b4be7886e10443a64be5838608b25f1ca1d075e04040b34be18ada19da5efc6850bba19d248ac5b3122a2a6a1c6c69d07192de650a809716f12cde50a8b37012f01e404b821095cf28540628ae697bb24ac1a04bdb944e03ec18a80b48abf15f42af4bd993c22f4258aca15024e04841a2868f16292c9e14a8b2697af2894085810f0ada23cc33b4bd182420d125e7c02f052a1e4c1084b8d924e263442889d713e617c42f7853b0e9e2e342058586979b0abc1a04aab8ef20e720b6c5c70a8205b40bf839d15552f2e2ef868517892f263d38a22971331f46438b8914352f1e44f89e895cb25fc572897a951328540628a88978b19d455a867a978732cc5834bc187a228a25beca1d13762df25a9c4cf16a52eee2bd856311192ee64f58a350312030a3cfc79f14392ede34c86208f5f275c3d7435f86be28a21f9ca1317520fca3a2cd7b0e892ed6588863f1435173e50d85cf0c7e2c425d9c6df0e9d1d7e388875f0ead2ec66ad86070d510f966ad86070e82359c6bd87450e921d741f24baf956e19ea5d6c28114bd2ace045843a9493321c52441f383e62aca5cec5d70e8521be649886f14391a263458b9c87f3273c344867a87d30fe41f44bab8d2e2b442944ba5942e045450c4ba380d202fa1f2cb2d07c911e623c851686a3268459d420986a200941044ba1914a111a5cfc68b085d2cee2318b3a973b237c15184fe9737111c3e88b99883a11325cbcdc9081d29360428a4c972b1b3c3704b938d2a359a5c8cdcb081d2e3e0aa86a68ff320643fc4aaf842a0da226ccaaf09b127fe3e789ff069d2e3644a8b3e96a31d745a84b7589be2cb45ba4b8b8ba220cc3004b898b7616525c3c5d110661812203c215086d0fc61f88406899b29245aa442b885613325c2cad113b52e0e1cc83f496a7359c5a5cd7b16592cae6d586fc84f7086c13d8a5e81c32f540708bd290df286c63e863f10dd1b2651389bb0dea1b22582cdbb1b9929e60898a78955716441c145cd8b9a181c5b14a03898a2dfa3ffc8510ffe1b0655586c0937f206435f49979c72280c71d4775937e265c71884b31c821dd45a94ab3844a251239bc01100262aca1fecb0507f91cd639a873689532c1439b43f989520fe21f8c4a907e11d165958744965f2cac6d24b2d9656368a1eec3dd165d021e0438b2e960f33345834a9b98c62cb2459c39511652a0e42886cf10c609bc5098085150515262a48a2094c32d2c51044598f4a1162084c10f021122960858a6080ff007403f483b81d203dc41d4897856a22922e9c8970ba50ab61568a9a91831c4c4604b71824228622f3c5e7112e)))) (q (q (ReplayFast.packedGroup 6 0xbc1b183c3078e021414a80bb0192033c58a40d18d7e1bdc30140c38186177c50d40cb881607ba061c07117820f3c5e28685143502d623d8448813302540848a2300e22f045128099144e0d8c1e183c7019601c41e780950212288c3d38bc1144a263404c83630376030c42d80d1144e04040c88603025a26a44d689670dee02d450389190b222bac34d883b07dd064603883cf0212288c3d38bc1144a263406885f11306230438340cb942a00bc0c98085052a02ec5bc80cb17ea08140378b1482f70ea448240d1978a1a1450d40c38376042404a807117820f3c06185df143502663d3833080f3026403c820481872894493898d14461e9c5488bc512f625fc513889b113a04b40808ab1016a12b451289270822102c2d6834f0cee10843be407180e2284a04bc9cf13121a8a038c0950212288c3d3807113ae071404b82b514f6286a04bca1510a204243d381bb06c621dc0c881bf144a0d041698343068e025c4d880c3005e2144224836d052a2ff2061caff0bde17c4252853b0de1025e1b18121142a00bc5138205020201bc4828bd901060ea41da8067168901c604a810914461e9c1b1824d012a042451187a703760d8c068802f032620f45848295010a025c038822f0382070c116822b00ce030c21a83810246096415a817b0552289c50d89b10bbe1d0a12cc8630f4e06ec43b811514361a142ef89910a2e2f144598411139e274c40b881303fd093650a802f032620f414a8097017201c411781c100ce1a3a0dfc1bb10a221dc0c889d70f4e2e344c68a27020206fc2f785f1094a14ec38387cb141e1bca0c8c719032107164eb8a23098221e437087190e2e129414e8a1a837f1e9c4c6897b12fe1c1c301836d00de2f420bdc8630f4e28944c6892708ae29842238be681a303440bd85df143505ee4028bc50d0a286a068ca230212272c06882b5049a0aa451389b10e86286a068c10913a6273c04a89cb177a288c73981bb06c621dc4028341022a04840688109100a32fc6a38bbd07321c7c043800b06c604546178915191a1cb4254812113c20d0443b8e4913a6273c04a89cb1baa288c3d386391b5639cc3678293037e04241b1834110ee272c51187a7037624dc37b817b05a61c6c10241bf992a191c5b384cf037e0b841a382d30686385c71c85731362286c34287430df6227c45084491562102c3bc81ef0ab6241c6228af502da0fd440b85270a2a17844708b551c4e05dc6ca81b50c2d06fe0848363144606fc1068602837f272c5118a25131a045443b87a712fa226c44e8499143503462fb8071045e2f643fd836d04da03441a981150212274c4e789cb144626d40df82d3038a096450d435386a60b8416983431c2e0d544d88a1b0d0a26443a1819511650d5651380c10ae50d4e1a0811510ee274c4e789cb14461e9c51281bf131a115c32889630fc215c450d424d944a0ad40dd8927131a15142b88a1a832b112440b8813081607bc5fc40c1876a065406041c594461e9c1b18a27049a220449b41bf81a21e9c51281bf131a115c0e2897d06aa226c44e835315620e1455546178ff624d22b9ce391a8e201465f839906c6045461789150e3e021c646800b0e5a12a409089e11c92375451186391b56289c7148205020201bc05a87fb075224d40708d9516be15ca24cc6850ae22cf416e4259936a1e9c3a18617087a12fc224424d8dee08144da88e10e86286a102ca2702020c1a0bdca230f4e24dc37b89b511ea11fc34e8a2513ce2634513897d0202093444e8307156205ec3be8be10931025604a8a23021228744da85eb0f5e286a04aca23021228744da85eb0f4e286c4c8874312fe0ad45e08095021228745118a1b136a17ac3a182b506c61e9c4c8897f178204841a089290d3a228c51587ff087a07745128ab114261ecc169825904921a2204aca15040a02543d98a24840b04245118a1d136a17ac3d3899112fe2f043a182b514260d8c50a8295005e025c09083411252278451181bb010a20f4345893500e22f6401d80bf040a10d43a683810822145a3b1cb33016d1a3e5f2822a840b28540428363052a00bc04b8a1d179e1bdc4ed844707021d8c21a89f91559033e513806f00e208441838271019e20da04ac29513ce2634513897d056a079c04a820500e20484347826c8493288c50e85eb136a28ac08187a70d9e0a5449b82490dee0c1a3ffca1d144611fc08485eb136a28ac34e88a30f4e06ec1b1898d135e25fc4be8bc1139e0ad444d81dd17ba1ff455881210ef2284c36085f700e21fec5ec826d06da0a1c1408457069e1a2421b839d02621d7e3d0874c8d831b3c14a8a448d1306ec2fb8071045e1fec344410983ee04220d9c1bb00de06cc4288bfe8beb048c5d787ba8ae72ea44e1410982120abc5128a1b0ae20ad40dd89a1124e1512084c3c90211101e26289f083cb18042db8163080d04261b181e5021229f41a0443f944e38a425989208723288c0b185b71422085c10a85bf073a09de1c38a36821304945098a2304ee0d8c43b88510f46286c0dd81090ad6159421f8071045e2f643ff836d10320e4221fca1b021215942b581e506c6288c13b834105a6201421f8a1d06c621dc4288a230f4606ec4da82f3142a0a540428bf70ebe25cc1b689db07221ffa21fc7a30d0a264454785df13ae28c433a84c50ae5) (q (ReplayFast.packedGroup 6 0x385c51384b3068e0d0c6a38805197e045461788bd010e002c1f58915191a1cb42548e290c7210646ca8dab1c9239cc15186f7039a06fc06081d116be270c06e80e107522f6a151ca230c061d0c50d417b8752059a06fca2702022f545e989c901c2037c2a8817a8527288c23f8a230d2e08ac17042498fb6223a0e8ca23136a2e7450d41bf9446287445189b505c214520caca27131a0b544be88ed076e178c0cd413186c604545128491131a1b7c2b6897d05c2180c10688b280df284c5e0817f13ae2b240378a2302620ad418282a9144e26c43a18a1a82632f040bf89d703ee17dc367883d142a288c5e48ac913a6273c0378363024a06cc08a81210262218c13587fb03a229a451389b10d721f540ca897c826305fc40289d7178220f450a836303ee049412487790262289404a8d471c2e048408a89e10366288c31c85f70d9e2f241f58dd513a6273c739806f0526258c4aa82a3037e365449a87fb03a229a422d86b908f61f7c1ce844908161d343d082d7058e0b8c4838365098506fe5e488f5037e049438f8087001604546178915191a1cb465f84a9144618e46d58e4900de06545ec836d0892102c1aa868514350d5625181ef0d3a0b8462286b907ea0d52151cbc113ae0fac38f8087001607dc08a8c2f122a32343968805197e02546a384a90242049441e8a151b56288c7248dd5144e38a44a284b30ff621546ca825909461a745af8c4507ea149c50d890b15ea10ba149c17f14462b2414989b10e86286a149c17f03ee2f04090806f144e25143fd8131144a025470b8805197e275c2fb829317520a8a182c2b503ee17dc367883d142a288c5e48a25131a250c4be8a27057629a43fd883105020a1c2298803124e1b7c523843708220c143a6815d03850d960ef85b486ab238446685271c4e38ec5af41959446074412c845b0d7211ec0ca4353932210ba124cbc102fe275c1f5871f010e002c0fb8363022a30bc48a8c8d0e5a201465f8131144a02546a384a906820d1c1a18e170366049451186390bee0a4c367883d177a28546d58e491baa2b244e989cf1ce6024425d84bf0c9e21545d48d9506a611245138e2909660924511847f14c608ac17043539752024451182a313621d0c50d42a390aa36541f5871f010e002c1b18115185e2454646872d1a8e12a41a083470686288c31c883d177a36ac7248dd51ce6289c71484b30492288c4da8b9d1435092650e8b5f0202270c070831107520c22098cbc102fe275c0fb8363022a04844028341036604942fb883d142a288c5e48ac900de26344a18a27128a2f643fd836d10aa20c4140828714c20d4c3bc813105aa09240808309076e25f444e889b0932286a098c4531026205c4e789d3146e28541a982810dbe0a1c15183550e0e04c43a682e304b2156a1aac6df08a6263456489d3139e25f41aa8a470c9a19121a9c98d13a6273c25f864f0e0e0d52151c6df131a2ecc151840b0e0e291a116ca15144a286c3428571045905fe0bf89d685c3205c06142d18ac2286a0bfc17f044a089c5ec41f3944626ec4ed417f82fe28545e0883d142506ce494834082ff284c4ac817f056e0abc51381e7143505fe0bf8a2312b225bc4b2896d13a6273c0fb8bc100de0d8c092880506821de4494811507da17dc36781b30d0a286a0d9c4a3031a1a7417081b303ee0fb42fb86cf11ea048408a892914460d4c3fd81d10a2a204c1c88571143506ce51281b3143a07dc1b1812113c20d040f983af17b205542428be305a20d920d9c6f511ea288c28a81b3102e204c06181df07210d96034830d0dee116a1a9c35510610b8650e8a2706ca07cc37b8bd90cfa05540348be282ff25640bf82b7055e289c0f38a1a82ff2f04048864f0cd612fc32e84bb144625644b7896512da2b244e989cf03ee0d8c1a08929022a04841f682e10cca20c4367828711ea0d5451283530822058c2ad85c702fe170c1ce875114ca159450d435386c607dc1a0811511ea24a4037838511ea07dc1b18121022a0d0449489e103e62f641f7822b06a50fbe1f78a2308fe24dc53186f7102e030c1b288a287df28741d78155151e0b442424385944e08ac1a9435588ae1b7c40b8815018615b447988c886a7288c21b8b1d06d10cc64d081e685c307dc093843a84b31a1450d424d943a17a4515422d8b62286c51289a10b06151414186d711e611d40d584630cae199c2ee8577022206f4290422b943615ac2db82150c0108062b58b8a83ff1604545406f83ee01ba0f3ca25124e2afa0e2c5df13222b920e1c51f156a14620e0ca25124e159c44e849080df049403741098bd629fa067ca2702022412038c14106cd01be50980710212288c3d3806f1362033c0c88a1a837f242c57a8a108367288c28a86c70d860b041ce40cf9362272c4a18a25012a0ad43a18a1a81332f044eb8b08812b2f043d9406f80e20254100806f01322f041e78bcb143501be50a8193005e0d8c14a80b90422019c0378bd0812f217c04b4099944e06ec04c82b5055228944c689270a8a15c450d409980e2081c0f38a2680e3042451187a700e22f0404c82b514f6286a061c813086e10440ff4099942601c45e0810914461e9c04c89b10322286a04cc0c3013201c406780948323177c54040cf819e28540c9802f06c60a540d98b14819f289c0808a150326) (ReplayFast.packedGroup 6 0x1a1450d40dd824603745e28a1481bb0fb441e8a12818700ac5128a1b0d0a15c44d080c3057a1794098889b0fde28944938a251436030c2ef8685057a26842b885e5005603743838805152e037c33a41318bbe28944d08571124e037206fc12f0b6103763e6897a818704945128a1b1342030c15b81e7144d030e06f80c301b9038607c8ac68187030c50d85de8187289450d89a10ae21a141b181ab018626e40b1822b06d21b7433b8ae1143626840d588f3054a08e2061ca13018628541e483ed10790376512836301ba0f245ee40df944a0d8c1e48bdc81bb289450d89a10ae21b7c2a240c394361a1451289a10ae2179406185a10b3e249c4ca40c3943600ac4028bca81831a7433f40b985020fb452640978d1a025a05ac7fb04d5026e22e859a81331a142b885b680eb1fbc0b1403f88c62e1a015ca13007e00ac15a817f1592288c4d88743143501be45e8b65188a313201fca2700560ad4154803e80871fbc479403f944a249c2488571143500ae0bf806f0f8239244eb8dd5159239cc0fb8bc106c606cc402834113c232fc08a8121185e106445e8a231b5636540438639001600fc4a189b1144a385c04a8343068e351c04c802b007e288c04c86f51102230405a845a805728545df802f052a02144c986f507321a2c13c8915191a1cb425480c30056064c05c8043162a01a45a780751752116c2948bcf0422270c3b88819111e1d4457d87dd08160e0422483670ca6026c32e80dd142a021414a802f06c6030418683a9168d03767138b5f0afe18943148a1a818730bc45e808700162efc1cc8915191a1cb42548a151326288c56489431c2e18e46ca8dab1c92275c6ea8e73178228746498ca111e22d9c2678ba9138617845aa8d4f0b2e35a4596873b1b72137c3ad8dcd0eba299c5208b351c36295c6e48db51b3e21bc2e6409982fe288c564803f13621d0c50d403f82fe07dc5e08363022a30bc45e8087001627840378121144618e420c8d951b56201465f8341036604943e08e4913ae375456489d3139e39cc5138e29007e28545df8295010a2c244c9839904f20a0414289151a8e323439684a90132255406e83430966037c5e081f702fe275c4e789d300de1f041b18125036604544f08121144600fc50a8295010a2c24564809912aa037420c8805116a114c328889d1136205c061864f01c1030e06186851435030e25180c30b6e08dc5fd40df9c2e04c450a8085052a00bc513836301bd04c650e8c93194223c45b384cf02ee2d5459289c3175103864a785b081bb0a0451284530dbe205c40980dd0d062bac070891717c1037640b8a250dbe037204cc1f7142a2c24140808504f20a541b18a23068204943e08131050a28540428295005e289c1b1834301be0262098ca25026212444c686df0d0615b407040df8182064c5a38b15062201d41024099943a26d45ce8a1a807f07dc5e08363022a00fc04a8a250132227444d81250366288c24c8a1a81bb2f5c0614099807e02540fb828101322f041b18a23022a06cc092822c807f38a4513817f03ee2f041b18115185e22f4043800b13c201bc0908a230c7210646ca8dab100a32fc1a081b30f8239244eb8dd51592274c4e78e731a8e00fc06e896312aa06541a183470966059c06080df02f6385c0a28085177a0e6448a8c8d0e5a12a40b8843d143505c65af89c31751051670b836303ee0d041a18a2701820d1c06f84b31a8e38a408a8c2f117a021c0058a231b56201465f8dd504f205c40a2843d1435051664a872f095231140a28ba882cf288c4028a1d14561a740ee88a302ce1b7c369889711520f4c1ed4195978207dc1b18a2301ba289444d81b3022a04940e08499143505ee5118115024a227444d84991435059e0fb81250ef2288c3e08a1d0d3a11fc45186c101c202144408a4481c31a2c459839d086e10443af40dd82fe20141b18bc103ee049401f806f0242288c0d989d71592037412c84a30d3a311407087fb00ea180c3a18a1a81c31f041b181f70682289c50e810101c2385c1a183470182037c64a84b31a8e38a408a8c2f117a021c00589e1024236ac5118419100a32fc6ea8e7304f205c439784a9175205166a3863903ee045461788bd010e36544028cbf1c920fac48a83f5191a2d7c5908527177a242c57a8a1b052a26445cf40e1944e263416a897d076e241206eca25092215c450d403f944e2f040bf81f713c201bc1b18121083204544028cbf068206cc09287c11c92275c6ea8ac913a6273c73980910976197425f864f04f22ea406e89630e0e289470b8343068e00fc51384bb097e1c1c51284b3068e385c61788bd010e0fac48a8c8d1c52002c5118363024a1f040008075156207740ec819b02c616dc0608205106e051462b80e10a4e31141fa40e19a8e1cb42548a230c7236546d58b5f08fe286c312862915d900fe5ec803b007e0384060810102ce2ef401782950a12064c5dc829302f5059e1a1834701be289c2598d47185e22f4043800b07d62454646872d095238a451186391b2a36ac44089c305262d7a070ca2303362dbc0df40dd83ee289c1b18a23022a1f046ea813101ba2ef414a85090a061a2c07086f700ea06fc49b867d17b204040c98067076e00fc0b340e19446180c5e7897d155a1a5c3b5824881bb0d8c3e081f7068227840908a23032a))) (q (q (ReplayFast.packedGroup 6 0x289c1be82b506d6285c2a5803909aa1994367837d06fe0b1416187fb02560abc51283c9056e289c1b58a170a9609d4145827f0a9211a435980690d0d135651186f10b0d00e61be837f058a0b0c3fd812b055e28941e482b7144e0ad41b58a170a9609d4145827f0a9211a4359898d0072275c07684c7143a18dc425403980721b3c1be837f058a0b0c3fd86b300d20adc3438a2684eb09d4135436b8182286a13ac275098e1de2095c2c505861fec1578a25056e289c1be83c9068a0dac09587a7144504ae095828104fe0a2c1578a250dbe263415b8a27056a237c3d0827f05160abc51286df131a237c15b8a270e660b0c26a8a168f431d545d08a1a82571de40958a1e8ef309ac4eb8a230422161a399ca25124e1044399427584d609d44eb8b9487bb0f7462b8087117a30c46178a7318b1170e5098a2104fe21a2264c09109910b861708a1682db170c0b6477593ee288a168c2d1142d0f8e3d48a0287230e441f143fb852a1b3c53b849287230fec1c840dd81b603722b0c3fb0ac10f6e1ed8a28845708ac50b477197b228a238ecb8b1435171e38887150e3a09a22a9c8750aa50af64d182bc8653171c5124277865209da0a2c5ef028908161028a2684232254108456d912a15b23b5cbcb143d03860708a1882f71e8c0bd438d871a28523b3c11514511d8e3d4881c841307b4104475f967628821fcc3f9143d0d461a88a208c431e9459f45e393022b7c4bd42238446178a02ac08100a9136650e84d90c4102de0c680b6812f24b404b41c3838628523a7cbc5143d1d363d88bc68df71ea437d4299845a0a62082c1051b8109ee1e481ed04f514ae07280f7136214aa38ec3c914511c6600d801700e10c06010801d00e108e65138239151d01de505877c80e701cc03b83008de7289470b8a928317064c4fa818a89ef159427b46dd945229bc1a045638ac61b2a36bca251126263c1ea46c78d0a286a0eac3810d2103d60ea80f4886710cc35c430b944e0c2c53683068c831c2456745c983ee1902023c5c90ab50106023804102d10136026804502d1154e36788810aa62c2a361c1bb047504166e18a5302091b0603486ba8d7f045450b469b879e2472347c5df131e2602346ca2508d201742a882e88baf25bc739458b8cfe1c220c1ca17143615c42eb81830b16058c41946898cbe04ea341c5350cf2111a0e5ca25055220dc175407b839601ec183467f944209fc02c823a836306c40d7467988ee1aea333c1bb0481195e51189bb08ee2ab2322c783022220b2320c27f15a918ce5128571131e0a0a317ca1f13ae177c5188bde8c4b275c3db861782122b8c4ef45fd8bbe263c4be45e994520d24157877a882f286c2ef8a1b0ae21a1420b45e380b22e3a2e6ca2310ea26c437a87b7115d0af623482bc8b8f15c44c786aa8b5b2f041a04495948e125435245a7943a21ec2e8879e8b3736ec3ad875d0ed21c341f487030aea16567208e311482299c2c1caf11b9d026e04d8a1a8aef24ac4a54573904220a451b456d8daa1bc20a2c59f028915861c88b548aab288c43a84fc8a43286c27bc68509ed03ee51383670aa203ea28fca3309c9145e6e58a568a1f11a44d185fa8a13177c50045038aaa288a027c04f00a2278a27bca051435126624c8a1a89c706ec0da8545124e2892241c4c7098a120a26dc5710ec9120e224834f0906190202ac06100a9130e4c78707130912662ef86850b5112164c787b713e5116e50f86810d3219e222bc7110dc110f60d5821306d110ee50d89a10bca1c1a03fc62f00fd10863888afa88131c7c50c8c45189a2fc21f7cc870c8e328c47843db8056045450b403b8d9e21e41374039807200ec13443d381b62eea1c8c3eb0e3e31345b28c8909ee165450d42b985760ae43fd438587322cc2124ce410aea09221b2c27f14990d5650c8a17022a28a21a3ca1d0d3a228a1a1c46900b21ad2198c1a1034e1ad2186c9a708b10c1622e89a685c7285c08a8a1885af2e2458342a3992a1d9a149c88108ea2042143ca1500ce2972142c2b5055e25f213cca15177e264c20442778c66038a12ccd471761092638e89b70e062f041f84239856e28a2116c2871425084637787ca840b0adc51e407198ae316450c891f00e102de034850f016d037e50a802f01be02ec4ee41e793622bfa0ecc6f511021dfa0e8ca1b131e17f20c4c3b304ed034e50a8551106e00a40c480d3077106fe3d38a22836738a43ba8a268337024404784a2832b1bdc180417f9446238c43040c38b4e16943a740c18662289205cc4c1018100ae0fb802b0172286c06182b514f61e9c51140c38172286c01580c317920712061ca1b0056030c2ef829c825b1fbc5e540c3942602445138a1b0172030c015836302fe28740808a230f4e0644096860317b601f40e78195143600ac40281251795065650a802f086a13a40338bd082ff02e450d899100562f240848a2282f71c445bf40b98172286c2ef40b98172284a0b8ca15086a0d9c0308a4e82631bdc235406b80d60b9206ec44915b902e60988a1500560f240618125010a0a5450d8685055e045406e836307da0a7405c89731086211c41c887709c608ac0b88a2282ef220c3b14171885e26420b3c56b170d0516450855c82630374260802b053a286a06fca15005e136c59983b881bb0f24092802b01ba) (ReplayFast.packedGroup 6 0xb5c43c88b711721d4a12dc7c90fb210ca12bc44704ae1bac511425783da111c5698369077e246436d801103fa10644498a190e2a024c08a8a168127249c447822d1426016455c84b50929015e50c8123143d01464938852805b286402b871503ee111c049802d11d60db438a81f703da111c31b88e111aa286422688e915a6014420d8115142e095c12d836d0f8e27a41a78a8b1435096e51186b90dd210c212bc88f0da60d3c5458a1a81271e2437a8a2280af048c50f405186d21b643628437144500b601680510bbe286a028ca190246287a016ca190f4223ac00881fd144210641b6880305521c540fb84470c6e238450c844d0062096c19c8115142e049401684470c6e23842268b9b083e23a45698a23142e0db42ae834f1516286a016ca150126064c03381e309d20a1c50d802d04ae1a1451186f50f1223a402b86f5088e012c2a884f508360da448c8005077e014202bc4b508d2015c2d482e90aa2014212dca19024607dc38a880311d6288400881fd0832096c50c8115142e0bbc56988e906da111c31b88e1144615741a78a8b14351e860918a1e80a30d9c02882ea8dd32a2c50d45d79232000c298455d94421ef4472883b0cfe284a27ac55d09ea0d3c24e87ca8abb0bac078855d069e127441d88e50d610bee50b80f1168616e2177c4470f121bd4511425b91d6200c38a81f71432111c226841b06d21f444908d9703da07dc3038d5b1a8e32fc50e8715089a107c5df83990812324c62283dd191a32844788b67099e359c6bd8b2d00161cb4254874109be392449889330dd2044420d81330c6e235450c8a1d002207f451084191b2e07b40fb86071ab6351c38a8a1b0f420a743dd8b550d32353c6b18b631b3e36ec3ad858305de2a1413e86db1c2e0fdc12d88410aa9096e13e8dc31baa299c5208dab04b636d46e48a571c362cd42eb42ef8ea61d5436282fb045a0a9c48c82ef11c6247425a4921822a285a48ec469121d23ae50c81fb17a123961cf839709c1200e38a81f7088e2354470891d0d96289449045b5900616d231bc8e511d61e22269c63709a517e62f584970bf21a642b949219436263a48eca25123a1c540fb8a19088e238446a844d03f624ac20d8bd106da248450b8115143124ae1b48a25123a111c50c871503ee238451286db161e045450b4921944a159c503891f8daa0d3a48ecabd1435246629a8a2291c3238446e878891b7045451448d591b623543c440e3943a038c5db849a8ac7240c2b140d9942e039406c892708160eda385c7a70321092652082488be317c4385491787de2d9a48aca1b133a2532149c8190525083e018820f0925127e034849e90df2c8c51241d583aa041239fc86f1b810c4e4498508839b289c0e6831306151cee13f80b48a671cec39f87011acd148e1f583f484ef11fc440852281c71e3c3c682770a66038a13ac71504e9241e26787411ace137c52146a58e1217da23cca15156211e41a742f98d4a2892177c2f9054e0bbc51b48ed86be1f120f3c89303cd238e34f887a91bf016435948d7834e1f041ba8ada91a31bd44998780919b2aec51248bb8712126a459cca1196d22a66ad860716d90e9e57a83a690f3351c2678e151ab6181c6b3874110f110e620e8438838f071c35d415d82ba1e22451c7150f0d221e50e869d08fe238a442c731076d220e50d85df0b111abe36d83688d4b1a9455e86ae90fb153441bc2b503ce275c3db883690f335ec5ba486f8ae6370a30ccb0d0c32190a377c89f0dde20ea434ca1d0bd628aa2f9c4490a950e464e18c7d0b960fac48a8b89143617cc1c88b290c86001403845db8bb6286a430c46517f50c8649386768637286c342809a86330c6418d832113d5078e0c9810113c5077e0ef81e28f8b1b7444241e383c616223e1c571076d18be3e187c5143e1fbc317484b83ce289a41bc795144d20761f58b30825b04b450f42499c621dbc1244811988a0f742048c8d0aae191c64486731661200e56085ae858f1dfc16387868fff049c50c47e1942a22041c647a5945207b43d247db824628a23eac21b0b25023e0478a128f9b1e9c51147b18cbe02523d2ca2906922f3229dc0d90a761342036c7a70bb22882019c06d00650e9e48583a700e11e8650d8c7d14911de65d58a228e671a44001810485d328940db831305d11bc640684468d6f1c1c4c785e28ca70e7c1cb810889b7249c26d4637959a1d5221cc7910899100e162843886df0e7c1b78980815b100c20d80ac861f269c18745959c2a36ec3ad858316a1161e6cf8dbb0eb61d743b485951175136e26d8a248a9726c45438ac512f115262b585c10b7113565958dca89a316843f64471944611dc40c89b50f4e2e145314457820604042fc445583d617a21dbca170fde16c21bfc21b06c90dae499836a86fb21f422b436b910e1342145c45508e2194a0fcc15302aa07e208bc6751432049408b8a16834f0edc51389bd1445060651080ff021610dc3d386b68227235c468849280730a2c0d382c505861fec1578a25131a0adc513837f06fa0f2419e8113034e0cf4388803882272b3c05a82690ca21b3c3a684690d0e01a40c086b3069e0d140e08a1702262862145c1a70516036406d89a685170cf401c4275888e11320d3c7a7144504ae0e381a7038500e616282c30ff60abc51286df056e)) (q (ReplayFast.packedGroup 6 0x1654048813f0e2a014411385f70d9e28a40ff8a23144217bc5be81550d0e01a4359846908b22e92122ca15164e1bd43878ad7134e0fec21984a511a20d7c498881710261b7450b8a1b15d6016a0ffc13f06da269a09fc1ff097e2854099813f01ca03b40288a210b2a12541438a2903da28642ca80ed044e07fc25f8a15107a01445108133025e288c3d384950122286c2ef89910ebe09146a381ff097e2efc1cc871f010e28544c98ba90812323450c8c45164232242ab8b89160e133c51180511442286c72489910f4e1d7c63e800b0e5a1cd42ca80ed044e20f4099812f1baa18e46ca8dab012201a41528051144207fc50c8a1b0bbe04bc09f811504050a96223844d105a1b3c14c8553100224a405f87550686114c09180c7018a06ec3598b8f1c2e32fc1b88a1d192616ac31f83e4848b1a1c3bc86cf0532154c43f8871048a027c5c78067014202fa122c817143626442ef86f5088e10dc3c2875512621f7408a8a17012e243c2a0839d048a110a143c22714461e9c00980110bee2c9c367844d0dea28a41fd8791143222bc01c835f091a1dec36e892905a1080e50d8a170d0a15ac30082150b7107fe1b68449044e01445108a23040625c4327862103fe0d3c4408a1506aa016c50d41ff8406193c4b8895906da11241138a2300a228843d38621069e1a1c1988a1b03fe28841ed8a1883ff07fc335850106aa0a1c22641ff942a0d5402dc56503fe016c5c78a1c850f157c223420386da1124511805114421e9c24a8a091435074650a802f050d03b61b684c70892288c0288a210f4e275c24a8a09143501462ca809100a21c543888ac280a3288c028887514461bd4028836d098e112451187b7098228541118a1d01da28a402c800d0022088421987e314362874076839f04fe08ec0dd848303fe285c08a8a1880a328a40068011044216541b68a23092a02445bd827f0dea154c0288a1504462874101806908ee1cdc1b88a1b054a286c50e85eb145204cc50c8493058e1134499878d088e163431a81150c961a6450b83b303a10a96224856303fe286408a8a168407014450a8223143a17ac0068011044209fc5148a230b2a02445bd85530dea0db424a84610cfa1aec4af838b00a228541118a19001a0044110827f1452288c2ca809116f6154c34386f5092a1aec33e8a1d0bd624d402c836d0b02123c30e86590c961a7c0e480dd0406111c016844d0f1213bc16b8931054a28941b489d902ae056c08a85f909ea156a1c5c34f026611343c8878b0b5215fc22381c9035a1e7c325838a8b5328742f5861d0b1a286a2b1c36d08921bd41a7849d0c4220ec33f41d18ad6220a028c00d0022088413f8a29144616540488553092a12fc2b1836d08920034008822104fe28a45118b7b0aa61bd449a8155073601a4230867d0d761a1c25b84a512de257c2d48ad9144a014450d81c9035a15a40e845a9945228640068011044209fc2a9805906da08fc41588250b52045451445a9942e1fbc2af844717320da22b1ca1d10d211fc2c084b680a328942b18051173516561e48a288acf234c362455d90661b8a27bc447111d13d64968a1689ab1bfc40f44d3805213a224ac9b11445116627b8a1a828f28640a3845888db048c50c44599432064c461437d8982275c1be4025804e00942d843bf8cf62adc28d43bd92520d243ab43259b2e1bfc26a42ef944a263c44986d706d22b34452424f912a116412789e882bb05743bf42a7943a174434e87ac84b738e471d891b064a0e9c50b8257827a28620dfc115143102ae1e482b7071d024e3df861680af38a46dc875b1b9e1d7453386f91482295c4248dc912121a42028c0ab00ae07dc38a8447089a014416b81bf14410146055805703ee1c540f68a19088e113412d805104ae096c38a81ed1126089c569844702ae0da41df86db1232024c08a8a1680a30a9c50e80510e2a07dc226821106da106c1a785e7022a285a028c051022a285a16bc97712be224c1138a1903da1c5416b8115142e249c1de87e90ace234c36588c914260e5c0dd86df05dd0ef61b683bd0222127451143bd924e111c02887530836247a177c27f04750b5e2348499022a285a153c2a7083a28541118a12854f07b438a8051022a285a12bc71503da111c12b81570dd6288a12dc71503da111c510825702ae1bac5114257905a249c08a8a168157015c44982ef00ae07dc7248ad3126224cc016871503da31141ee800b1432111c22686071ab6351c12b841b02ae10740ac84d3142a2efc5ea839908123234396825b1b2e0b5c5d48b211912155c39a874109be0ef441a8a230f7a127425280ab0bce045450b40ab802207f420c8a851426288c6ea8059054e365c739836d03da07dc3038d5b1a8e287464a806700a6178450d8cbf160e2d5435b84cf1a9e273c6b185970b862d8c596886b1b3e11b42ca805f13b202ac3408572877b224c50d82e914450bbe510898d05de1e9c51142ef89c226c451142e9936217f216bc1f70e2a113420e8c45177e0e64204836d1432370c54281ed03ee2b4c38a844d02ae134c20e825b1b2e0f740058c8d0e5a05645ea8bbf0836224c7248d4717522c8464485570e6a10cc41a8dd5144636ac24b89b10f7a127425282d707b2121c1de8a1b0542132c4c7868f0ad2017c26485fb0c9a1eea16bce7309de) (ReplayFast.packedGroup 6 0x31141ee82a30d0a1a7409284a285470a8c1fe8b67062610241f543b9942a2efc0428bad073209b42048a230d9e09f41fe8b6706260b5c4da819f8ece30bc1fa852712162bd442c8a21043208745e8419d895e288a0c3c3cb197e0ef451481ed050231141ee8a190f820ee40cf8bc112d6255c1358bad04e60244046808b142a2ef436787b107322894204827d07fa2d9c18982d70d3a2cc43428571124e136c25186330daa1fbc0ce81870a3a2e1a0cfc3bd079632fc2ef8c4507ba0de434283e5033e288c3de812d177e0e64204827d191a0ff45b38c7d07dd0f961bc853d141a127451143b990860ee21e5ca29024628621deca291432048c50f43b98c5e0de21c5ca170d0a1f0a1c2cc4507ba102413e8cbf10220d0a122cc45143228545df89931641072665f8c4507ba287464981c907d60ff4204824486f331141ee83a504fa32fc1fe8b67103a0b5a198c72d06610d0e5b383fc8663245c1fe4245848a2d9a189cc8d0c8d0bbe1cc871e85af3234644855685a32874649863f11650a96594871915ea186206ec5d101ce167c2b280dc8547002c3968c7d191509f60058c8d0e5909166468ca111e107266498a1d00161cbc396863f18fe322a0e0c5b5142d06b601586be82a71e9c511405b89f6016a061c88f01862bf209fce170e961d7452886f282332bbc50b40ab83ee2c22007c00f1425014624d8a3712621e2200ac6cf017d004e3f8893c801f04fc0e08119145201441578a230dea0f240098091001e286400a80ab0f821edc4bb87bd033e257c03687a7094212743f78a21025e04cc13f85530f0e054c4d181ef088e07240d685fe82a7125c36381ef088e06940d085fe8157004c51483c900a20abc0e0800f143200544998931027e046451186f5092a091436784330cfa06644d180ab0e9a025c1ce834f0fde1194097855a8157288c02881c1001e24c449986f5048a1b3c21989a30232125433e8199134e22bc510839704fe086c055812f08220d3c22486ef0da208f411d83691042286c23485df0ad6251c371863d076502ae510821b00a20e5c51181c1001e1bd412286cf134604641af8a2907921e9424a867d0332269c4578013055e286400a813f012209f41e481ef094e12e40ed86630b42196447684d909e21c240a983af015509f62238751107204843204245802628a41e48a1902322f441f68121000228ec352401586be21dc0fd8bd0801f28a40098a1917a212540098a290792288c37a8119012209f450c82a3142a000400a800f14761a94367824507f50a8e55880010ee10a1e367883f03fd09f63e087b700da1e9c250849d144204cc13f85530efd091633e813303320d3a09fc13f145107fe14081ed04d907065148a17027f045450c411b822a286208cc8a106e628a40098a23092a024408c811b0c8228843d38a091435046e50c83731452004c3848051055e288c1e484950f6e17342818847107204fc22a811a83030574432413f8bde04a4450855f022a285a08dc4470ef60d2c49483bd142e1d4413e8b1e82330dcc51480130e12014451186f50122275c335864f0c82288450c896f13a6273c45085ef055e0f24511877b069624a450b855f05c210cc36783ed0cc901460098a290232275c02883730122190451081c106a9014608c896f144a288c37a8a29092a014433e88af0332046c38a81f70ada0d3c099844d0f221e2c1778a1a8237288c37a8495023225bc028867d033222bc08d89d712b228944498a290792004c0488ac3144204fc140826b001e1dc450c413f944a093c36f89a7069e2024097890c80a3046c08c89d712de25645128a290792288c04886cf110228545c08a21027e01441168281049e1b7c328894f095904fe4ac8a25112628844808a230dea125438a81ed0dbe202409f844106a9046e51489290232275c1e480130122046c51481211431046e3208709144200e43bd8a18823328a408d8a251126288c0098495012204645128893144612543d38a09143504665108927142e04643db85091435046608c8640823728944498a23092a046c3d38a091435046e51288931446125408d87b70a12286a08dca21144a046c5118a2900261254048864106e6060408c8a288303286c18985710d0a036424e413f94461e9c1b4843703020684294413d97a22862004c9330011046e5108a25027e28845128a290026288c048811b06e617bc32084851435046e3038d47186222f4043800b144228a450b811b197e365c5128e490a86385451183c91b5602440ff87c10f6e1ef44af806d094212746ea8ab11ab604cc13f8a15177e2ea41f9855313260e1408f8a9b089a32246468a19188a1e442ab872d027a15845b387350d2a353c3a085971ac6137c5968b631b72367c3ad8db50b061d745338a410ede286c4e686911b92295c70d8e331c8215d425883e909ae137471e8705081a1bf463e8bb116c2016a0ffc893092a142450d413f94520f2451184950122286c2ef848507960c4a076c3b90d9e147a02dcbb505450146138837904d9004e09f836d134e004c07682270b2a04fc38a85f70d9e0144510805b142a1404343405b8bde089c09f836d02921124511805114421e9c24a8a1b1412193c02d8354802703b41138595027e1c542fb86cf00220db40a484491446014451087a7002628a401c824501da))))) (q (q (q (ReplayFast.packedGroup 6 0x137c739870b027e365c5a544658a92285a1cfc69d0a22142c50e819d0026289a178ca230dea01444c3862d08ca14b4178867906d10afe51087a7057d05c6041817085f30be41cf86c28adb1fec5bd4543812205f433a453b8a660f2c64e450d8a1a1a421ffc5730d750a26510828900b20ffa299c3a3054a0f9224acc95092a2872293c15b02ae156a192cb5b0649148e48c86ba8a1b16fc39f414d82b6055c2d740d580ca0532069ca150aa203540694509944a249c20b86d68a0728a405a82b30ef513fe2b58118892b31f4417849489a739cc6cb8d9f0b36385c35b8a22892b0f9415283a288df365c2c3446d91261a3a214c6ad07ad103e26b8e4909b90ffe51081b9072e08ea1afc6e3110611a44f64359942a019406284e48037006c00c8a15086a021426943538aca1b8a192cc9d07c909266dc874b1b9a1d74533824886430ad4154884a857f0d4c510422d94520d8c36e41818642289206bc6851182176c1a7400d81ae06ec0068325000228645108397142619fc5e840d7801a288451186ed0f7a1c3c1e486cd12d20d64511800d14420f2406b86cf10ea220450a8b811425035e51187bd0a121c3c37686cd12da25a4006832508da287c50d85df01ae13ec513867d115e0604223835f0f0e286417d8a1707fe111c38787bd0dda1b3450c82fb142e223c1168a1b143e1a144ae896d0bbe13c400080e501d2143415f892908821d4c29a83cd096a10a4234850f08de243c2d283d90c1219ea15fca1b143e0adc17d8a170d0a01a451085df07920d040fe84ef092a19ec30488830bfe03c423482eb057e12d21ffca150a1614041d543598d7214543678875142a2e0450942bf862a175a006c32508da287c50d85df01ae14243878a230dda1ef427d8a270792000407486d3061e26444b4896d06b20034198843710261e4415f879114460f24541888f142e236c50c42bf8cfa06043c38069143210740ab82fb09de28543aa8753142e125442f87d7057e1a1455488e30cf50d665e88a188663288c35c851514261b3c43a8a83142a2a7c27f43258002089c5e88a1881af11b4284870f144613c437687bd09f6000407483ff12ba0c3c41d8a210436365c1cf8cbf143e385c6d586071a8e289c15b83c91ab6286c63e8a191c920bec50b8c2f12161a1445e806f010e321c19883ef0e822d9c26f8aa7169636e43ad8359188a242c50d88ab18fa288410d8d9712c20e7c1c08dab1446181c6a38a2709660adc71483c91ab6147c31d8a15177e11a45c1844b16e609fc1d18ba71a9e358c5b18d9f0b060fdc3b480d7064a324a1acca1d06b224f21ffc46d143e148c50c435982aa2f42192c5031279035e5c18d970c0e351c51384b31c52356c5ac8b1104b21bf4192840f148238c4720857509620fc426b84dd087e386c1ff835901ae0412291c2fb142e286c2b586851106085427781188a3f288c44089368a3b0244135450994aa286227dca1909f614243778a250e9a28841cb821b00022f4433f8a128a13039407b849d1445140e3ff877689f703a407b89a709e2288a26ac4d506490c0e5138303152a0c1a27ac36d0e0d0d161e480b4835f0d1420c81ae89e31b5434944ef82522862276c1ed17590d6e0fb835b0b59139e045893489b72e0c5ac44cf8e02358a263c105172d020650a8067005e10d404084e6894f183c51a83c306810ef60918a18864f0ef454d8c450a4509b636784ed151a09b20d9ce151b721d6c3ae8a251c5236d42c1859b14ce38e471d890903660c9c25343e598fa0f9450d44b9988a2e0a1f2c3a307ca18fc64a8b58895f08ac0d583690f322ce2023c411008d129e52b87331b910f4e24e854a82832d644cd83d2827304e41b38141023112965118475137d128e49388ac892b28743bb8bf288c3285c4938460891f1a7450c87fd143d026604c8a1689070f8c3234465870e209c411836888c3102c1c541c1924e15c4208815b0381116664e8bc288ab069c1d785fc861b0c341a740a58bbe0f245e086b6807b00f4052439987322a6c6228b8284af0f2c5ad8257185d0cc639283308687002c1f1872d05a20d0a229c00b07c61cb43238342823f0bbc08f44099afa2cba1fecd7b165d0fd634a853287d7133c29943e5996a2d52043c08719150f8e0438c8c8017021c00543dd938616ea1e9c9c30b950f2e4e18c88877b0fac2d943b987d61c7a1ccc3990b650a8e49382a280272a1400943a5825217d219dc6290ee90cb60918a2886470cb4191833b09361c44447430f81ee0c3a1c2c5ed07a50de638883e2801326ac00442fb822a28a2077c0ef05f5078e0f18a188627267451f406d8f6e01b216bc4db1449036e06d853a841f0d7c10742118e1e084213ec5d50ec5091665f83eb0e3e021c204827d07fa2d9c12282d6854715c43cc86df13422322143c7170f6a15b20cfc7111381061e1de83cb030e2ea44eb8cbf188a0f741f5840904fa0ff45b382d7048a13041c24187879632fc62283dd033e0f2c0c38379024a1daa0cfcbbf0732102413e8c8d07fa2d9c63e83ee830f061c1e58cbf145207b41408bc1074a0a8c048828704d60fac5118c4507ba2864204827d07fa2d9c18982d7136a067a1d2c3cb197e31141ee83a504fa32341fe8b6718fa0fba151cbc1030e0f2c65f8a2903da0a0462283dd14320ee41de83cb197e) (q (ReplayFast.packedGroup 6 0xb5406742e9942e289c2b8898f1442249c0a742d5828e15420a7c4a309220c5c15480ce822300dc511823f1c520b346ea8ba9077228a408a8c2f064e0f8c50b85710d0a048c65f812709de048472485df1ce6284c50e834305a226d45b385fd113622741678a15177e264c04283cb099a0fd4088841910aa1c2406c84f4822336ac50b868502ae15c44c78a211b2a00ac31c84df1ab61d242388b93138a05fc6dc8dcd14ce0c7c4248a411c2a22c42d88111029d0b3e34e8ab10f750b36514898f0bbe275c14e897b06c2227451d42a3859e0b3433f423f91260ba2116ca2712fe1e540d3807c83f3285405d8197063107ae15e866705ad06163df86b682ff181c5a5417980b207aa0aac9b500da28a42a482b50bf9054e2ef80930d6d0546335816705c21de20a7c5b90e0d011e4d9846c806f06140238a2902a2107401b8a2709de045450b89270d0a15c404c898f0b1206ac10a879906d21b6c464889280e726843428571063606ac2474037808e10740c2803702aa29d4514815102020adc1ae84ef022a2f4450b86850ae201cc44989270132263c0d585890f32085446486db06d101ce50b85710d0a28a406780730ef62f744c782d5013206ac2c4877d042a19dc36d8368807b06b43dd85bb144100de50e8047030a2a9420e814f0d3a28a40a88a2302f2048427781150f760fb40488a13142e15c434289270b62009c0a88a1d0d3a19ec23f8037143a11fc34e8152806f288413f8641007a00dc1b889b512de060c11f88251111054e50e8153136a05fa0a7c04714520bcc50e411d95d201c2023ca13142a011c0428331145206143f88ac3144226840a8811d022a28a208eca170d0a15c418d8927035603640a683cd077610b426586ad0992047450b8685142a02142b880d9124e1fc45618a21029e05441ae81250546146c2db8b1b046e0bfc1eb411d891e289a023c18514260cc40aa8a151452054402381f91446047450b802b06fe288208eca29023a21f41164047808e289c5118484808f109450b85710d0a28541988185029e28a40a88031024a0efc0f1898f0b1206ac3068235144621d4388892701b2011c47b83cd10ba10b418e8428884b045451443319426061450a8a1d066228a42128a270b96285c3428571124e179c06c814d091628740a88a23095e093c1a7448b94422e043678a2307a910965098185142a28741988a2906ba2a5c50b86850ae2249c06c814d079a109415082a314422e0410d827f0d9e288c2b8868502a2263c1b882bd082e220c24c894d047e20cc02f85350dce1efc27e42a3856e15ec51186df1342249c2b8837708e21c1c248830d0546232424583171271172e08a8a28866306145118a1d02a21c4451489d7066213c444e8a3b0539170e43a85e70dea26ec3dc867d08fa27fa2ccc371057a08ea2bdc15106350c4e42b83128a8f14d435d450985160da2257ca2313761bd43d4847d15ee07cc04f87610dd5055e0ad815713c90e3e4eb876a83831b3c4d241859452061408a81c0830b288c0c2838f144e093c08a8a170d0a15c406c85dd0636285c2b8868501b2177449389a10fde1f3c257448f8f9e0a8a207c5990962103c1f8439f8d0a249c2b885b28383070450b438f891e0e3c5108a13073e021411186690c810e7e50a8115071e284c510827f04360614513839f05860b1419e80b4873f285c2b88685124e0534510827f0436177c00782bd0a120b7c1cb877b053a1eec4b7839e891f288c08a8a210436284c50e818504fe154c5138a170d0a15c42f380d907ab13ec43684b6871f288c0c28a2709090e1634086990c4e1af2198c5d1131e275c5164185830a0e1446d8a170d0a249c2b8814d071e288c46d8a29030a285c2b889270d0a03640a683850dbe268415b835d0b720cc40c289a1070a236c50b86850ae2249c0a685b901b21c1a198c54511920c3418b859f0ba62a2c081857b060e241421b86f7034e054c1ba8330871f287451183af124e28a41ae83d50f4e0d441c7823911260a8a1c7ca29056e0b641f6838e87232ea4509899319260e421eac3af13420adc1ae87a706a2123c44983d4891f1b7c4d0846b019e1bdc3be86e5086e0da421ec4470d890e160c28a29056e284c46d8a170d0a249c2b8814d01b2288c21e827f0436154c2b8868514960e1438e443d943a0ebc3ea843b09210e163e98af2850718ac525894d0fce0f820c2ca29056e0d745098a21043609fc2ef818505f6151c1cb8a17075e288c34289270ae20af450e814d01b2123c4ec823b001a0b6c0da8553024213bc5e887fb06da1acc1a7888d00d2174c1c28103060e14d437b8496830b263c2ef8283131e28a42ef896d113a236c50b8685124e15c424c80d912a2061414e428391b6285c34289270ae2053436582830879123e51485df043620141b284ef142a123c28d82f30b7702445bd45b988ba16d440a8b868b6b11743d486b486cb07dc1b245b38d960a0c21e4167820e043c0b344db942e30bc48584da837b06f430245af9126127417443e596e60f922d5ca1d137618d22d4c66b0a561fba2cdc87b09b1165e018810313c508463da821089c326442ef87a71362250c0e284e1144a0ad404a4325992a0c922cac48308a62d9c483458783be06ac1b444858bbe275c2424573889203741e9454983ee08b2296c70b1b2e) (ReplayFast.packedGroup 6 0x26ec2d5880d0059038e4eb83d1144209fc05580851446287402189bb0ba2086c5c08ac3006e21142a983fb089a0bf4474858d0c3a136423b864d005a02562b78a1d0b1a174448a85891332038a021c9d707a22874513804302a2285401e8a210056045450b403d8d3a174451180950d3a174401e4095936a1eec04884bb097e176404a415183ee0f445118085052a0e54510802b142e219c0aa404387a228742e88a2300862854440869d02be28740218a150d3a275c2e88a2304ee1c4c3dd871504fe0f4404884bb159e054442242778086287450a869d144611fc44083d10ba201b43f0866b0c9e12fc4da834709e211cc23c848d0ad2206c17d811882bf28844d086fb02be19ac32784bf136a1c1c3d38473061a15a41aa892709460bec57988f282bf288c3f0806c814f285450e87e109760244440847f03861a742e884730a4a12343c3815f0a721bb45a480a706e601643204151843e26d404ac7070bf9010e50e85d11446010c4da81510e86227444d8a230f4e273c4e9898f143a26d408a809482a30214510827f059e045413b4095942e1a142b8892701b20d3c23e827d08ba054202bcd971b3e02546da80ff00ad0b3e1e88845043a08645e8427787a201b44eb8a21143a07fc10e821917a107fe50b85d1082e288c13f808507a221542a981fb0221010e08a8042812b36e43ad875d1b2e38a46cf846f0b0636d44cb8a6714a62da2021c08500861b3c04a83ed0b8d025604a89d707a2010c3678b8114421b7c4d08a170d0a15c406c8927144e0adc0428a1d144611042dc803f12de25b4278849109460c3454587ef062e23cc0818899120a0dd41d04043812a285c342857101b2249c50e85d1144609dc4d081ff12de0d44021870f024a2bcc04c816306d207842dc888c8087288c04a896f06a20f4450b89270dbe01b44d085710d0a2874220848d0b72043c4b684f10086128a13bc9d7010a288456781fb07a2086c13f8845143a285c511806d136a25bc4b6818304ee11dc415877884ef28742e88110821b285c49385710d0a288c01b869d091a058c18d866b04ed00fe086803e83ff0f4450b89270dbe26843428085143a174410d827f108a11041414111944613c450b86850ae20364493812917a202640b1836d091a07844464095810a264c513835d1c52275c6ea83d1143a174451181ed030e049c27681ff1b561b3c1f68e73136a263c3b380950f8239244be8a17185e385415a889b113a0cb4342857117ba049445e8cbf02420b3c0b18423177e28846ca83990c7211c442c83e3138a242c1688c4517522d9c2b0811086e3285c15b835d03da17a43e2818115e623ca1b0ca1d0ba2166a1adcd4f066322a46cf431f91fe234c071431d936a1edc261414d8f2205343c34079985e285c03c8af5009a1aa218dca1708221fca03fc9b508e6221c246404d942a264c5df8c7d0b45010650e8041009a01fa189c6090c1619f217cc2f90d550bfe50a84c107190aae50a82ab0b0a11d40e142e9943a324c31f845885ab058c49d42c993221d342f2834e853f016425a4253869224a4129407f80fe220a03bc96b00ed026e2b08d4e80eb0f946a74073813601d4039428989720c9212acd471ab6181c5a9425390a21082124c44f0cc108061448bd083d7113c447417f93a20c4a0abca25124e167c2d08950823b242c57a811c82730ff4267840882230fd405984df049103863428107021e0802059cd5b172605fa051cb59162235446b189ee81131a045f7407981fe041c3cb406d9426177c4c780790f8228a409084ef022a29c40918a170d0a15c43e68157057a04445118adf0f7e1ef405980e10e9e25ac49380d9023216c444680270206078403681830a6a02242d980a3009501b608a84ef142e15c434281190f7e1ef42ef80d9111a078449381230e9e25ac4e789d315be1f34510827f057a055c3e0898f143a1a7423f87bb033611cc30f850500da21141b485791602189c37382c907fe2762051caa502710226280850b0f75012e5098a2104fe0b7c51382d505520ea41da85ad00f60d6c0fd87fb04de02a405180890096094c12a829e8307288413f82bd13b207aa09cc41f0dea12dc35d855f0a6902ce03c803714461ef43df8a131452045450b87cd1442044413f82bd09de1a140ab857102421f042ef8a15010a297c54f81fb124e036408c85b1079a06144468027082a0eec21689d301522a7426586ad018a02cc26485970f7618c409c83d7000a060a088c7b7144501e601b85df006228a427781150246285c342857102ae288c11f8a270222040403c876b05d2226c44e896315621eec0c685110a16278c133892701b223dc284870685d300dc511823f144e0444514811509de285c34281570ae2049c090898f0bbe284c22a8927029e288415e84190b660b56510827f144e28a415482df019e1dec16c82db0b15053e493814f144d0256154809481c3144c28387ba80f300dc511823f144e04440808a29022a13bc50b868502ae15c40938a710242263c5098031142a064c042835905aa0ad449380d902321c1c0a380e103c60db41b388f70e120ba403c81ae85d3288421b85b485ab284c01b82cd142a0214018811103260d645148a23047e289c080811509de285c34281570ae2049c5388121131e177c22a82e90832215419e839f0232))) (q (q (ReplayFast.packedGroup 6 0xe40368a27144209fc0428a23012600e40368a27144209fc0028a230446086c1b280950aa61bd43c38a210436285c49385710d0a09fc0938129024215342d88709131e1dec398850f05be2332049c23f03ce16bc44987c10bb2061454f859f0abe21143678163082e123201cc1151442177c01c898f142e15c4342827f010a288c093812108320d942a9804704d61c540fd81ab00da0442023ca230f6e0b3201cca170ae228842ef8685000a086c15b898f0b12143c1d7822302020d7401c827f03260214094812117a21c240d8892712e602642d88147004e05cc05480af02d100e608a8038807b0a8c32f40399446288401c862504fe00f451081fd144600e40428a170ae21a1406c815304fe0b3c31280470242106403681fe807b297c10e821917a100e608a803d00da288c023827f043602542a98a270dea1fd40028223010a285c342857101b2170c32082c5131e00e201eca23008e09fc10d80950aa600141ae82b7131e00e40df8a168073174434285710b1201b42c6844d02621e1a002c005079200e45118a1d02a60394049811508c1001600281ad022a288c50e8039000a01fc01e8a150d3a174450b8685024a048c33d407f936a1c2a01ec115144600f437a8005134200e450e85d1142e1a142b885e7049e249c24480d9069e10c423e845d0c0a18b419d8af7082221fc4388b02807b045403f8a23142e1a142b88927007a04940b185b1014e1c9c15f403d943a0014513803d144601b401c8a170912249c36f85710d0a26842e88441007e029c57d848d088e10dc1b4885b15a221fc3c186c5058221ec30040a7943a00140708a16807b285c49385710d0a02144d08a23050207b40928163007e029c3d188750079029e276826d0f5600f203fc27f043602545138115000a268450e85d1142e1a1436f892700fe285c2b886851446249c36f827f0436154c4d085d10f4621443fc803d08820a0a03fc27b08820a0a01eca17124e1b7c1b84005943a288c5108005008e2854179803c808f07dc13f80ab06fe1892002ca2104fe00e450e85d1144600144dd8047006e086c2a980a7022a01fa053ca1505fe1f841538887012209d4567407f9446288413f8039143a0014023821b006e285c03f80958e2a1c4452f407f8dea154c24989330ae21a1450e85d1089a1e342c682770d3205542c44005807228745118005142a02540028a21022a01fa04ac153083e12fc3f0407f944628544408a1d0d3a11fc01c85d1142e1a142b880950e2a249c0368519063601fa04ac6850ba2049405c8413159d00160368a23143a00e4510827f010a02540668715014e045400240a782a6024c27882fb08c100165118a2104fe02540028a1d0072021406680a70e2a02c450b89270ae21a14511827f0436154c50e85d10cda058c4da898f101a253424640b1943a285c34285d1025219ea002ca23143a00e4510827f010a02540668715021a029c3258659031a045451080951702288c50e803904fe02140668715144e174450b89270ae216c401385b702c60364042827f1446263c27882bd0152031406380b116e22fb4320836706da0014071410d82a6024c278811508c1038e2c3888c819b297c561821f0c2d029e50e85d100720a7204ac115142e1a142b880d9143a174401c8a23012a131418e4095943a00e42e8829c808703341c14039943a010c01c8095143a00e450a89d707a200f413f8a23143a010c4dd85d1007228544438b7d08fe0a9c4eb83d10dea2204222806d0fc2024433584bf108a16bc053810c812b288438d8a148073288c50e804313ae0f442e880e3128600e441e8227044a1dc201cc3d1008628742e88a2301c6250c01b89a1010a26ec4eb86f5012a05ac17e86df049e0a6401c80e30086287451183d10cb619742e9827d134e0c7a01cc5ab101a09dc37582f70072057c367826d0eda08a436486510b020c1217bca1d0ba209dc37a844d0f0a1b3c43f887112621a2c17b42999446275c02180e307a228742e88943006e0bf412786df0dea02144dd8715063e16ac40682770dd611343c2887f10e224c417b83ed05310bde50e87570eaa0bdc20285a706c211f4233431f943a288c12785d1128600dc32d865d0ba609f41a784d106a90bf651185d112860fb4276416b9446275c02180e307a228742e88943006e1bd415b816b07a20fb4276416b82d6288c1278a1d1126196c32e85d304fa0c3417d846082d709dc17e8a1d0ba226ec40685ab04ee1bac36f871502a21e0c43f8871126223a41b0892510be05aa17ec15f0d9e0fb42fb415f95ee113424989a711da174a04ac6f5143a17444a1808513760f4413f821b170221142a983fb0f0e2ab432b82fd0f2209dc309848d0c9a0252071c0851446287402189bb13ae0f442e88a2104fe02ac37a80e300da0c7c50e8a2313ae0f44510827f015601b402186f5010a174410d8b81108a154c1fd878705fa09dc51186f507a201b413f821b0aa6021442287870b1a1e342e8864d0d32055417d815e863f08fc44989d3139e1f0442285530f0e124c3c8878d04ee0c7c34c84bd0afe0bc213bca1d137616ac378415f942e15c42c441559332267402840e393ae0f44510827f010a010c50e85d11446038c11f87c110aa154c0a88a1d01c6010c511823f0f7a1efc32d85d30b5e04542304151943a) (ReplayFast.packedGroup 6 0x17240fc88d7019d009601b8a230792177c1e8898f0bc6226c44e802515620a72012c115000a28540c98a23006e0f242ef83d1131e178c15a8893004a1c2c0d380cf144e04041ae807f142e1a142b880410252046436f8927028e2be42a88676804b00dc51183c90bbe0f444c785e3113622740128ab105390096510827f006e288c1e485df07a2263c2f1889311360ad41e78005004a0bec45888b5142e00ec01e850f0f7e25fc0d380cf05b60b6411d821917a1009608a8bbf05de001450a81930c0e288413f8d971ab600dc51183c90bbe0f444c785e31126289c080835d056a39241e78cbf1ce60f0c1e38a17185e1a142b882bd00720e6406c8dd5030a054c4bf822d08a6120c0d3874116ce033c02084df063201c46d58047142e249c2b880850252009405440479a8e09540d98d9f1152353c1928c45170500f650b85df014a0e2c0978a0c8077285c1e485df07a2263c2f1889b113a0f3c1b680a5071612644a78a0c807300dc1e48046806f288c025803700720abc1548a270bbe250a01cc04b006e00e451185df12860ad40028093022a285a01cc11500960adc51380370182285a01bc04b056a00e451180a1007a029c0fb806d022a00e450a8a2104fe00f405381f70436024402582c3058a1fec511803b0ada028401b82b5000a285c2b8817f050e249c06d83c10bba049c50b8a150a9a02bc1b686a113aa1fda057ca170ae21a141618a21056a28542a6877706da01641cd87ef05f201a447988fd11fe02ba036c23f0bbe263c24287bf0f7a1f042f185f713a6273c036811514461b3c15a8a170fde249c50b85710d0a285419482d511fa23fc23a80af8a5e070a01ec0a1144209fc0258a23055e0b2c158823f090a1f0401e81fd0a05029e08a80a1144209fc0258a23014e02bc15782b1056608fc3fd84850f8209aa057c0a7142e02840258039144601b450a88c1124e15c437a82b500ee02c450a86f500ee24cc46089270ae21a14510827f056a0b0c162821b01221cec0bf82110cc209242ee80af05f211a437140b18b5e0ca44698144815f285444089030556068a053ca21009607f4053865f043a00f2053c0a1009600e40028a2300da285c4938a15110215c437a87150d0a053415a844d014e07ec0fe8a2104fe0ad416284030fe215343fd839b00b201a417c81c30226071c3cc40a7847e0b5c27887bf1109028608a8a23007228540258a27056e0ad451085df106e0ae415482bb142e0b5c46086d50db6028450b89270ae21a144c7870906da0edc0ab888d0822161a050c12712690246260851c80972a5c02540779102124a025c039142a00145118a170d0a15c406c804b13421bec015888100ee1f3c37a84a3061a2a2c03688d3092501de51186fb142e1a142b880d90e0e024a025ca170d0a15c406c8927007228545118a2104fe012c03b898f11260af40488a21142e01dc15e8a2300961214449898f04fe1a142b880d9124e00e450a821b072e00dc11d81bb09c6232409083450ada1c54384800d03b20db42b188d30fde1202048c5af047e039c07b859f09021f041db806d05be1dec38a81f703b2234c47388c90e62026203bc04b144209fc50b86850ae203644938039142a288c048804b142e1a142b880d9124e00e450a8a23131e00dc46686d50db617742c481ab00ee1c540fb88810872029c226407780ae23b43e2836300ed02462d7823f131e224c24289cd01ce03dc1b9859f090221bc3e081830d960edc036816305aa236446987210a6a11d40ec81c1092d01de0ec88810dea2b5c3c040578232058c557404b944209fc50b8057057a02440028a17144e0d7402b8077144207f402581210831012e5118039142a07dc44081fb0e2a285c15e8a270bbe0014080835d124e15c434289d90252048c09080470b621dac0368027022204ac02540918ef60b7c0938121083101de5108a2704fe086c1d78a8f0b260b6c2cc405780ae1ecc50b8685124e15c40f681250b621d1c51085df04fe036401c8a151446263c3b282bd0ef61ff40c0889b113a1c1c103876b024e0484558849d08f60a2c4b1841911e61de4412824080af288451385df06ba285c342857101b200e45de8c2f0732249c1778a15000a288c70a80a11ce6263c72480570bbe1c540fb81fb14462854440898f142e15c4342806d00ee11d40e181a9037901de51188810221015e09287fd0232058c65f876b071e049c090806d13a6273c6ea8419126a139c39d86a51b5602443678631071a14346228b8300ae073c534830b0376138c0c080770e0d015e6cb800b07c61cb46a384a909062d9c1f584df1c52356c12a860700ae1654454825b064a353a050c5df142e249c2b88685131e16240d581250232058c10a86af0141029e246873103b50286513835d0ae2263c54789fb0301026644087868073045401c40738d9e22042a980a1017900e601c8073142e15c434280d9000a288c2ef89430876024e5138a230f4e15c44d08455029d01ce50b892700721b7c2b889a100e60ad4157854480e700e45118093049e01ca049ca1700720014092809280e7285c2b8868501b2177449380728127285c49386850ae2058c513835d08d61bdc4d082390dbe288c2ef81ab04560794049877d0879025643a826c8127058c0d5822b06d100e608a85df142e15c434280d9124e)) (q (ReplayFast.packedGroup 6 0x356c0028a251452289c1548bc10f66181c6a382fb185e22f45df839907c604e416887350e82137c6498dab007a000c4e789d3142e1a142598e291c92375470b8a2318fa321c64e82e904aa05043ae8769011e28745e08dab007a000c0028a251452289c15487b31a8e273c4e985df05f6285c34284b31c5239246ea8e17144602c44ac8cbf099a353c4548d9f1b6a04fc5338b131c8215d425883f10caa10fc70d8a590d220094314856b0426077c2ce408f82620fc409785751c822c4c5338873027e1a440128db50ad604646cf8c450cde22a426d8cbf16b901e650b8691004a13fa01eca27178200f403c8a23000a289417d8a2905521ecc4e989cf014a029c08089910f4e177c13f8a1706ba375470b808f144e2f0401e80791446001451282fb14520aa43d989d3139e02940538101142e230437d89910f4e177c13f868506ba02140c9815f034e258c30183090dee154406688c50081023e5de816501c6023c0af4167985e0e6450b890b0511059650b88c11446220437d89910f4e273c4e98685144e069c4b189a90c060c2437b8317019a12941a787ef01ae12042b281550fca1fac08c84470d8a05b42c340e39c52289c2598a230c7236ac51482a917821ecc3038d5b05f630bc45e8c7d010e04e46a38cbf09521d041cc848316ce2a9c3a287490eba1da437d89d3139e02944c887a7142e39240b2813107e204bc6228575170639040718b131a9e299c6b188a9081221ca0b2ca2706ba0aa4235800d0dee035c3f2851482bf288c37d868514520b3c0b2856b128e057c2c44165910223d45768447083a1e1c376815701ad057e3f387eb03d5055e3f387eb111d055650b822b1546080a053c2fb142e029c511411f823e2a6a0a9ca410edd053e5208e32829b36ec6e741419b721d6209fcdb91b9d002e005872e8273002c39641319ce61c32097ce730e0504ae4d982f082530f5451141138bbe0d7a088c4a7145104361648a1a82072b9411640d781ae286a07bc6630b5100fe07f803e81d3138451140118022139a009c2b7002502262e8808881cf1a140b340e58b6a2882071c49514350386157832081b70cbc19140d987da28a2066c0e9061d03060708a1a817b0f7405cc3270795029e23f89b50df626443d3851f0ef21bb43f280d6814b1bec44087a70bbe285c3428a1d068e26d434e847f0a4a21a4239861f0c5a222c20e841102da110c1e28923105a075c4d34079807a00145128a29144e2f046ea8a151326021403c80af014a1ff465f40a59ab628945148a2705522f043d9860705f630bc45e800b177e0e641f1872d1a8e31f41f787350e8239cc6d58a230c72285c7248b67154e1d1409f83fd1152353c052839918fa321c31f83a307ba2ea2052c495188a2e0a03cc0790ffa32fa03cc03d1782288c6d58639000a3754024ca29144e285451284b31c52385c15487b30c0e356c17d8c2f117a002c5df839907c61cb46a382d10e6a1d045b38aa70e8a1d243ae8769143a18fc64989931c922ea41f980a51a9e22a409c8db91b9a299c5208e311c8215d425883f109ae137421f8e1b14ae37246da8da104b22c4463e8140807b1ff403c89cf13a600145148a2717820bec50b868506ba288c0538101007a07543c88048807b00145128dab197e288c03c803d1ce62f046cb86071ab628945148a2705521ecc6a382fb185e22f400584b31c5239246ea8e17064e0f8c2ca863f075a31f464340a7997e288c0028a2500f200f47398d97139e274c2ef8a29144e0aa45e087b30c0e351c6ad82fb185e22f40058a170d0a0d747248dd5143a324c1a3863f136a1a7423f872f0a4a115c254874109be36ac024813f04aa2d9c1688c7d010d01264408a2514520aa452981d5014e154420e87c50e2a100201eca2705f6285c51482a9118209fc1ae800d12ca25bc10d8397007a2a3c00985510b5a0b4c024403d944e2874126847f020600f42a8851f0dee0c0a03cc0790ffa32fa03cc005144a289c17d8c2f117a002c5df839907c61cb45e08a15010a36ac6cb8a2905521ecc3038d471ab6285c2598e291c92375470b8a2309521d0426f8079015e39cc63e8c8707de2d9c12a813f08de07544548af51a9e12e41f240799b2e00145128a27096638a470b8dd514520aa45e087b305f630bc45e8bbf07320f8c1688b6704aa356c303800b0e5a351c254874109be36ac6dc875b0eba1da47248a231752285450e863f192630bc5df83991326356c51384b31c520f2c2668d4f1152367c6da858314ce29047188e410aea12c41f884d709ba10fc70d8a571b9213540ea8c4500f1029e50b81d50822029a058c123145102be154821b072e004c56140a7942e28941548dc11b86294c0ea810510421544083803b0ab603bc49482ea814b133463e8c868143177c2f18a9905d9024e5df8c2f0732285c5d483f30a7502465138101142a064c042801b00da05940ca4073899a0d6a036ca15018e00a4076404b80ce01cc5c74047888e2d342938782808b28540428a21018a017405f804513b100f6510805d0ef209444ec403b9b82370c34888290a8100160028a288073047c5b240378d9e21d45c040258d2216f42864005822a00dc1e883cf142e0014092876a800b00940158a21006e288c1e485df07a2263c2f18893144e0ad41e18005142a00e40428295005e) (ReplayFast.packedGroup 6 0x137c5b382550e961d743b48e4910e6299c5898e410aea12c41f88655087e386c52c8db51b3e22a46a784cd18fa321a012cbc1079201fa008c005144a289c17d8a17004a00d42ef86850fb60ab40088bc1024a1d3a008ca2903ee27840088770806b289c0028a25004a0ab45148a150b9208745e840259452048c01280350bbe0bec50b8685024a1d3a01ac049006a00945118a29000a289403283c900fe289c50a85df07862a143d3899106ba04040818191034e0aa4184831106ae065c04281270242188c147811100ea00a40a181e280eb064c513810106ba0aa406a80fa80cb28a40248a27142a065c0c98085006a0014512899114461e9c08080250bbe0bec50b868506ba0aa405780d1032201fc08181a70c060c241ab80fb0dee0c441bd806515120d6402081690d9e0a3c018856b02de044422388a2809300942ef82fb142e1a14024807505f6049450b407581621d3a024c035004a288c50e807f145200146ea83c9016232fc6d58639009100d65148123006a0bec50b8025024a1daa01ec2fb142e28a409181250ed500d65148005144a365c0128a2705f630bc45e84b31c5239246ea8e17177e0e646d58075079e0f2465f81130906114c5b3813f145201d45428005144a289c1e782fb03720d2465f8c2f117a2efc1cc811308a600f46cb8d5b0c0e1d0426f803500f504fe6a3825507d6137c0a080a30eba367c3b488a90262353c1f4812f0aea39045898a6710e637046e18a53049601c41928c45170501ee0898c95000a289451382fb185e2efc1cc8c7d190e327451481270242106401285df03720d2403a83cf197e22f42418b67007a0f240808d971ab609fc50b868509660d741548e291c92385c346807b16320e8c059808f07e500d650a8023005200d40f14113945201d41e78cbf000a289401e83c90786289c17d8c2f117a2efc1cc83e3027228546d58d97004a356c2598e291c92375470b8a23188a2e0c09f8a29144e001451282fb142e177c3ff8a23136a065c042827f0d0a0aa41a48121024a106433d860d022603c42b283b1072604244c085ff06321efc3de8469112e27f4453855105420dec02f413f9a8e181c254874109be31f4071cd4707de321c5b382550282028c3ae8d9f0ed222a40988d4f07d2038c1f24075945228546d5803d144e02145df8005144a365c01282fb09660aa47148e491baa385c51187b3015e31f409f8005144a28a45138a15007a31f404280af05521ecc6d58bbf1b2e009417d8c2f1c92375451189b5024601d209fc123020b30bc1cc8c87192a32746ad86071a8e22f41f1813907de1cd43a084df142e32fc5b382550146367c4548d4f0746059c58682a50e6601ba03acd5b0c0e351c45e839907c604e41f787350e82137c6438a25144e12cc7148e17197e2d9c6228255154e2e0c051852d1b3e37046e18a531152092c0388074807b28a401e802502460bec50b81250ed5029e3428537097604b201ecd97004a28a45138005144a0bec61788bd096638a47248e17177e0e641f182d1007a0f3c1e48cbf06862d9c6228b8318fa029a01ecd9718fa00145128a29144e0aa43d982fb185e22f45df839907c60b446a38dab142e39246ea8e171446321c1748255024600f2071c12f0e320c042ba81051541029e50e863f1926356c64384cd01660fd426f808e814705046da875d027e1da4533813116260fa47208172811f37546d581410eba1da409883e9025e15d47208b1314ce21cc09f8dc11b86294c6da824b1b3e01c4051403d9c52289c2598d5b0c0e22f41cc83e305a2324c50e863f00161cd43a084df02821d743b48c87197e13346228d4f170622a46cf8db5027e299c5898e410aea12c41f88655087e386c52c85171b82370c52986fd1056047419a8bb0804b289c5e0802513a6273c01e808f144600145128a2905f6285c34285df01a2029c08089910f4e0aa43d9827f06ba375470b816502be02140be8bbd01c503463d3800314520aa417d8a1706ba285400d8085018e00a403480bb024a1b3c0aa843701a21de2047ca230f4e000c0028a2514520aa43d982fb142e287405289b5142a021406380c110b210dc3678ad1174614a2012cc7d144600145128a291782023c6d58a27004a365c01e871900060aa43d989cf13a6177c17d8a170d0a30bc2598e291c92375470b81950ad60ef40d18bc104fe0aa41cb80af0436256449e808d0a1e163c3bb41a380de049403c419594522f046d58d970e32000c51382a90f660bec61784b31c5239246ea8691032a2f0413f8a2706ba0aa41cb80af08d6086c4b2896f127a023437b85150eee14d40da8242832b048c037c8bd010e04e43038d471ab632fc03784a907de1d045b384df030b09543a488730eba299c0c1c76916260606098817f9c820fc40b9c575025d023e5118025007a000c0028a250bbe0bec50b8a1d068e1a744da847306d2287423f89b504fe023a0b5c6bb04ce209410f84b4811f1b9c44086bb04ce20943df821f0f7a255c25a846901ad00966cb803d000600145128a29144e0aa45e087b30c0e351c4e789d31ab60bec61788bd142e1a142598e291c92375470b8a23142a2efc04283991b560f8c09c8025015e049463e83ef0e6a1d0426f80790e921d743b4813107e204bc2ba8e411626299c439825516ce0ef465f40259b2e)))) (q (q (ReplayFast.packedGroup 6 0x36ac6ea8a230c7228a40158cbf177e0bbc1cc83e305a22d9c0028a25143a17443d380031376264414287b304aa2c145338e17068601ec26f874b0eba39246da8a591c36053c4978575006a28a40018005144a28742e88a230f4e26ec4c882850f661d3406e86f50d0a2854042800f0a3609f40c689a7069e01b449f8333009900d60978062802b28a40918cbf177e04546178a17009200ac02b8d950006288c37a84ef024228544c98085143a0014512871503da1c246a3836d0f4e264406e874d0ebe0d3c03284cd1a9e22a46cf80151b5637545118639145200ac65f8bbf05de0e641f182d116ce09545828a67000a385c6da80351c9215d46ea8a29005632fc5df82ef07320f8c1688b6704aa288c31c887314ce001470b834300f6137c3a5875d02a6013404d4015942a13ac48987910836018406280150f0d026e258812f07e1019605c8ba8809b001470b8dd5145200ac65f8bbf05de0e641f182d116ce0954511863910e6299c1a1807b09be1d2c3ae81530f4e351c00186f50d0a28540428a1d0c7e26ec2e88c93144a003c28d87ed015a31140c6803117520e440768d4f018a22a408e8d9f009a36d412c8a590dfa386c206814f0e0a24bc71e840e80c70fc4258877302a612cc71340578006288c5148115142e1bd40908127142a021450e827f126a108c20c87150aa6195c3d3899109fa1f943ec87df01ce13da024ca29024632fc5df82ef022a30bc1cc83e305a22d9c1a18a170242049c50a8993010a000c7248dd5000a385c5128a231442365c13f89350846106413780ab1b561c543848d4704aa1b3c03d80590dea137c25a81410eba274c4e78049144600145128e171baa28a47248003177e049c0918cbf022a285c6178a211b2e28540428121126a09fc0558dab067a108c6a382ef07320f8c1688b6704aa106413786cf0e12016425a89cf13a6287406e834300f6137c0a0875d0dea0ce438a868509de264c4dd85d1096605440c6865d188a2e0c02b86f5022a285c27789bb144a0e5c094896f015a13f4036853504a20e041ef4057804a12740568079175221cc12b8a67099a00f2024ce270092370c219887312de299c5898ba907e61dcc12b8131099a0fc46a7812f115215d46cf8b57125d012637a8a1d0ba220a441080510d32250413b8535089a15040ac8384807b054c6a7813111520fc46cf812f1b6a15d401aca591c82386c0a74025942a021445784fd00da00b4125825116d5000e01a8003178200f2001c03514520bec50b86850bbe000c008c123024a1d3a001c005144a004401a802513a628a451382a90f66288c51089910f4e1d7c17d8a1706ba04940318057000a289451482fb002200d40128a17024a018c0328a29024207ec3fd8709000a289417d8a17024a00445108035004a288c3d385df0d0a2594024800302aa2bb2032cdab000a289451382fb142e28a409182a90f66288c0088a21006a1e9c01586391b2a30bc2598e291c92375470b806505f6285c09280111442177c342815480cb2bb457a8c7d00dd015e43b8341142e049451187a70df61a140328a17024a025c4c88a230f4e177c4408685021e15ac08c805711e616f42df839d0d2e0e1c0c4849b0b220e0c27c84f30f7501962238aed118e058c2b289a680c7274c5118a2113221e9c3af8a17012e23044408685144e0d7415481a712c626a430180cf0dee0c5c06682dd0aca120408c81e102da111c217843706d22b2c3624025944228a45118a1d004a28845128a29144e0aa43d98a1d0d3a174417d8a170d0a288c09181250e9e0fe44e980a4806b28a40028a25144e0bec50b8011144200ac51186391b2a30bc45e84b31c5239246ea8e17142a2efc4c98399006a36ac03183cf17820f2465f807f08a632542418b6700f6137c3a4875d0ed204c41f4812f0aea39045898a6710e602cc049406380ca28a40028a25144e0bec50b8011144200ac15487b30c0e351c6d58c2f117a2efc1cc83e3027228544c98d5b144618e46ca8685096638a47248dd51c2e048c0928063197e0ce425487410bbe1e9c4c884df0e9201d43ae8b670ed209544398a67162639042ba84b107d204bc32a80d9087e297c70d815510c629642178db515ea367c62288a91752026a03dcd5b0c0e1d02032ca29000a289451382fb142e0044510802b05521ecc3038d47006a36ac61788bd177e0e641f18139142a264c0428d5b144618e46ca8685096638a47248dd51c2e048c0928cbf09521d0426f87490eba1da403185770672177c03287a7139e274c5148a2705520bec1ae846b12ca036437b866502aa1b3c17086b880cb04c41f8812f0aea39045898a6710e609540328b6680eb22f41cc83e300cb155c5d480b880c738a40028a25144e12cc6ea8e1714460044510863914520aa401a8dab1b2a0bec50b802b1ab61ecc3038d47185e22f45df839907c604e40918cbf09521d0426f87490eba1da40908a15010a39243bd81fb0e12019c00d80490262018c45e8bbf07320f8c63e83ee80c70fc45b3812f04aa2132024c127144e04041ae82a9075e1ddc1f6807d00c603ea01ac011144228a45118a1d004a28a401a8123197d00d66d58a29000a289451382a91c5212cc6ea8e171446004451086391b2a0bec50b802b1ab630bc45e8bbf07320f8c16881390f66351c39a86070e82) (q (ReplayFast.packedGroup 6 0x28a40fd8a85142a288454f821d17a100261aa80490012264451187a70bbe000c4d8874314521bd4342802d0ebe04540fd871509de2f441b6844902aa111c226841b142100b60f68715115e10cc3f287d90fbe251c27b4009945207ec5108009043a2f42004ca29067a0bec0048a16804b09543b488730262299c589817e8013012451180350f7e1ef43f78009192a30bc3428a2903f60014512800b142a31f45428dab1b2e07b438a8193177e000c7248dd51c2e048c5388bd100ce006c0128107021615ac485833303aa00cc08c806f089a17047138031007900960028a25144209fc51481fb17a2016425a800b142a019c00d833914e2048c01a8009192a30bc3428c7d150a36ac6cb81ed0e2a288c001804913621bd40c98085177e39246ea8e17005a28540c98bbf1c2e2894511882b04a2092c0198367089a03e401884e9009e0092016cdc30d7600ec019802d089a389c0188359169e0474037403d820204da01dcc7d0bbe385c51280ff06f606940d083330bfe1b8c4ab844b01e204140db82eb0a9e389a01aca2903f600140058a15144209fc511800313621bd404288af086628540c986f500da288438a8a2514e213bc19c8bd100b212d4128882504960d9c1c080f9088e0da4226841102b600c4077802501d900ce6178399190e32746ad86071a8e0bbc043813907de1cd43a084df0f221e2c2238643066607545e18749188a09543ae84db10e62ddc533803c804b04dc01982ea801330bc51481fb001628545108193010a0024012803517a1002651481fb142a28840018085033a01a400488df17a100d603388de804b002c0b08a290006288c06e849d08161efc3de87ef0d0a288413f81fb0e2a26c42ef86f5001600145128a7117a2016425a80250ad615fc31481ef08ca0464441892d026e16f410b895b130e00c447d87871266126a012ca23006a288c3dd80ad0c2a151a004ca29001607ec0fe814b0092000c0058a29150a2854510819d0c2a002451186f5086626c44578193010a01b40fd8005144a31f46d5827f1b2e07b438a85df1c92375470b84ef17a20fe402c84b5004a094441488210496389c5a7811d00a20d9c037838100760754223838502b21132024ca15010a28a41e4804d1446002c5148a1503f6012c0248a29001628540fd8a2104462f42026c0610d9e01341344061942a021451483c9158628840018a230dea1e9c2198005144a0abc3bd8929001e018450b80970bbe1a1451184ef053a05544e982e080c728843d389910ebe177c50b868515f6018c2b5880f028a0432031ca21142e1a142d080ad02aa10ba024ca150006288c37a87a700c2285c2198a231026205c04b87150006003c2ef8a290dea002c14e80490f76274c11a805080c30454514404d844a089c5e8404b832602141f6804b17a101263f881fb07da2f444c8891d0d4d002e0018a291446287400583cf17820f24024804d022a285a024ca2900160f2450e8a23178201fc5108a150092172410e821917a10136339876b014e12ec44f80f680930184514800b079228745118bc100fe288413f83cf000639246ea80051c2e01246a3804d0aa6087410c8bd080c328a408a8a1680af0ad4159865f0bc601642ac404d943a01fc6cb8d5b0392181c3a084df188a1a1437a8dab177e0bbc50a8993197e174400a85a10e26283433d808902662ea434f82c70f0e124c13c878d023e0ecc1f182570bc60b4426688cb11ba2d9c6a780b31c76389c02b40499452002c1e78bc1143a000c51183c900fe28840028a25037200dc5148a15024e002c1e48a1d14462f0403f8a21010a2a1436781210c4500de34286f50ba2005420585a1141a19ec04481330d3e052416387870f261e343c8873d0e7208241d986a303de04aa00ac0dd0099002e514800b022a285a005ca230016000c50e85d116fa2304440847f096d002e50e8003145200145128a23142a021400a800b00fe0abc52a8037159e1dec494834b142e1a1452d84fb001e037413e89a708921fbc06589290dea24fc02486cf012a08a434583e703e6201a024c6f50cae26ec22f83e10f56218c1354037806e0bec50b403794521c540028a25002a2874511800b00fe295400186f50ba21a14244899114b613ec007827d0fee11243f786990d3e02b40608649086e111c44883691596216c45f400b942a02145148a21006e28a40248a29022a002a024c115142d00de42a821d04322f42005ca151452288413f80ab03da181c6a38d5b1b56365c00a8c93143a18fc5df82ef0016000c5118dd5000a385c617839907c60b4439a874109be01244858c4517062d6c174825502821d7403080370006037451485d1001e04a40588a0c8093287400a8a15144228a413f80ab0091018650e8a230ba226ec04f847d0c6a1a7c085810709d61a146a38e49145215cc20585a103de24b403c887314ce054c09883e9025e15d4720814f1c3629640918db5197e01ca02bc331014501362b9847d096d012651481fd03f61c540018a230dea288413f89bb0ba200145128121053a2f4420c800f06da01642a98573096a00d609987870f221a0a00aca1513262efc0018a23143a26ec2e88a29000a28940918a71022a13bc65f8a17185e0e64024802b00ae365400a87a713220a143d983411a8e1d7c5d483f304ae13346a788a91b3e) (ReplayFast.packedGroup 6 0x9fc137821d17a100b6460802d113e2284004402d84ba1c54440843911821bd451089b10bbe00b4012897907a614ac3df83730b3e12042be812d0e1224643608052805b26c4510827f096a11a402c870906e61274472823d0dde0d3c23d85f0804b28844e78715110210e446086850dea26c42ef827f004a1efc3de849d12ae1fbc1b98565090215f42878709096a246435d806908ea014c246850b0a02146a012c715110210e4342836b0dea26c42ef8a2104fe1454457897d11ca261c01686d10dde0da411e823b0ad62084234802500a100b64d888810dea19f423d85151182288413f80090fde0dcc240857d0e1214d414f40258c7a1b8a011c715110210e446081fb0dea26c427d87f100120dcc450859f090215f43fd8a21043609fc320839b00b201a429184b48013220447c84b6800f001c1ed80071452002c50a8295005e064c51085c904322c52003cbbf05de002c50a8193132602140018e49145237540028e17144a288c6ad86f50092177c4d88009000e18e43a1870b01d21e9c4c882b511422f044e989cf1a8e01b43bd81150c0e24a450b8c2f0d0a0e641f181390046365403a87350e82137c012868b15122d3c6d587490eba00b412a8b67197e19bc338801500c603944d3402d94461e9c4c8875f0bbe26c43a18115142e1a1438589cf13a6228444f86390dea36ac4398a6702a604c41f8812f0aea39045898e2711ba233c09280150866039443889a7069e011c01e8644804b008c6ca8d5b0006012400380e90c0e351c5df82ef001228a451185df13621d0c3858bc1022a30bc1cc83e30272001451282b5142a264c3bd8929142e1e9c03a87350e82137c342800b03261bd4042806d139e274c31c8e491baa385c3678dab08661d2400a875d0f8a19bc1ae820f197e389c1ac8b67169e0092011c0091452012451185df000626c400387430e162f0408a8a170d0a0ad43bd80e91252273c4e987a70dea2854042872308661f943ec87df002a12b42d2852080371dcc0c04015942e0b842b588610231001e5148007022a285a003ca29022a2854510827f0012021401b8a291442001c10c821d17a1001e00d8a29142a28840048049001602140018e49000a215434d803b1782177c3428a230f7a1efc3f786750cf6365c6178cbf07861b3c6d58dd51c2e31f40038d5b0c0e351c5df82ef07320f8c09c8cbf09521d0426f86f5089204cc1f9849311ba232c0114007866e365c6ad86071a8e2efc1778c2f07320f8c09c84a90e82137c63e83ef16ce09546438a230f7a1efc3f786cf0d0a28842ef8a151baa001c38984a1002a15942408c95188a046464e8b830a66353c454803507f6056c02540079446177c2f18c7d0f7a1efc3f78d5b0c0e351c5df82ef185e0e641f1813909521d0426f8a15051e0a5c36786851b561bd46ea8c45170600b470b8a25000e08dc195811901c603c40e58e26805b00b4019893307f6057409987d10abe127201dca29142a288400180490d9e06742ef8a2313620214004885517821bd4457869b0d0a002c4d8897911421bd4277829d0cf6066430a85f3134e0f64099844d090e124c22382a1126615ac02f8450806f09c4514821d04322f4201ac8e911a6389c71d84d28067262c4c38a2309361134099801509920f5c21384ca805b1b3c51187bf0d0a177c50a80ff0066261c4c589b10dea24cc498849b0956113435d8133034a0684016403387f60132016c3530939008e7138e3b01c5006e5108009142a0214514812700c228a450a8127000a28943428a210012177c0018a23005a2eb434d8bc100661efc3de87ef0cea006c38984a10e561ca422481d70901006e5148121142a00240028a251442049c0168bad178201242ef869b0d0a288c01987bd0f7e1fbc33a8cbf177e30bc1cc82ef07c6002c63e83ef16ce000c36781b9006e325402b8d971ab6181c0c3874109be0d244d886f51326392470b8023197e2efc617839905de0f8c1f78b67142a2eb45e08d971ab6181c0c3874109be289451081b91326385c033867f00362b64224813307e6024c3c3849301661e4446e803480472f440f4803b089204cc1f980930f0e124c05987930f22237401180348077289451081b91362177c1b780a1047a01ac17282f5013a00ec07940618242188a026c1330097132421583cc807703d40e9403582ea0ccc713808e806700145128a2114522854093802d0d9e00245118003009226c42ef86f50016064c042806d0866289451081b906922eb45e0823300ae08f4358806b0a6100b6514825f043a197c3d940099452002408a8a16801328a408d8685000a28940058a1500121b3c0018a23009226c401687a70bbe1d0c4508a2903da26440fe8a850e2a375470b80350ebe00ec2b58032807728540428193151230bc37a89b10f4e01b45a78a2903da07ec542871513263924223803a807b15ac34289910bbe1e3c227860508ba1fbc08c85bd042e0e740c4403b9b2a2efc177839907c604e431c86071a8e356c50a819302462c5465f8031095236ac03287830e82155c46e84df16ce389c0c240358d0a000c450899114461e9c4d885df0dea001454f822f0462106401a881908c61de40d285fe806b00d42b58032806b0ad4512844702ae03ac173834d05ca2bec49f87d915962442019c1550b420432016c0090d9e))) (q (q (ReplayFast.packedGroup 6 0x28a4510800b024e048420c400b8006288c5138a29000e001451285df01c21a145108033002628a4513800314461edc5108005144a275c50e8653000e177c00580e1006628540178685024213bc14e8337074a020c0c6802111de0a5406f401380060e940c68016801728a450a800706ca2882003ca290246001a004c00f0be5001e0038a211452086410e8bd0800f000c2ef89d71462288c51487b7000e00242f984c5053900260058a27020228a41ae80071b2e356c303800314462ea4122874109be32fc5df82ef142a264c01183e3010a001451285df01c21a140cb8dab0036098c1e180451c920bec61780b90aae2d9c009804501c2289c1ae8a1513ae21d43db8711010a28844da86530122154418586f7024a0022009cc95012602cc0a08013034e033c03e801d01f5004e6cb8cbf177e0bbc5118ba900460f8c05c855716ce02cc5128a27096638a42ef89d70d0a062c07087b71442385c3ce897f002628941a480348027351c6a788a91b3e36d40a683f70ed204c41f4812f0aea39045898b97172237046e186fd104a092c5d883a70025006e0028a250016000c51185df145203845138dab096638a40038d971ab6181c5d482450e82137c65f8a1513262efc01182ef1442385c00f8005144a002c0018a230bbe28a40708a2706ba36ac2598e29000e365c6ad8607175209143a084df197e2efc1778a151326008c1f187b71c2e18fc4da8091188a09e472487b305f6095c63e8d47185e155c05e8b67074609546a781411152367c6da814d004a0fdc5d8801b00b62c4c18084c6803f32542418b671c921ecc17d8d4704aa30bc0498d4f028222a46cf8db5029a0fdc012801b17622c4c5cb8dc11b86294c12580710025007601481f8802731142e240079452000c4eb85df000e003c14e40079442002c50a8a2907920014512800d072e177c00189d70d0a062c51188750f6e1c44042827f01c2289c1ae801302020ebc49e812508d62a3c08a887700fa2c6c37b8315098a28ec21a8565000e0edc4a980270a1e02a2005c00b144228a410c821d17a1002e51481231452000c51185df143a26d400e8aff13ae28c4005801f098a11245138005144a28543db8109130e28843298711010a1a14093812109de0cfc19b83a50112063434f88bb000600145128a230bbe038450a8a211072098c1e383c3008a00d444781bb0cfe06bc03581f1086a1e6a01aca15144a06e417681f101a61e6a00fc0030bbe275c14e8a28801728a40018a230bbe28744da801d15fe275c5188035098a11245138005144a1edc0848987144209fc0708685024213bc1d280890d3e22ec01b80030bbe1a141d284ef02420d7451187b71442001451289d70ca621d413f871101c220e444781bb048e19fc11d8a3b0e1211a42b288770016007a01bc34913da05e43bd40359b2e2efc1778a151326000c5118ba900460f8c1688cbf16ce2874622827904ae13340598d5b0c0e275c122874109be1edc00e8109130e177c0028a25192621d43888a2901c20e240cf83ab08b6213c3d9869f0a7e351c6a788a91b3e00d437a8050806b28943d98e49188a28544c98bbf1b2e385c5138e2909660bec61785cf04b21bfc0a68dab004b050437e83f71722060a00ec01d1452049c51081210442000c2ef8685074a288c3db8005144a275c50e865310ea09fc070800d107228ec2b2802503f606d409d823b0dee11a400f40258aca287400185df0d0a0e9434f81271442048411089d709de048c0448a230f6e001451286530e2200945e8867f0376223c06d878d0b1a0ecc441401f86261b8a00eca290006275c2ef829c802f048400f801d002e28540b88bd0804300b401083de806707d44a4402d944a15441b3804f066e0baa011c399133600e2003ca210d7222bc076806d0046001a012ca2104360802005c6850006288c37b86e70dda002a011ca2100ba094425a400b94760dcc2b28a7902c61572004ca151442155433e88af00d202fc0bb80c7000f00c43c3844707020d9c1258a38800728a417180031446002434280070df6177c1b588c108921d3404b82dd0fde15942af86f513621e9c14988810a2a202c40b82fb02da0462004ca29001628a45108009043208745e8400b822a285a004c0091442001451280070bbe1a140058a2903ee09fc4188273024e048404587fb041a1a22005cbc1002228a2004c0091452045450b40099446001c001800b113e22844608008801728a4510800b043208745e8400b80161a1451180071102000c37a8a29000a289451089b10bbe09fc34d80230f7e1ef409687ef1782255c42a808b011a066c32f877b1182035c494834b093a11a42b284810afa12d40b183b70356161c223891902d6142c04c80770e42159a011ca23000a28a400180070016008c5128a2111021bd44d8854b11ca145433e8bc108f62154045808d0cbe1dec460892906960094000813c804b1a14510827f00121fbc1b98565090215f405a81630a6a06d411e40238d0a289451085df04fe2b3c1cb821b09f6003c0be88c100120dcc2b2853d068a25640da850f0475002e5118007000628a40fd88c1005a1fec1b9800b113e0022005ca29001600145128a23000e23040fd802d0ff60dcc24e82650006008c012854a805b288c0028a251452000c0058007004600b40fd8a851442) (ReplayFast.packedGroup 4 0x1a141d2869f0011001e00880070fde1b4c0614011802600040028a2505f6285c00584891446000c51485df02f6214450e802b0d0a285404288750f46048c27783a501121a7c0088991136a28bc0068a3b0aca077408c803f04a618a42df82170c360624034878d0086139200bc9d700fd004e51180011452289c0028a2505f6285c1e48a15143a000c15485df00161a14244835d10ea1e8c1a08123024213bc1d283ed04c21c24044869f0022004c0148135144a289c154835d09fa1bdc102830706ee01542a84013942a021405b8a628023285c00a89230739002e00189d68013001451282fb14aa000c50b80010e2224fc514892914461a1443a87a309de04d400a84fd0dee08140018a23000221d43d181a701822162003c18d031e19ea000c001142e04545144001800228a434285df0006275c00840019452048c00180011446275c2ef8a2914620a743db89d7098a0022000ca29024628a4003800b144200145128685142a000c51185df01c20d8c0178a27024a275c0c5854315ce073408a8a31022e13140008bd10102004c00c802c8003289c0808001039e0d3c18585650aa2051c08c40138006275c2ef8685144628545138363024a150c0028a2501c207340c581d10102019c14d829101fa0c5452783a906160324105828c8017)) (q (ReplayFast.packedGroup 3 0x28a4513835d0552001c0808a150326000417d8a1700561a140018a2310ea2a3c23583af0e221bdc4eb8991001a1b841bc8a3b0fde159408c800b136a2ab43088882801701040a3855080131ebc00b89d71322069c30189ad0206033c37b8315086a00044c88101142a064c5148005144a0bec50b802b0d0a02141548003144621d43888097001200c401487870aa21e441bd80410ad61232004ca170d0a0d7451187a3024a02ec274826104c6127c43b8014800f00040018a23143a005c0018711000221445118a1d080e001451282fb142e1a142ef8a1514aa002c003800105f6285c00180131452177c0058489143a) (ReplayFast.packedGroup 2 0x1436284c0018a1f00022862001ca19024628a2000c001000a000c1be40058006288c00087a3000a001c0018a2300020014004800313ad00260bd800e800f275c0e24005945200145128a2705520d7450a8003144600043d185df000e04040048005144a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000000a000000040001000000000000000084000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000000a000000040001000000000000000084000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000000a000000040001000000000000000084000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 86, 91, 156, 174, 205, 207, 234, 243] 0x804000000a000000040001000000000000000084000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
