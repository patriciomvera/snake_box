import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf61d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd55a3246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba15426845)) (.fork (leaf 0x17627c4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb5d64234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x139842)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x106a0b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11361f26a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf23e2)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc658523e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f65727a)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4e01c)) (.fork (leaf 0x11218d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf5de4258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11d88a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b846)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11862926c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xcdd94242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f84e)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a2744688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc037e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x115623444)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13365f27c)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0x105163) (leaf 0x110619430)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13c8c8)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea5cd252)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x10616f) (leaf 0x13866927e)) (leaf 0x1f63b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124818)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x109e0c416)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb7d68236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e434859) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x114621440)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xc7d8830e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13165b27a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x108175) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5b036)) (.fork (leaf 0x19e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12964b276)) (leaf 0x1da39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11a62d26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x122814)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13766727e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21d439855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12266)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xbcd722e2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125e44274)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe5dc4250)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c678c7)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1308b0)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xcbd9031e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13466127c)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11161b434)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12d653278)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12a8a4)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11a804)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11e635270)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xea1942a845)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b414)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb6d66234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac578ab)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x113e2043e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc758723e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13065927a)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x5702e)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d8aa)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbfd782ee)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128649276)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220430841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728e3)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13783e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e27c4b817) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x136e6627e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1338b6)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2744888d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125643274)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x128820)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1368bc)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xcad8e240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1161ed)) (.fork (leaf 0xee1cc33857) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227c4e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110e1a432)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x73066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f2fc)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12c651278)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeb5cf252)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1388c0)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10a16f) (leaf 0x140850)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10a60d418)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb8d6a236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12363f272)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4768e9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x16625449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x120810)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x6604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a64d276)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x14624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11b62f26e)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x137e6827e)) (leaf 0x1de3b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2844f89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbdd742e6)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x126645274)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5388)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x420740c815)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3945a8a5)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfc5f13e0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13d84a)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1922a444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4d62234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d4d8)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf61d439833) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10960b264)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee5d53a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb6565234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12781e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac568ab)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12fe5827a)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x4f01e)) (.fork (leaf 0x11518d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xbf57723a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13b8c6)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x118e2a26c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe3fa)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xce595242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13666527e)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x124e42274)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61cc3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13683c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19222424809)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xffdf83ee)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xca58d240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x2bd))) (.fork (.fork (leaf 0x107163) (leaf 0x110e1a268)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x72064)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfadee25c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc357f23c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12be50278)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xeadce252)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb255d2b8)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x138840)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1386694d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee19c2b847)) (.fork (leaf 0x1422744681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10a60d264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x110a1f)) (.fork (leaf 0x13a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf05d9256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x114e2226a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x109159) (leaf 0xfedf63ea)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13e84c)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10a175) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5d03a)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf85e925a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc157b2f4)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1b22644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1376674cc)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12422)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x85)) (.fork (leaf 0x19a2744680d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xbd5732e4)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125e44486)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5250)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2744a815) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1346614c0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da394568a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12de54278)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x112a23)) (.fork (leaf 0x19226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4561234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11ee36270)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10760740c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d280)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc31833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c27847)) (.fork (leaf 0x1422744a88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x109e0c264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19626c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12b826)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11b806)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43a839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11462126a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0x16228448889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xc758730c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130e5a27a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x103175) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x5a034)) (.fork (leaf 0x15e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf75e725a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xc05792f0)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128e4a276)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1378be)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xcf597242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e664ca)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10c611266)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643484)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1288a0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133e604be)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822844f89d) (leaf 0x63e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b268)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xc3d802fe)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12a824)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb355f2bc)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11de34270)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x1408d0)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd85a9248)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba16c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15a2744688b) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13a844)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11562326a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xff5f73ec)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x132e5e27c)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x110619268)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11e88c)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13c848)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe9dcc252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb155b2b4)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11be3026e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd159b244)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x137e684ce)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xea1cc32855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x87)) (.fork (leaf 0x10f18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11d80a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x126e46274)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x117e2844e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd3f8)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de39c578a7)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13583a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf225c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11f88e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe38270)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x20230440841)) (.fork (leaf 0x1762744d81b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd4da2246)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13ae6e280)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c455415582aa2292272c6f50dee230a26dc50f126e1432268c68b1169133e34086e4899b2ca40c18b2a89971b9c4ae86e489930e0c4858384898f190c30f44c5904a163442284c38d46202a260c40f116d12fe33186ce840f081c100833280e701cc26e88ae897b03d41be44bb914a15b42db44a585560a9c1b2414f829e229224ec5ff090d125637489590dd9121e37c86f306cd1216358883d0dc9120e28988a089030c8423fc437081511f639d873f06cd11ee28b88a088f322942df893f0b7511de4548439010205d223ac439081511ce385870f06c511c617588a0858f22bc38f82c70e4511be12c825f06c911b66938d3687870f0c5c6446b87862e2a234c3c31711119e1e18b8688cb0f0c5c243a187422a82230c3a1153d117e1d08a9c88b70e8454d445987422a6207cc0f91525115e07c8a90889b03e4547444b81f22a32224c0f9151503ee07d8a74888f03ec539444581f629c2221c0fb14dd10be07d8a6c885b002c532442b8796284a214c3cb1421109e1e58a0e884b0f2c5064409876627c21dec3bd13c110061de89de87830f044e943d7878227421d7c9c307ae0ebc4da43fd87ae26c21fdc89b0ce90fe644d849c83cb22740f24047913a011a1fbc2ed1161022e045833287a72e843458ba287872e040008b828297052c45243bb8f2a1e5c1b1404f915a08b40278234877327a44f583b189b6229a041c4e5010622a207dca6906e229aa07cca87151203de07b85710ae622a407d88b481ef229407b80f9115215d445a43a394ee23b453c43a1952a0dd454b439f89fe22aa1ceca5714aa28b44748a2e8017002c5218a5280170fdc1d083cb142a0f1c50383c313ee0ef44f383bb073e0e8c1d883b9073a002c69a8d3312ed002e0058984873b0e744c943b9877226721d8c3b113550e8e1d189ba873f0e7c4e543bb877627621d0c3cb078e0ecc1de83c1145228ac50c8a13140628144fd89f313c2274c1e983af074226cc4da89af1346068c4d043d393860f4c4df43f787960f1c1d98a3f148228b451783f1144a284c50289f113d223844f543f1945e28b450b88e714310f5e1eb899f06d226821ebc3a113450f4e29188a2879728241b98a0a878f0ecc1e189f487670f1c1e583b3075e0e844e289c7137e26cc4da89af134606844d043cb878227521e3c3bd13c50f0e1e183c10776275a1e1c3bd13c90f064e68003139d0ef64ed836f13b90eee1cf83b313910e7e1d1839f13710e8e1d883a313510ec61dc83b113350ee61dc83bb1a6634c44ba43bb8016260a1dcc39d13210ece1cf83af136d0e7e1d1839f134d0e8e1d883a313310ec61d883b31a6234bc4b943b3801626021d8c39d131d0ebe1cf83a113490e7e1d1839f132d0e8e1d183af1a5e34b44b843af801625fa1d1c39d13190e861cf899507420e8c6958d2912d90e8e005897a87430e744c4439f873e0e846968d2b12dd0e86005897c873f262c1cec89d130d002e44c897880130024494800a87330024493800a872f0024492800a86f30024491800a86ef002448c800a800f002447f800a800b0014469800686eb0014468800686e70014467800680070014466800680030004465800286e30004464800286df0004463800286d30004462800286cf227c44d88be86cb227444c88bc86c7226c44f88ba8667226444e88b886632254005432f9122002a186c88f00150c2e43e800a861321440054303909e002a17fc84d00150bde34f800685bf1a7400342cb8d36001a164c699000d0b1e34b800685871a5400342bf8d26001a13ec691000d09ee347800684ef1a3400342738cb6000a12bc657000508a632a8002844b194c00141ff8b12001a0fec587000d07ee2c2800683f315fc00341f78afa001a0fac57b000d07ce2ac800283e3155c00141ef89de001a0f6c4ed000d07ae275800683a3139c00341cf8996001a0e6c4c9000d071e2638006836b131400341b18982001a0d7c4bf000d06b625e8006835712ec00341a9890e000a0d3c4850005069624180028347120400141a188fe000a0c8c00708fa00120c7c00708f600120b3c00708f200120b2c00708ee00120b1c00708ea00120abc00708e600120a4c00308e2000209fc00308de000209ac00308da0002091c00308d60002090c00308d2000208ec00308ce000208dc00908ca002a08cc45f0011042622d8008820f112c0044105888e0022081c445001104061fc800881ff0c3400440fd86160022072c3090011038e0fe800481af07ec00240d583f20012069c1f7000903460f98004819f07c400240b183de0012056c1eb000902a60d88000814706a400440a1834e002204fc1090009027608280048127040c002409181fe0012047c0fd0009023606b800081170354000408981260012043c09100090216047800480cf0234002406581160012031c08900090186043800480bf0214002405b80ce000202cc0650001015e031800080ab0184000405380be0002028c0570009013e02a8004809b014c002404b80a20012015c04f000900a60268004804f00ac0004025804e0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x228214fc29d12160a7a288c8a10a2224cc23d410b86ea0e44075815901be042a207c40f116d13a627488aa8b7716ec452440b881622da209c413116d0df61be88b48b7b16f4452427f84fe22ba32ec0010cb91a7e3e488b48d3b1f0c45a4397872e220234dc7c111691a663e388b488bb0e6422e42dd85ba22c216dc2db11611a5e16c88b08a1f143c45046958a222282279c37309e51a4e39288ae8d231c84457457781ee227c2bb41b3800206ca347c723115d03661b880d885030a044574283850622ba143c287115d0c3e1bb830e850b0a14457468d86de01a205dc0bb11411a2e05988a08c3f02d445040b981722282116c22d115900b61b4802c82a305444524531845622b21bfc37f11690e1e1c388b4870b0e1445a4383870622d20a6c14d11490176001805c82f305e4454417b82f622a20bbc177115105f60be88a8846b08d44564233846622b2117c22f115914be1cc88928013002444b440d881a22da296c52d114514ae29888a28a4f149c45144638a5e228a222c52b1145109e30f88aa873700242314395872a0e6c46043c1888a109c52f8a61073a1a2c2138a5f073a295452b8a610a7629145248a330782285c1cf8a188d1722845218a4914660f04343ca171432026604c88b0884f290c21346759142189426c84828b8b2b5c2e28ad88ce71294144431b86360cca338c83f0cd3203c4af88068c7f18fc4e04427884e2932210c42119f519862108cf887730ee44f6462d8c5a27f232dc20b041e21144034489900e202c2af86bd091119661f283d91181195e66e884119bd19565fa826117ed194e59485f9165519466228741188d0346456822d01a208ba327c5d302da0d9c326c00506c919265b383cb16c9191659b8b3916522cac58e88fd1629167e5fa86fb17ed16663a688c287ff0ffc14c42d591620b5447282dc846308c4456459581ea0e122c7c8ad046a235c118451b915210ec03f8174897312e44514505903e156a0a9c1531149137616c890f05a911fe422842d8b12201a214c47f116d02de26c84dd114202ec46b80b6881310ec0ba43e387c604441df43f18b1e16541b143cb9156192445143c7914a15bc2ba43b38b4616941b14381870222d21d1c3e90b710e861b4848884cb167c2cc836281f722b4351881d0dad023604680a9066503e615482a51181026e5fa826517ed002e1d18645074203e41de8a8501f610a4204800b07660f1c1e58a6514ce0fc42168a19142e295c52a89e913d6026c28288a0885b27c4502842d1432295c4fd851b114510b65098a011422289c51d8a43149d10262048a21085a0e7451b4429885a0e742148a3b14a2002c53346458b4e2aba1d1cac1157e19141d18ab08c8b0ef4540845708c2111e2d38aac877b111c322842714a20ef42148a3c8c8b298c2138a431499109e1de8a39146e0fc41e0c3af14390ef61d7840914450ebe21386450c9a0ef41e0863f075d19361dc89ee8c8b18b44ff463f914626f425c89be8c7b2dcc0038b748c732ebc0028bb08c6b2ef431a8bbd177e083c4584635915a1a9c5df4631914631dc3ba8c7889db33541e88cd6884313b467b842119e913b627688b68c5f345c1cc8d188857347c0048d2088531024513842b0c5a0f1c5014409885218bc1dc84088c5f18b450043b993d2229c4f583b900e622822d3caa31156169c55243d397460f4c45a81e3174105d60ba88a88c5b27e404189fa8aa7295452b85530a9a0d9a314cbef180630145fa8bf717d224545f04617891e143a306c3670c130dcc1b24601800208240dd81b28ab7203c4b0880885db228417682e50ab6120a1d2ccbd074a32fa2ffc4f5091e12222fec6a3103a2032137c26f0df622b20e7c8a50b7607dc0e783668bf717a430084e48be71c7445745ed8be6229a0fbc8a50aea07dc2dd45e98c0a182424345dd84e209a41b245d7915205f40ba807f06ca06140c088c08ba322b401c8271045d173603f83648b932ca4595860d114d171e6228c47055a1d54457417f82fe22a22e1c809128a20422e0c411116d16fe14c80b1053916e60f0837c8b6f1e1c3c483628b6b1a8c45882eb115916c6451852b03a216b629a83668b1b22b411a804f06be0d6406b809306c9145628a88a08b131ab43578362865b0e3c1c8836486570cb419583328b0f22bc39189550e490746451852b03a2149a2c2c71f115d160e20f83170829160665e87d3197d15fe3a8875706cd15f63a8874d0eae0d9c2bdc5cd11850f461e88827115915d62db88a48ae70e4406f835c8ae322d40ec838f0ad70e1c4788380831b2ca40c68b2a8ad333f421f8cfe89db33d467b84ed10be22ba2b2c8ef02a1157e3c8878f06c5156e26a88ae8ab32b7457845578e4e22ba2aac689108e132a294c3130a510ea61d488c08a9f1c242a7437999ca0de467342ad988a0ab46234551997a32fc3ec87db06cd153e29c877c8a97163440640838106228a2a4cc17185913c62c688450d4613c22a2cc8306ee321229ecd010a79150e18b840c8a7f22d434182250a2d079e1f981e689d713ac685453d89d63422285c50b115d14a620f84128a2f1f1445a4513883e103a286c2d71161142e1418905050913fe422880a89e320344b5880a89df32f41c98cbe89db33d42118cf689d734141cb8d0689d3253c30f44db89b62282273c4551016) (ReplayFast.packedGroup 6 0x1f7e3ef88b48fc722c434b89110a191f865838b1c895f1f844ab84af108a1baa3f0c4af108a1ba22aac4b70aa91f7e1c583db07091f7629589350889145624b85350a2914b6451853309be14b23e9c3c507c51f46457866d10d61612211c86f084622ba238c8a10a66134c24142ed88e20bac29982ec8f9f102c21c88a88f9b025404b83328f9720e440a881082f705e4477817a8f93025404b87828f8f05c40b786fe8f8b1ed40a9430b902e2042153c30b118504be09488eb025d033645781c3054e0a1a065c0cd019623023e1c49107411e662cd859706c5045608a83328f27020c29341cf8dca1ba413d81ce8927124c1d043298f3222dc194879311691f062ce8845100d1ef6117890304651eee03f81788f73228426a8533090515961b384870cfe1bba1d8c7cf0fa20d9a18dc3b1114105fe454817d11c605fa0a7c8a50aca053a18cc31906351ed60ce819f11811ece0dc81b2806300c404b810f00591ec60ef81b28a5314a445b47af81be04b23d6c8b70872102c3d5c17102de0cca3d2c8ad00661dea3d0c1bd03651e760ac815d09491e2e0dd833301ba0c7c0b780ef81de03623c1c327064a0cca3c0c12511ea049a3bec15902ba0d923bdc8ad038a0f3c11647798b2620942ad456b8ad622d23bbc8a901d2061c0bc475b8072057409545058b26141217cc2f90ec222ba37fc21704320cca37ac78b0cdf1a0432e41c9839219bc456444d98a2314c1568c391836309205dc8a10176237c30f44258cee1c3c59a86d307862d1c21286350e3e2c842268bd70daa1c9459b863d18021b642a48b4b1826309c221845b17b22fb46018c1518521cbc61f873918a21cec631874708d218c464b84eb194a115c65a842b198614f42e3866088cf324c63784668dc3312462e46dd984230ea36dcc2118691b665fd8c0e8daf0f4c5f246d597a22f9231ecbd117d5113631e844c8c6b18f431a46d3965e2d0a368cb2f16911b3e2a78b188cef2c0c58c464f96062c7a276c4ed15e110be2178ace8c7f2ad45674633885e2b22317cab5159118b630686f51895183623286e1186d119623286dd1845119622586db1821112e20086d917f910061e986d717cd0f4e1e98401089611945cb43d387a62f4a200c60d08021b545ad460d8b4e1b4c5a245a78af21b4459845798a9e1b3c58d454f8a9e18fc582454f89da18bc57944ed88b2169c56f4459885e1164565442f884210bc55b43778eb60ddc2a744a384e21c0438382690c1911262e581690c9d0e6631983990eba20c4434889288831ddc25143f390f619da183c88b0af107a618381e880930fcc0244077888201da1d7c3af0dfd0f5e1d78a4907ae18b452e4421875e11242768a4a86f30de421046f786f21bda318c6310ded1dd665d8cc88eab32e4664474d9976331a3a3ccb9198d1d1664c8caa8e773264654473998ce11aa39bcc4318ad1cd66208c568e5f310c62a472b98823152394cc17185d1c9e60c8c2c8e4b2fc4603472397e6301a390cbf318111c7e22f8bdc87872d3c1e1471d96a20f0a389cb2716751c3e5928b3a8e1b2c9c59e470995f22c3a382cafb1621002e0058aea8e07002c57446ff949211221d7c6ff075e287a37fca1b146910ae687842a88c3343421544579a1e344a223cd0d1a250ef61de8ad287fb0ef4568400b877a002c56a43c187fa2ae21dec6ff088e118422b83c1077a2a0a37fc3fd15791bf61fe8aba8857344421544eb9a0613aa210ccf308411bde67884208cc333bc330437999a60de2318ccd106f1171e66685c688d731d4235446998e611a22a2cc710a8a18c463e45458a8a322237acc330dc3307c36ecc0d0db72fe436ccbe30daf0f4c5e7445f973e117a22dcb9d08b511365cd844c8c732e642264635972a112a1e9c4650c6a18e45c983d3174918e631c8bb28c6b18d45e043c396c60f0a221cb61088510965af84248c932d74212463d96b21002232c6d508ca18f45ab864916d118f631e8b768dab2d04369cb2d0da32c5c367cb010c7f2bbc317cadb0b4f2b1c22cc42f1565112652d83d6885f18b42d38459089229ec52c842e8b4f169c553462d948e13b650d8a30877326bc1dc446d935a0ee2215c46d085618bc68e442b88563492236c46d09da18bc68d44ed8856348a1bcc37919c613b466d437986f233aa2e3c5c719c213b466c45c786f233a2235c46b0c623202235c545191911a6234863118fd11a62a28c8a88cf119c3188c7a88cf1514643445f88be119c1e98bac88cf18e45dd445f8c6a2f2222dc45b08be0f4c5d5445f8c722ee222dc635178d1136226845b07a62ea222dc639176d113631a8bc48897112c22683d3174d113631c8bb4889718d45e143c38786112c3248b70889718f45bf444388d6110c3248b6e888718f45be442588d210943248b6c884b18f45bd440188ce10043248b6a880318f45bc43fd87fa117c1e08a7f08990ff62d38aaa87af0f5c22d844b088629f21ebc5a715510ee6212862d077210041eb83fd0c7d08ae63683f718d502d63ba88a2816722b4450803b016a02cc11588dd0bb915ee39e87390af611f22bec7550af916666228c470b8e1662261c8250985144e28988b68bff0da42ff406986de020403446cd86de01bc03446c18ede228a273c45309cd120624088b68d63172c0b48a5714aa150429d864f0186))) (q (ReplayFast.packedGroup 6 0x24a4460493788b213b42ac81611585234e626854591a6317c2a2417b82f622a2499c01f003a030c45088b311451fd63fa8468926313bc2a888b4925709445f0492997ea09bc5fb49278b6e199c32e492597ee2fd413689238b3e22b248acbf5122a2fda370c6e108cd2466651889c88ab115445849178b461e4440344858d460f4440844238d1212121c8c423114d03b645a839101da216a488c83f04ca201a353c9490bd9083e10786a7115903061c580c1018e0cb2486c0d506c9242e4548b130ca62c74599490998c6198423485c70fd713ec3f543859986171a1bec1c10ef906360c684cd11810bd61be80cf070908060dc820105e9191659c864516262c722c1c4390b05123e19187b08753123c1d043a5997a32fc1d283a892032ca44658b2a91cf22b41188901045d0e4e1c983ab116a0d943ec88e6920f31446618c63196a11a4482c4fb194920ae313882b0a5d240e45a83e106f923fe45a83e10709237e14e890705350a06457828711be0a0234ec8b50d3e24fc34e431b8c4a1364287407380e60c6a476c003056a0d92474c0f106f9239e001836691cb1a1432e4813904a204a471c0e102550d8606f839106c121ee5f08bff1802167c5e686d490e71a2c033861e82d32b5c56c816902da0d922d6c5330b590246093809102511f9e25b84448d9b038c1b2468781021b322a1c8b7083e150a249ca43073911b628185910966124a210c37506cd0b0e45782c30d210f062368872807b195c450868715860f0456688a5007a28bc5708ae315ae2b6431786b1084108ae236822b0fce301460a8bff10f5238632b8ac5114a2ac40b083c1159a2b823f6c46d04561f9c3f647e588da1f9239cc22b0e71119e3f3822b08cd151611585448dfb195c37e463585f218d21e9c65705f20ee41e98bea8c730be431c45a78cae0ee42d38b4888b70be422d471f85f21c7a1fec65707f9237632b83c0885f0ee432b842e877b195c1de446587720be432b84651869100632b82f90772100236bc3b90cae0be436b46cf8cae0ee436745798cae0ee42bc460d87720be432b860c88970ee432b82f90896303a319c3b90cae18ca46bc3b90cae169c5a144ed8cae0ee427644598cae0ee422c439d8cae0ee41ce44258fce0be4236822b0849153e32b83b90a9e2c7a384c00b0e111c1600587048c6311b4318437988da0de237bc46d0ded171e23685c68e8b1f9c3a2473b8fce1cea234c22b08d111ae1158c6908d5234e3f38c9489f71f9c64b41cb89f613f41b141c98392072c45748d181e60362467c0f502f923363228afd160d16c64518165095616c2465c60b0c0e0d9a464c1e1053113463b1852e83c7078c26848c78d062102462c69112a21a3a45fcbf509462fda45ec4b7108e1b92039c073114d22ee104820d06650b6645882e705b122e644387c089bb137445848b394ae14ec52a44f9942e286434384f911410ebe4578c1d055a0eba44fc25b04ba230244ec46d196e21bc3ba86f70b8e226e27586610a7a223244bc893112b0ecc40348938d421a941b1489188aa22dc44388aa904f1a8c40648239162082c17582d68e072074408400b8cae1c0c00581611585002e1fe800a8fcf323c1948c908caf29dc0708a7888db195c45a8cdf0fce1da21dcc823077200f4450849b08d9208e456846d007e0ee217cc823115e209a115cc6d18d6223c11582f91159223e03e88a0911b3454215488b8b8a2ac21efc8b503c20f7c1be43a3874622d23d7c8b7086a14a21f5c3eb07c2202a285c1590f5d033628580cd06c9222637581f7090d22061f583e110210afe15f86988fe3078418082a0814f029c052827e8a2b1fc445841a38346068429343bf8a6e14e446142cb8a2a2282161c9330aad010616582c30d2100be4528845096e09940e7402d805e0104016414787c20efa0a2c147028a0e123fbc301108a1fda3b4c84511491d9642284b70dc90bd60ee81b280fb01f43b482f5115901f63b288ae80d701f403542bf857e1a6a43fc8b1042621f618082d490f7304c3f6cc2b187a1fb2131c26306c921de21b841480f701ec035428d851a0a2c2b54873996e1dd43f2886f998633142778cad1961197e32f865c899309c429843d7916a03ac1c884c8875f309461c8c4c873b0ebc1ce83d690db0d241c2486580e21df201ec46d007a0ee2430cbd517d1142e45780710556142a0b0cad702c22b6215ccc450572311a42fc3650efa00d409744af8fe61be425745bd8876078414c89170545159e1b4833283fb22942b3869903fa16f242dc8b5070224241c24855994232c2429c44708c1214657f8b06909f1e54420457f988a15fc62341eb8aae07ac2c2484d83be0df2420c6630cb920c61f588a4886322d4218838d070120be10a821106651ba637489570dd520b625686e889e32094278482995ae172c56c4827971e072c5c842f998d60be46364823971e07245c8438b871a0e2a40dcb290c0e2caa3fcc0b5092a12b445147ed8e6e113439c8c630e7611a43f647f7816a1ba425b88a28187295c52a80c301920d92346cc3d18a101ae035868c8feb31446314045808a00c23f9c48706ce19f437747f185ce14323f7c8191046230a3f6c747192e1f943f5cca5196a330a3f4c689107a1bba3f3ccdd07d6337a3f2c6310b8e13ac33084470a7a11821c5c38b1181) (q (ReplayFast.packedGroup 6 0x49a1cdc81d0f0a2022071c0e3013e0d92182c46f0f79039e182839a81b7039c06d80d88c3722b41e785308c1f24545f045698ad2183c45a8cfd10f233fa2b4c5691151183e67e843d19fd17e615f8af70e09179e59186448b43120c496847a8a8717e40c588a8898f168408988a485bf12440d281a1115a1c341e7823081df037407742bf92d62bb213ec8a9162a2c844664277916e107c2064265916e10e42e04257916e114c2a141f1824212d44d441a983e2048c4a788b7137622c445a827708a61154455891104ca06a412b894b114d09de4a788b7132610e44b585c084af22ac4df842683e3253c45b85e71162264c4b5843903e2243c30782d30b8107c6458894f116e264c21c82df115609dc2f384c7137609f44b588b503e222c44a788b7132610e44b5845308160c5a0f8c83f0b3a0afc0f883630b82224440382570aae0fdc16d88a30132190c30d84268b8322dc2e0840a80a301441b249ad989a26124a7c8ab0bca229a30dc94b114d131e45884c70c1e0b942f388b7114e1794455460f91620b7c45a8697135a0b6c107883f1122201c2ce88aa85bf0b7c45144c7932625ac4558099098e183c4a786150c3622dc274841f0821131e4558099114e252c2ce84c6937f190c45144c7898e228a4dec03904be239a16fc4b705bd26ee4dd88a68047071449e8023045926ee2f188aa9373241465a49b7916e10e4289454b904a152a08bc59d0ce1045608b8114936b1b4c31a49b3838a107c1af49b1807e143a4d7c4a505111eee21c87ba8d3b268c0b48933126d0bde5948187165509f613e82f70d390b7e45a80b50602211c33f869d05be1b9a4d6c8b105b6244c34b49ab9266030c3be80df025526a62c486e8934f268c4518a43116611624d2c4931347285c04c8a1885932c2458e836a84ef09dc164869c92d725ac4554411887210424d0c83117d9267e457875f09b217ca4cec41f062e150c47d841292133144484499b8d521aac1b145e78bce229a4ccc333132f020414c45e7932622d421c88ad115617942f3859d132e19c422a87150b8324742e04997862e22ac38a8453116126562f085e306c5264e45a88a90ade20fc15f495b9162114c4af48e9916a1e0c0f088e88d33145c4ad86988c970b8432549918bca22aa4c7cbf50bba2fda4c6cc030c522fd45fb897917aa1c04480898b8c722ccc5a3498997ea261e2108bf6813b02741b249858a8a32824c1c8a1115a0bcc01d81c5012202ca4c0c249048608c2465c63d0e25219606e83588e3b09fc04282868c731d1431c46358e8a18d2221c74508851b5e3a2871c87871d141e144018e8a10022fbc7450dad112e3a2844a884b1d1421245f5883e0c4c1af45eb8bd6229a0bfc5f7119617d40bf45f786ce232c2fb817e83a7074c0d9441d853a0a6c05a81e30ddd06fe1438283037e219220cc419083a057a05dc8a1006a02ea02cc05900b605d23f5c0f507110196150806505311c9e5ea8bef0c521c8460a872718521cac61e893b18a21d1c4a987eb0fc904d60a48135114a12dc47e488d984a30fc39b893b0e8e18c4275888d0a7a19842e38cc3196a24144a98c51089a19446184851966e191432988508f131e24282497f9196229a2eccad70bb22b624bec81b114d25ee45284b70c8607da4bccbf50e0e2fda1b5cb3515fa19da131ccad06d632ba04dcbf517ee026c131409381260d7a270c4e10a4d240e45a80f5120525de31b883d12d925d645a83e912d91d165aa819716a50ef63a283bd11f22b321dec3bd15c923e656b8ad9158a23e45614973997a0e4c65f46378c6e25c641e88b492df13f43e145478bca229a2a0c4530a290a162a0854706cd02c634084b306c502b605680b10509034e07180d3050925b645a8437097925ae2f388a692cb1404281836282bf057c0ad88c0928720444a18806874722d41d183e903c2246e48d837e92c322b417281c5009d00ae01580510299257e45883010bfd2576558863f15c22b8c0b08ac30c5d24fe3478899124f0fdc45645ff9162080c2ff48fd914a09942ba43c7914a12dc1e348c7989a313c3288c310db51c361d087c30e190fc609183f08c970ba446045ff85ca0b721e3c8a50c960f1a1f8c3f10bfd1c4e5ff865510f51c3601f88ac86631c4c3868b2916562c8458a88fd16250a9e19882a689d313a421387c588aa22da39dc5010a060eea27cc8a3148613e41ce473989661ba2154c8a505520a943ce87c489f71ce427d446b88d613ea324c46b0e7518e6324863887fb0ff45724745877a2b9a27dc4fb0e89117e27d8ca688b7116c17c845f17bd212e22d8bda9063116c5ec446998ca11a231bc84b1061065e4538637032e228209fc13f124d07f60fe88b4918b04fc49f45b182c616c2350c6a1118d213e458830104060b6a3fcc6a9109d1f3e18087f88e2b179445b85e70bb61f3a37ac7150de9165645a84370b290806192820088431c042ee870708410e4e1d68392913323144574315862a077c30047bd8f7a22b203ac073113201d21fdc1c907f518fe37e863e92b304044604957865606ca4aac3211169254e631846892a312dc2ba49498f420cca49fc1230e161a14493402f914a1d94340802e8a5f21a4297493d863a0c7c19946a78d4e229a1cfc48b0741026604c839f114124ee39c873a9273160445a4929924a) (ReplayFast.packedGroup 6 0x1c4a523c8a70bc616224f6c8a7116a1dfc2f184a6920f22b41018243130208cc01f88a307ee136a115c8ad1862316c3f689c1119618d43698b291656206c0c388bf120e08ac60d8be912be2f820c5cb29165624040c581870c99160665a889d0eea328464e858113d9290645385db1155015e02b868a942b254c482889c901f203c50a896693c3056c4f04a3f88be32d23ebccbd197e1f5c17f88c2947b13dc45149ad927a09da414c62d184a113465e8cbf1872254c1d687db120a172c4d6889c8d4f065c353435786ba24741ab42bf945a2ac44148559000a0afa2a9cab1119628f431a8167031e1b4c2a984670ced28f64568ab111962ffc31a8bf517ee1b4c21086771266119a48ccbf517ee25e448c4a3b8d0622f2465cbcd119622b24e3c9c70a1d0e4e3ed8392941f2ac44528ac502c2283a43dc9c1122a21ea51ccbe9142d28de3be815f05f6019251ac77d025d28ce2db8a06946331146238a2b85620adc4604a2981f20a82513c0c5018128962ac84670d622b5a511c8b105d61f2416b4a219696110a50fc8ad0076273a50ecae1137508e611c822c92cf202c4b38806943722ec3d84829945a2284558855908ce20a42a94a198b96234a509c20f1425285e5ff89c086eb0dd41424239847214c250ac20f07a2284e4e788b09423090c124858e94132ccc5044a0f8c5e1562506c0311161282e04a806a90fb21f4458420f841e22c2504cbe9168e18e45ea4a07901a251c40849e58d462792502c5330a6a15444f74a0393ce32fa4c3c9c1131e2ffa10ecbf5117e087410f8159025515a65f687210a922f344568c3117aa15a45f482b9130e08aa483cc31117e172c601872b136224ec6148747187a241a14cc559161107962df829903c60792253c5a3094e0eca500c7a70f4616124ffc64312a127f62ac867693f712942e6408f811e05e24fcc6d30c6a1b544c486d893ef2f5c5f449f597fe270461249f395ae2b640b483730b61241e48387e493df30c461589ee8b9b0a8414e81d50b9927c65a386388d9b0a8403286cc8d9f28b445088a3148622cc36749ef987a1cdc226893b12a61d1c4828cb513db330c4f5c5c7113508ce11988ac91b3076c0d94233846a236411949e987a220424f3c3ab075a0d924f2c77f13ca20f44a3870293cb20f42fe42d785ae22c23a2cc271872231c3a28c4c93c7105c32b815f13c3064c09449df92ca0d8c25983a08bd31e3444385e890271e3c35045e98b26204a2b0c66d103a1582077c16f01dd12762f4849c881b0e44206486390d2218c46149dd92ca27624edc5e306c52766321894b084d00be45188a5005e12dc3b784e093af25940e845618ac21eda4eac6d50db1274e33188e493a31c0449b49cf915a0bac11649cd8bca22da3fbc58909c918364ce88b68a872ca42a18b2a894f162425342f985f2183461886510dc109ee05a87f704f61d9233dc5350a21197e33d865e90271a8c40949cb8cfe1c0437346038c06230a34ec8ad007e1a722e9cac30ba622924e3c1b10905199e2c486668ba718cc2e9466f89ee228a1dac8a7076a0edc38a88aa8ccf199c3c3866e926b199c33747d189b21f42476c93b0e8d222e2a183648ee30ae41b282b5988a0ad462345d38ab2222c23340098ee200222e5cc45188e0ae4476857e894f199c341865c873f129c1cf45b18b96174c1b3452b938e168445644ab8b5a16c425589350a5527262c481cd035a0e7c34186ea8b7712a41cfc3b3073e0d8a017c589005d071e0d681c70b75271e288803f03f100be45284b70ede074401741f98b4207e424145fb8bf60d9a4e2c5f70db1270e1588898934731141588c4692b3124428749378dd624bc37747c389661f0a48cc70106cd223637082f90e8b0ab460d470d896a1c32393c6610a791a76116823101fa256232bc4170836230215fc2bf0d39124e4d184928ad3302c2b487268c5b15a44464467857e268c49b43b98ad2246217ccc0b13460afc3a2846705f20ee432b862d18b90f062b483c0913b15a444e422b981615a411547ed8ad21fb23f2c5690fc91b6660586d887a70afc4d1874507a5169e4d182bf0b4d1ca660587288a93302c2a4442f934610ba232cc0b13460afc3a284648803268c15f84008bef268c15f85f68d9f268c15f86ce8af3268c15f85788c1b302c15f89a30e8a1832225c9a318160afc2254633934618ca46bc9a3057e235a276c9a3057e13b222cc9a308b10e764d1839c884b15a460584248ab30afc2ac454f857e268c2a74709857e1c22005c2bf00162be458844eb8ad213aa29ec5690a7927066058c12937f0afc57b49bb857e2bd24d8cc0b182901f64d488ad00fa08d24d4c75f0936143a3e8c75f0fa117ee33f85fb0ac9264e26c862503f606c428745fb925e1baa0fdc8ad0c4a19d40fd85108a43147c29086e489cb1dbc25986e4893b17ec24e84e491f722dc20988fb0819253e27b85ad0a3123f64528643096223f203ec07d13611a6626c8625115a13dc2d6847b0cea07ee01f81f980fa08b206cc0dd01b107d645a81f90bda07ec0fa869883ff1dbc3b241f983f207fc28b492d857e302c4d184010db2183c225489b8ad21bdc44d4007800e2302481c43b1205073e25b81d1039d244645284b7108a16ea466c6d10c71049e01d812687130cb41c4470581d60e22093c0dd079e)))) (q (q (ReplayFast.packedGroup 6 0x1a7635786938d5a2652347c347081d19fe3d4879b140d19661f488a51146167427b89d88c132ffc38988bf0c6a206c36945bb993a30c46158c3d089a254c4828737127627bc44e8263194207ac2a2841b0e8a278c49286d888bb0e2c22e4577862627322b7c2ff166515a617582368207040c46043e587ca07841ec8a288a9b22945628161125914fe45884a185ca0b6a0b5cad715b205a40b582af0566196224fc3cf05d600ec101857308de08da1b9c8a5096e24dc1b9888884cf099c246c26b06c9117632b81ea85bf156416f8ad886eb295c52a83750185112e22586d914ae29544998bf517ee153421043ad986227bc22a87ec86bf327427789ee86b704a447186a683d70d7c475835a81af0eb40f588ab01ae221c4b5826481af18dc45a80d7115607ac45386a308ba0ca438a445d922e204c2f188968883283c33b44258722107c2c243f3905e21f21f7c1e3126d0f361e6841b05de065422e430d863e0c321d6c8a9114e176c455430d927a20bc018422b8f1e22942b785e311fa157a0f5c8a3075a0ca445a878d116e1dfc1f788a701ae22c418688ab0f1e1e441f980ef08722ac446e83bd0bf226fc57e8b0b167e32746768891195a18dc66586a312ca167c62d81eb1156229c45a83ad0f1e178c1d941eb93ba202c4708821102e26ec58381eb0602236c124824f045628344cc41eb97c2176c58a8b1d12d6178c4a58995136e13044ef84e918360e44363848d0d961af436186470c76124c5e5893703d61664507867f0aa2240421243fb80760fe61e782eb117608da1fac10d066605c423b43f3912222942ce89dd11450fbe45588a70bb622a21d6c8b1112222ac06b88b5114e18dc33485a50d4226521d5c07106c90dce35a86b903d50c3606b88b5114e22843af84d911561894186878f0f22072c287849113290c36455830d114213dc451430d914e22d406b88a111561d7c31284d90a1e12443508994860f157c33442ff8ca62c5216fcab114490b1e65e8cbf0aa20eb41d586088457092446c421f800a0a1206bc8a701ae179445541ef8cfe27420f6cb291656061e0c3888a83d328b44508ab11146290c459846681af290445488ad116a229c31b88b7087222ac45880d700760bac1e7861b143e08e4080820f041a0824046811908aa0b3c1f7891707ea07a40f28081114622ec49e85e303da1e3c1d9896513b22294077c10d01dd07b640387c1098e03bc45241b18efe129c407411b979a19dc1b58b4703d9035e45b8a411152035c22a896b04c9035e45088ab147a2f3455888dd077a17e44df8afd16160cc452089a512ba26ec13e86d70e3e22a445b8439116218dc45a88ad1156035c58a8b07163a06c459f8b4b088620c445388a10c4a13641e7890717c22fb4390898d13621ca462d8c9d19da332c4b584270b82178c2f08119089e1624403880b06521e3c2af89b7098216ec1c884170236243c0f787590ec6228c59f895d13762c1c58e8bcd115a32b445a89d90c76191c4ef8a0f0fae00fc33b836b0c362d1c08081ec83df22dc4588a41115210e431b88b5115a22ac06b8ab111ba0ef44df8afd161628b44d2895d137609f458a8b07163a2f342fc83310dae1c7c0d888a7114218944b58ccb19da327426c8c5b0bc617842c488070f1e157c19489b70b7613041c88b3f1696110c41883cf120e2f845f6898d1362306c61487210e5232b4241868f058e07bc4808551166618b45a389c10c722f545f48a430aa507b631c8bd517d208aa08dc8a10c4a17842f188a9179a2ac446e83bd137e2c2c4d2895d137609f459f8b4b088620c426c88ad079e241c5f085f906621b5c38f8b150a56046c28489df1145046e45084d9115a0f3c312852b179a2cfc51689a512ba26ec5838b1d17da26344d88c1b18521c843948cad116a143c34782c705be1a740f7890102361544599862d168e270431c8bd50ad22fa433b8553141e276452241b1914e259c35786ad1329035e45088ab147a22ac45388b50b4a035c3c7899481af18dc52088ab116222a45e68ab111ba0ef42fc89bf15fa2c2c19889a512ba26ec13e86d70e3e2c542ce8a0f0cee2c1c58e836b169a110c41888ad13da22dc45388a10c4a2cfc5a3863917aa2fbc390862913621ca445285a50b46131c6768ccb148e281c17f890f01ae1d8c45188ad121e327445084d9079e241c5f08be918b632b445a81b1193a2f845f488ad079e228426c8439195a22d4080821f045632f465f87d90faa1f6c1d688330b5a128c41a847b126e11040f183f900061f3c36641b197ea186c5ff803f1382281428840d7993a229c45084d9115a0f3c4838be117d232b445a84830a1e00fc0d8861b07f20404220822b106a32f465f855101ae1f541b981ed10661df418688e30bd90bfe64e8bcd17aa22a4450862509b222b41e7890717c22fa45f787210c5226c43948c5b195a22d417f83f7046604041158cbd197e1f643ed869911450bfe45084d90c4a14ac64e88a9115a143c4c9803f07f208c4116849f0942110417082e905ca0c1c1f98835183615a40b3818f03de15dc49f869310d20fec41982ff0a7d023645b82650f5a05c4046422b98b622b411589ef0232113c4e08bff0e26249431a818d0da515a60808bcd17aa2fa45f787210c5226c439488ad195a22d42a8856913de04644e0818d136a) (q (ReplayFast.packedGroup 6 0x9dc0f884b50e1a103423c81f7045a24fc184857a84632f3455888dd077a17e44df8a2d134a25744dd8b0d06622cfc1e1871f160e179c5a5844310622f845f687210e522294561862f148a0afc4508c5b116a18dc0e58625115a0f3c2ce8cad0ca2332c2138995129a178c3578b1503e20e7c38682c90cee2d1c31c8bd517d20fe44e08c2b0e5e24ec118890f0a6209c43808269058e27cc48087470da618c431a84eb0daa115c2258576846322b465688b5199608b411882e504e2306c163862c8b4f22dc2f288a680fb01f411845778856309c29e8c3f121115be450824300fa26022b6cc3f0fe9128625088b08acf15bc1644559899a22ac2b3888708aa15622b3c8ab114a167445385e30bc211fa2acc96b04c904d645288a3005e190c09a455388be0ee206bc5e301ad00be45288a30c8600ba115c9a512ba26ec5838ac3156218bc4528b1d0c9e2c5415f822b148912ae4518165095504d62b6813489f3169c31c431b86362282266c8ab1152176c453449f8d121fda1fcca2d114222b42a982f70c110eb64568637100e0f3c107822c86e722b432d83cf143d0ac626f84f285432ca459585c90c0505ae4cd89d306c504fe49e88fa827b1564327410795fa235a06bc58901371a240ff403d914e22ac01e89cc80cb1a8c1d989df0d7a0faa01ec13f020e22c445580d7156223741de85f9137e2bf45858331114e18dc6658435062625ac2ed85e50bc6178438a840f11522c54676899b08aa0e4459f83c3007a0fa45f088a309f2167c4ae8c5b13762c1c13e8b1d1696110c22d872500ca3274277851301de306c2a4813d03c6077c1bd89370f9a32bc37c86f30df624045998b470c72212c5f68c0313620eb44e08bff17d22f545e5803b0d761adc1fc809b0b0904f606b88ab020e04fc4588313114e176c454803d0c6e178c2f0899b0e2a115403280ef086a17944b5840f082e144c47888a307d20e442278119027a131c1d988130ae215ac51b84a6827b0fac1af83d10ae215ac2b98a37068a129c087813d0a3611dc1b28333006a00043d8812513be0b3c0c986c70d860a841c582b10aad026e039806880cb07a44b3403d81ae10d445888ab020e04fc18988a70e2a113c22a8afd114618dc2f085e3133622942ce896710160f442b985e512d6144c3348ac3156223741de85f9137e2c2c1988b3f0786103c1c88715023233b42ed8b151152332c4ee81950c8608a43c78c5b145e124c01e8373195e18bc4dd81e1060209f40328a431696127c16f844317960b2422d816b10622d1c2f786391656026a003c9a3000e1662253c341068a04b609688d50255128e47089ba883b0c042de43e592ba26ea1afc80b0cd2204c48b87bf13be1af449b416b956223741de85f9137e2c2c19883c308b607841ec83010fe20194521849f05be2f2c1648831168e18e404d84cd031a0f944e1409b83c20c043f88065093e05ac04d8bcb0ab21c8c5ea86770c521b4c4d886350e520d7c31e8a1686bb30044e041e9903a168c2d2899b146504fe45588a7139a229c06b88ab020e15dc450875f0c4a136421a896b0bca1784289840f0722161433189950396256208dc20310f9041e45388b11156041c44887151156041c44388b701ae0c4a083c8ab114e273445688b11156035c4538637027e15dc1e7811b143e083c0f488ad027e0f3c458811b05d600ec29881010472287c10780d7114e22ac2bb8573062a10d431b859d098e229447888a306ba03bc3e688bb010205c403585dd126e10740f180ff0bb6041a1aecbcd156223741de85f9137e2bf458583311156167447089bb160e179c36b871f114e242c5a68443106222b409f83cf023600ec45882eb04722f845f687211152194c58980d70a62124c50786770da218e45ea862913621ca45f488a507ce131c08085770ae613bc6658c5b167e1b4c304863513821b542dd85df19d907a640388a3114e176c45488ad079e287c106820f05d600ec29882390ae60c5421a863712d6178438a82d3059e04dc07788bb133201ac0f1817f8bba24da09bc8a512f612dc4ee84a304521baa08dc8ad027e229c06b88ab0aee22c418a84ef193a10d45e68ab111ba0ef42fc89bf15fa2c2c19886371996228431289a512ba26ec58385e70dae1c7c0bf835d026e2c5458e896b0bca178c2f0851319da306c59f865916962f8422185891062201c5f68721131a15244d884a707b623c407788a309ee07a4213811b079632bc23b85670abd129e45088a5032a228a1aec8a71156176c454419589ee27620bfcbcd156223741de85f9137e2bf45858331134a25744dd8b070bce1b5c38f88a71156228431284d9115a04fc1e780d70aee13bc64e88b1086a18dc665859d0b4616944528a0f07b60fa447883e70c9e2f8425380ef026e2c5445182c9169a110c4188bed0e4206546768b3f131a26c4394811b195e098c1bd81eb06ba0e4420d841712d6178c4ca871501c216242af86830cbe17b449b817f059e265c45d417f914213dc45681fb0a6a05fc0ce87b50c9609b411944a79156229c2ed88a8832b179445341378bb6229a083c08102e20a6c23b8179026e041c09481950f6904fe45388ab0c6e1a8406b88ab086a16742d288a511e204fc45386ad132904fe2d288a712d617942f189950b6e129c09f81e30aee1a3c1c046a192ce) (ReplayFast.packedGroup 6 0x8c456452b8a5622822acc9ad116d15062ed88aa8a7b277445543f387e622c20d8c1b1116113362ed88aa8237046c4584195832a22aa264c6a3142512d62ed88aa892727644554479907a17a2236c70b1269112e4de88ac8883240c45a442393522282208c7bb115110364ce88b687f3104445b43f78a8222c21f8c11d07e10f16155843b060201fc0f082a283330c4408883c5028d065e0cb8198879b176c45540ef863e03ba1d6c44f07990e7e3e888ae872f168445043738d4a11b2184c7110ff1011e25c804683eb1d141d740e38112038a083c1070c6905ae458887d042a07d209ac55f026a19a2092c55f02d501ae453803d116a01ac4558637024a228c40986890d4613944ca427789ca276a092c8b1024a092413b889110f909de01e88ab116a01ac31b86a30612245c40986890bc60ecc2af827711461dbc4ef84b30d7a1bc2184c6a3122e204c2f1889684ef0ecc4cd880a8457000c06b421f90e218141cb421d94ae295410f80c283eb084404641b185ce1f8a09ac5a30b4a05aa092c8ab1142049427b88a2824b22ac03588b51026229c04dc8a10ebe0c6c248899480d700f4455813500d6026c45888ad116a0f3c01d89cf14221e3445b88a70f220ca431b812501de22ec1b7855f093e228a092c5db115102ce30d88ad04d20f3c43980b30efa037c092409b915a22d403583cf114e22ac45086250f1e1e440e584d9013618dc01e85e3132a127c451409b849215ba035c06b11562734453406b915601ac30e88ad013600ec455806b11620bac30c83ac813722ac450806b09ee228a035c8ad115618dc13b803b1162229c2f185e10b12281c1e889cf041a082403584550bb622a42f2808c80d7026c09a8277007a22ac45888a70bb622a41158b15115a00ec17586370bc617842c48a0707a214c44e7896b116a201c0d883b3193a197c4518637100e131c5e68ab111ba0ef42fc89bf11c226ec586833115fa2c1c2f386d70e3e22c459f8b4b088620c45f08bed0e42229c58e898d13621ca450383d1116a1a2449b870712022ccc5a3863917aa07d4456826d041a040410488a70bca00ec0468119089e0b4c4f1803b0872103c49e806b00d21774057809083eb124c22081f483ef05bc0b888ba83eb201c26388b1115a08241068a0707a222d445385e519da2f843448bcd0ca224dc2f181ef0e0e09c41d98901058e2394369863511961b544e08c2b0e5e023445a8689115a32b43288ccb05a6316c49d87470c6213ac0fb853d0cc2171c6618cb5120a254c6288c3f184a309c60d86d90e361c644c1821d032e07d210ec8bf01be087213bc8ab12d6229c2f285db115209dc22a839e84ef0fdc5e68ab111ba0ef42fc89bf013623844dd8b0d066226945078b090bce1b5c38f88ab114e176c58a82c9169a110c418827717c22fb43908afd0cee00f445a85e519da193c2f18373061232744588ac5026a05846568637100e0ecc59f865f168e263431c89b117aa1ca445188ad121e0f3c5f08c5b0d122f343288ccb0ede24dc21184ad12021b4c31a88cb0daa2704615872f12760fe451688a1184e290c22543f9987e31444a98905196a1dd431884eb03ee14f433085c719860b1c01c84c887ef2f3455888dd077a17e44df809b11c226ec5868331134a283c58485e70dae1c7c45588a70bb622a458a82c9169a110c418827717c22fb43908afd0cee193c2f085e3114200f445a85e512d618dc1b988ad06120f3c64e8ac5026a05840fd89c907ee2fb445385db162a22d42f28ced0bc6228462d88b1179a32b43288ccb07662cfc32f88e5168e2634480863913621b4c5ea87290c6a232c36a89c118561cbc49d83f91142229c31284d915fa28b445a8689179a22b46128c271836112c38c8a4503ea1a621fccc3f18a2254c4828cb50eea18c427581f70a7a19842e38cc30aa214cc45143f7900e1154132439f887217021b9c8ab0d5e1ab44ca88a68613229c13b88ab007a22d431b8309118a178c2f08995093e228a184c8ab0d5e1ab44ca42f9821e043419942bf91ae18d213bc8ab114e22b4450824909b218942b783ce80fb01f4450423185f20ee206bca031979026e453809b115608ac01e88b50bc2035c451422b915a00ec31b89810492090c1e882330b6a281a04dc03d045622ac45886370b3a203411888b50136228a118c3d1115a080c4c08243007e08cc1fb88a7114219bc18d422b8d5a1abc4558995114d07de4298d15112210aa0f8c17500c605f209ac8ab116a22942ce81f103ee229445a803d045604d4107809b114507de45b88870f1a0dcc4584135826a026445681f103ee22c4175845505ad04d645588b5007a18dc09a822b915a07c40fb88b108aa080c43e41f783e222ac45a81f704561e443c78965114508ae452859d115a00ec1d682eb116107de45a88ab007a18dc09a88ad079e07c401d823905d622c20f8c8ab0b4e2ac446e83bd137e26944ae89bb161a22945e688ad115622d401e8637099a2cfc2ac877f0f1a1e443c78c9d19da229c57e8b070456179c5a58443106207c445688b50ab222ac45388a10f221e3c0e588b10406228431284d9115a0f3c2b741f197c2035c4588bed131a26c4118845503e20834104808c83e322943c888a10f1e072c45688a70ffe1154442888309b20f3c3c683290b3a25ac2f18615132a))) (q (ReplayFast.packedGroup 6 0x4042cf8be101622f2c59f8ab111ba0ef4005806b01ca046457e8b0b066213ac3928b150d46229c18988ab007a194431b8ccb08aa08e4201841f1836152412481611146178c3b7835f18b632bc4d2863f143a09f45838a21163a20c45f68c030b76285c5f48bd513e22ccc1b58b291656206c507860b095d092635186370cd200f411888a2847301ac1898119115210dc4b584c08463229432181ff096e1a042ba81f30a7907a60f1856a823322ac2ed88a68203229c03580b3115618dc22a83e9114a167433481010f2a1e5c29e88a2820302c45e588b1167e2ac446e83bd00d60fa45618acd007a22ac05980e5114e040451789a50c5e10fc58681e904fa288441888a9162a002c19884eb1142115431b88a50b3a19a41ec844f06261944665811915fa2c1c58e88a30bc6124c281809918b6157c65782310806290c16f836b0cee27c45ea8bef0c521c842bd85bb026e26d40c682fd05c6092416d4231886e0c4c4b584c083d3133445341378c7a167c50b410188aa0fa4452859d032a228a072c0b3115618dc07281e90bc6229a072c4550c6e1a8c4b340b1816622ac01e86510c6e01ac6658455156223741de800b11622cfc05888ab016618dc22a88a701ca178c0f440e5903a1a8c40540b186260f3c4538afd16160cc405885a30b4a16744528ac507d205845668be1143a1a8c2cf8b0716461914510845b0e4a03942d288a706261d7c2a384d90202176c4534101915210dc09b40e5914200ec17589a5141e193c2b389f110962fb4601857b01ca176c45340e591522c5433b88a30bc6316c1d981250d0232bc18489370df61be43798237120207dc4da82310b7502c645388b10c6e11540588313114e18dc22a875f0a8e1364351880b0d8a03944548437084a25ac20740b18d46202c35f81010dd2228c2f189370bc202c2118cbd7147104de4b589950982198c212410191420bac01d88a7079e11541f48203114a08dc11f88a30926026416d40e58bb6229a059c8ab0c6e01ac01e8119115a0394450803b114e02cc2d184c70b3a22941f483db1162113c17588a30bc60ecc2f485890d0224dc18983cf0c3609a4138826d0ae6287c1b2841b05a621cc13181ea8167229c45680e5114200ec455863700d600f408c84551162113c17582311146178c11c8313079e186c2b98a1f0992040416988070bb622a421b81f7115a228401d83cf0992186c18985e50bc2130409b82770d0224dc059826d059109de2f088ad114200ec1e784c90c36178c4ca8277093e12cc0f186e90ad602cc13682628593064c32b426383260e2a11cc967101e1abc2db4231915a0bac01d8239079d03964b58bcd01ca2cfc55888dd077a22ac01e806b114e22c4118859d158a2b344528161143a2c3445683e9079a09f4510883100160cc42758be117da1c8458a85a305a60b341198c5b09b2189432886371996228c521876f1166178c1ce83b30bd21624507868116120b2449b86e5079e2bf458e89f10e0206bc1368547143e26345ea8901145a15ec5f485f706ba098a118c2d3059a08cc26c8625013222b431b845509d217842f182430b12202c1ea8a1f045a14ac01f88a313be1a0429040e5979a22b4455803d0ca218dc0358ccb08aa2ac446e83bd001622c459f85bd11522c5421b88a70c4a136457e8b0b066213ac62d82e10b3a229456283e902c22b345f08a1d04fa2c1c5108b1d10622fb4390898d0af60394107890f03ee180c64e8313079e03bc2a388bb19da103c1b78391083e0ecc4518a4318361a043b788b3073a15bc49b86e5141e1cbc02081af0cee0b2449d8901136a27c436a8bd517d20d741318c25124a09b461f86d90a62314436e803b12a6313451689050a8a08c2072cbcd11622cfc55888dd077a00f403588ab0b7a229c57e8b0b05c216745628acd114a058450e827d144220c4005833109d60fa45f08bed0e422c545838b1d131a15ec1ed8c5b09b21894454844f115a1944665811901ca063459989f117aa2fa42fc83cf0a8e26945078677136a1b541ae896b04c5180e2f185e88bf3178c2f4c5a30cce0eca170c8ab007a2f344588b3f156223741de806b0b7a229c57e8b0b09b218944548b15115a194431b8ccb05c217a44538455032a228a2f4c8a5158a23c41f4816101de2b345f08a1d04fa2c1c5108b1d10622fb44c685e903ee22ec45184f709d20f2c23b45e9915a0f3c2a38bcd167e2ac446e83bd15fa2c2c5628acd114a058450e827d144220c4005833109d60fa45f08bed0e4215ec58a8b07163a0f6c62d88a9089e0464072818d12d62ccc13189a513e2283c5ea867717d226d436a835c84c70f6c4788313115210dc227811908aa16ec20782630722105c32b83570f6a03840be81830bd90b8622a89670d5e1ab44ca40e5915a0b8416d80e5046516f61e688a68b7713bc64e85770b761cbc47645b195ae16c456c45bb89de33b4318845708561c9c2e38cc3196a24144a98c51187e309421a8513183516d622f8cb509de330c3ba89ea837f22bc17981be8b4f004400688e889eb1a9427a87c288b71b5c22d43c38786116a2d0c6d70e3d13ae1e1871e88af13ac22b444789d6111a2bdc9b10e5115de4d88c2a8adf26c461443fd87fa26fa1dec3bd137d110e5a68442887f2b8c4dd443d887a22d443c843f1151106e20d89e28047) (q (ReplayFast.packedGroup 6 0x15d641e8845116a22940ef808a8007194c48088a900060bdc1b244138f1e1d120a9c8a502a6236c0aa43e78bb622aa0bbc8b708a2104a030c061010e05da015c8a507ce03d401541098aea22d2082c96b0bca10a2075c0a1020a0424460409d813a03ac1b243198df2125206cc333063203623ebc68706651f5637c882c89c7131c31b89450cc112a645b841f062610220bcc08309c605e2076c8b5086e0c4c07643a189520e823e8c89310811a566128c3f0e6e24ec3a386950fc91f3e030817a8f871e3441e8806818322b437286f10742098406047018f1a20f444a40b3942e02cc3808bf48f77285c61286c68f6315143d6c2ad189909de35682768f530c4c0e1c365065a070a25dc8a5096e211c25d479b88f60e5c3ccc03f1159103645b845308191e5e06f81590259051e08881468f2b24fc0e4822c89db063c0b382851145019603288aa87fb0ff456b83bd11ba2ac447b8ad8846308c445541fb83f6228217fc2ff114d07e60fc88a082330ecc08c444189da110235dc4ed0d751a660b186988c07180c45b4447888e228a2b0c86b0ac10c2e18588a0893f047424f46ab823a1aaa330c661114918a61f486288ed7179445543e3840a0f8a1afc35f116d0dae1b588b681cb039445b47638bca22aa3b0c5db11551d662ed88aa8e8b1c2c4e94743864e05bc46846d78dae22aa022c21500891ce645682e50f49190600d801702d114de2f288aa897b2f3435f8bca808f011c0a843d5879619040ba430b8a6e0f52054c8370615022e31b883d116a10ec25e40278152009c0454729822e22d238cc8ad00721c62058c0b111591c7e4b5843d10ae102a38dc99511551c6612f87bc813b054c374809c86ef1d0c3b583768e2717944554387916a0e1c479838289bf0c5c3e941eb831e137a0e1c1c303d5137e45185ad06ce137c23140c1807e08ba05fc0c1144e02fc196471189721bb2386c8af05ce01bc13f46ab8d560ecc4b7449f907a127a383c99511551ba60a9804b02951b5e4a58426837306e4405414d91ea0532369c329062e0c4c4b888268da3255c19944e7907a139a366c5f91155075e45a878303ae25d2363cc3f0e6e24ec3a3863108561c9c2e38695998632d448289530a230ab462840918a2211ec34a8073012209fa362c1e30d120a6a361c45311611aee22089f08a9f01cc13f407d8b1e01f2154c8a5055212920ecc8b502b205743be81d90a9d163638e858c855303a41544409881222da0dcc969101102160dc820711b1017e042805f05391ade37e88a5158a2b3421946b5960e09f459188508adb071414445678ec2249a08cc58913bd019e08c80670ad9153e366856a8883269437e8acd143a2c242a78567114d0c8e45a81df06461102353ccc305e3171c17846a5914a054c17a877c8d4301cc0378898800f001c622469982ca125c4a742ff8af20bfa270cb15057d0c265e584e085e31bdc44d87270bf20c22048c2f1111d0146097809100a11a3e45887cd05ce1432345c6a3107a196231cc6391161199e14e80b50dc919860ae8043029d1966344876f0dc916d665785b51169102621b84c086b322a407a8408824b11cc092409381260d62325c0810c11191607483648c731f3428640e7833e039a31ac5e5116d18a621d81e10fd504ee45a80f511fd04c6098813b00b918863e682da88ef060444f4139915205c409c813b08ed10ce0b08a1c818f031c02e43df916a10d41ef40e78866039a304c8a9086e03d40ba4605915210dc46743e387920f8a301c4390981169e45a84350b4d040e57e8b070206229a2fcc455110e22da2fbcb33088516f61d983068b77286c19945758d3e250428b4239906208e22b9c81d0d46281a166c8a109fa0b322b6c03b05d6187a2b2c0190ac915a64b1899e8acb005c00d885e8aab300c2bd4465936a194c45343b588ca2232035c3b500d5154e45b8313086a13022a3c95308d6154a295c59f17991486365881089f3084446c44e197c2167c4ea42b786261172003cc47056e001a266c2e3071512be0fa898488af0bac427442b88ae10aa255c4d9114112464b585e50815120e1c8885d11f512062ed88a888db1dbc2aa44618d121dbc45e42ff919a0bfc27c44478c86165c3cc896509c1106e01d85688807121c2fd43db82c612aa1ecc4870aca12b424a43d58c42120a1dbc84b17d9040e327856681ff03fc081436b82de12021afc17109010c26223846085c3176c45542df8872265a0e3c1c706cd0a1652b828514a90b36450875f09220c6a164c5e1114d09de3c3846c84d30e74317423997da04d6601856e823300ec175868a8203295c0658a5481cb10d420540b3942e0d744bc86d5120226d201ec3b7007902c65e58136807b115401e806b115602cc45381010162228c2f1806504c60eca058c06b02322c5405981010b3e1a8c5f088a7167e03942778c9d01622f2c455803d0ca218dc6658455156223741de800b19da2bf4585833109d61c9411c85a50b3a22945628161159a287413e8b0714422c744188bed180615ec45185e3076604d462d8681195e24dc37c86f312022ccc4f88bd517d2285c2bb872f12761d1c3188a4308ae0e742158a0f0e4e19dc2e389b519861b5465a86d9120a309c2b642638d020c22032c6a30c6e19a43ca8797077608c40328738849330fc62842398166) (ReplayFast.packedGroup 6 0x1df415782b302bd05a65f081691312041c4ea4645886a2322315c96b06b1185e0e5862b0c2d166e2c7827c874722ac2cd849280b70e8c45a405780b6015a117c22f143a10fc47c8268873f0e7c457437186e219141ce858e8c8b0dc459f8afd0d4915a62a5829915621714322439f8cda21ac2b4839e8d4b1c2435246b78b16163c198827d0e1d1aae3fc88a4817702ec450442f8c8210ba2b7cc050add15de60285768af730142bd4677980615da200c4010db1193e42587208c7f212c5f745b990621c82221cb350885165e59a89f087fb0ff4586400b87fa002a1dec3bd1615163e1de8b0c8b170ef4005446788ce193a2bcc4670ced152e2338b088a4b269431f439d934a1bf2117c39d0c7d033e45888ad040608bc16d409d819e22a2042c09d1149012e02588b68027004c04245238e4622c20a4c1490fa11106103858e85ff110417f44bf8f1e148a231c5b911690fb623188a281cf0fb4073449f897e22b2213c86710550026442800888271aa420943e58242127a1e1c1230d5506460b1819086e31494213876b0af22f341b8858b0d6e0f944b585e30bc2224c2fc884507860ca437443c39046152a1b8c9a5167e1bf41de8371078628842cb8afd1615162e521839c8a4b162c4588a43073a1bf4451876b116e15e45e6852507ca0dcc41a899500021f34077452594860e7437e83bd167e149458683c314422bf435a458b8bb622a20e8c36f0abd071e0e881c6884f228c4d2876b116e15e45e6880f0d6e0f9432186230b16109c04c84c51162114c411480f934a1bf41de8b0d167e14941e18a2115fa1ad23b6c5e30bc2266a3a2c59d0329176656283fd0946149459f83c314421d142ec46a586621a92387ca2107851a963b683c28bfb21142fe45798af20ef44d286fc87e31abc1f8464d901e2292320c39d0df917665868b090bcd0fc625983f08af32cfc2bc84ea828f0c840a343a381ea0e8a2cbc8a91626194c40d458d8a8619042ec864c8af3002c1988afd161514960058b0d06610dc658988a900161c3c198865315fe2c2a086c49f0b1220f42af880681e322d41b880f1021a0c9c2c4814d0d4912ee4528597114a190c25d44658eb61dc437043098af21192030c309115900ae05f88a51152067c07a802b00c20cb21b6c36d0f41148e35688e4894322c410184a089c322b445781c50b19119623284e088af115c45843f78a4a148c372421791620fdc3e3821681bb037409641158dba231a06cc11501b11eb600087aa811f006406f835701c6023a3b4c3290f1a1ba21e3c3c711491bfe4bb876882072b141fe800b09462c3419889a5141e2c242f38a2108b61c942bd8c0317da212c08189f08dab212445b45b9886a16e210ec9b5057e25f410e44b1983a22bc36e87ac8123228c2588643012106be0d786e48c8b0584452458390f6285a23ac6c30b05004600a800d002222dc195847486bb285c1ae860f0da90b0602e864483bb22d40ee8974842f085c37f87cd00de01a215dc2c10576057a1d0c48b07410f7e4aa83de832306444bf414d8c6e0f844b3414b829a052a424c3210815210607b81288d4f2414353483b936e22ba099c14302662b1456b84cc906b229456185c509991db635a8a2088c714e43b6846290670d341a889ce825327fc452404b8f5610a2014c029009604a22e9c5d30ced1fe63fc843913f520b63fc88a4819f229445a859512da033c04e472385ce18e2390c7210e46183c5f647e78fce228a1e3c847078d18be4d2862e8a1303d4284482784521b923ffc44f08a22302267c5e30b12133a3f9c6a30fe51ea645886ff05a913365668a1c866b32f419a44a5803e008400d841f0f5108be120822e81cf114407342ef85de133207cc4b70ee6212426540bb81f212940c980c50175014630f887300a1123e45388271156228c04b85e5091d133e3b784cf13b5123e4528643116a10ec18888b708ea114c10b81df091e23ec1a1859d070e0e0431b80f70ffd209e04b83231156229c45a83110bca11d645b84530f5611d22d3c8b507d2169a15ec2bd061d206e5908b3690272f842cf8a388bab018c044829c8b9f2b5c56c85cf0baa230a407c8450ffd203644383b31019146626c85188fbb16b43ee444591461114231808307a91fe6074815902a51ba623a88b6863312b418c409d915203d437486050c12018c04e47dd8c4a1fe2284c7dd114906be0d786ee8a0f142428385868fbb0fa40a5439b910e0e6a205c8b7086e102a26ac76f0fd10ac626a82b087b7190c1ed40918fba228a01fc03f0121002643a864710760022011c8af115a071448e802300aa09fa406c5890f85125e29a849701211e7618089fa843b0bdc10e450b879e142a326c2f70c9a2402285c50b0f3a129401c812e897f1d7c25f47ff92a222923fcc4d3072d1fde269836681fb03f40af473f8b4a13d2376c8ad05e600ec3bd4415883e10e420a41f98f3607e227cc1bd09f10ac6299873f0561074e2f088a6836f06dc0e945b592a6151423585b4838f25ec0e3444995b22b5c5948b2b0a86182c22440cd915e107c06641e98dda12540f4464b8c9622a23fac84d11691fc600189b48fdb2f543f5cbe90167285c0598bf68fcb2bf43278745934a283a001c54300051a9e65a874d0d4d163e49e833303762362255c58f095601f237cc9951155))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3403d809f116a10dc455810904de03d44488451089e316c451804d014a1dbc07f88a706e20dbc6658be105d600ec0a288f503d224943928131065a02fc135805d0bb604e2098c92515fa2ac446e83bd079e00ec45a84ef065203d459f843717c215ac2ca81e30c6e04cc0a18141029a0fac27289370d6a2c1c64e89b3077612f41368a210fca306c67689a10262152409a80c704e20bdc0a441e9828a2bf455888dd077a0134194809f116a10dc13780f50fbe083c0fb8203041622ec10487cd00f622ac084889108a2113c59f8c5b114602943b780ff114e0dc41b78ccb17c206340f483cf0076113c228838b03261e042f28345081d07a62b5859503c618dc0998143029a0fac49b86b5160e12f451087e50b7226844c58c9d079e00ec45a84ef06522f842b589b303c6306c27289370a920eec25e8ced081e2f5432b8be9032615bc3c0827101be261a0ecc32d06ad05265048a16828b0f3c01d804d0652027c45a843704de03d43ef80a5041e07dc10188bb0212114422788a306de27840a283cf04de1e5c45d81f704121f3403d8267079e09bc3cb803b041e07dc10188bb04121f3403d809f116a10dc455810901ea2244451804d014a1dbc07f8329114e0bac098877d018e04b425c85e5081e129c1a7859503d214c435f83ea828b0e2c32b856b0b2a10240f1863709ca0eea098c8b505ea0e3c0e0863707d615ac29881e30d7e24da07fc32906de164c2d283b30ff60eec1398229126e1b9401d84c7081e12e438787df082e0f3c4f087970ffe177406382f5038200f2063c77d018e0d92052c04d065207dc45d82090f9a027c455810908a2113c167826f114622d407a88a7086e0dbc343808100d20a7c03980ff0b4a0eec20783910fbe029207fc1f7116a03d421b808107aa0ca4453844f08a2224436b873b0a06103c1c887df014b176c4ca864b033a09cc1128a2b0d21013610781f7041622ec10487cd013e22ac084889108a2113c167826f116a03d4453843700f60bac16087df079e0524040829f01fe07dc45d82090f9a05240348073013e0b0445a843704de15c4455820b021222441e7820f0f82229c167807b0b2600ec26381d90f2e217c1b280a50262080c2ee804d0606086a098c05d026204ac45a8391068a0d6c0a2864a8263179420440ff900e18dc2ca832d017e00dc2f285db081e192c1a28343033a03fc09885310ef21d6a181c637029d0526455810911220f3c160809f116a10dc13780f50fbe22ec387820f03ee08243e68451089e228c453807b06de0bac3b78149116a09dc1d9814d0b2a0d1c2f2840882930c0c2c985a50b460ecc23986810cba00ec2638149039227843cb861b007a117417a848c860722ac10581091122080c160809f116a10dc13780f50fbe083c3e081f7117608243e68451089e229c03d82eb100e156c31b86ff05ea16540f1832d071a02fc01b85e5081e0d0c3be832f009a09ac181432f8c36017435f871086071ed40a542c1813e22d41894271983622bc657862c84df229c08482cf04162244455809f116a22ec0fb82090f9a080c10788a5108a1f042ce880b0e1e228c452859d108a0dbc3218493025225ec11889110e76140c0f982df0606154c2548363010201a40f1839104e6089414f80730eca1a442128773065e15f20a5c14b1149034e57e88a71316165c3298b1513f902b606980ad06fd05fe15d877c821322ac08485e5114d042604f88b5086e07dc2e0409f9156027c45d820d0e1e080c105883d06de08243e6820f05d609bc45d820b06de08243e681f705d60484091880d02120b3c132410984161694101883d041e05fc35f810903c61a2416f417f82fe06e2137c55f140e1afc137883d041e02d416786ef0d06023444385bc84df086c209817f0b79086e10782df03c624dc451417f91221a5a04fc03b079e080c41e88bb03ee08243e6807b041e0bac390821b0a62027c21c8081114e05fc194878d0ed2103c16783ff053a078c08485dd0a82023a0bfc09f079e00ec175821b0a62080c105883d117607dc10487cd00f60dbc107817f079e080c105883d041e02d41678265110e1c0445c880712861a0c45284c70dde1e5c2ee417f85be1a5c0f185f9100e250c3e084c7114a1e5c0bf88a2821324dc451409f879e00ec175821b0a621c841d688bb040620f40fb82090f9a01ec1b7820f013e080c1f288a2813f157c4518689079e24dc23085dd04e209b413788a501be03a41ab89e7065a027c1d3843d02121ed40be421b879e22ec105883d03ee08243e6836f041e070410d87090f1e0ecc3b485f910160dbc3c783b30f1a1e4419481c100760f3c03d8439010201a430188a7069e0b0429e88a2858322943be88a313be15044b285ab0dae1e0409583d5014a04e4160470980f60dbc10787090e47072441e880712861f041d984c7114a1a0c3be865d025a21641a7833b0c051c8601d83cf11761c3c101820b107a07dc10487cd00f60dbc10782eb0efe281c40f87a70f3e1c2440387c10766131c45286830f2e197421e8721059e09dc4518081126e16fc2ee83650a620d543ad472190b21702387c8af038a107c386443d887a10dc34f47099122221c13246fd9146290c45986328dd3058450e458188be160229fc301040614fa36cc16113f9188631088b0856705740ac879c855f) (q (ReplayFast.packedGroup 6 0x22a42298ccb195a22d425c847304ee126c64e81c903a200f40d6814f0c5e057403982c717aa13945f4862d0d9e02ca05ccc3117c22ac446e859b1442058458a88a91996306c4578bcd115a32b445a81d1145a18bc0398bd509ca30f439b88a314861b3c45987eb184a113461c895308d616042a28c4d118e02866228c4705720ad43ab8168811f06240bd4073962a0a72036c4b5115225ac2f2826480d7058414c404f8c82166c0b08212807f178c25a803f09ee228a01fc233116222b445a81550c4a20f44b582a90bf213a40d385930b460ecc2f2855f0b120f3c027862502aa22c42748113115a22d41e78453140e1a0c00085af08a2113c4548439097219fc3d387a30f3e26dc077833f0cba1a7c3ad8731114609cc49b803f05a60b3c45d8069010201cc0bd85bf030d013e27485af0bb22f3459f8ab111ba128c2c7827d144216e40898ced116a1a0c0008ac5034e25ac41e8c5b195a12e44518a43125e09a41338bd50c7e050404784ad0bb22f3459f8ab111ba128c2c7827d144216e45628a4304d222a458a816104ce2f5431f8141114603bc4b589b7193a13a40898ced0002114c665844f18b622b465688b50a5a154402788ad05ca080c0358132809f2f845f4804f058222ec36787eb0aee1b1c14482d300d201b44c4404f915a0b9402786ed0ef6136424d80a50e2e136a047cbcd17aa22a407788ad038a327459f8ab111ba128c2c7827d1442114c6658451089e10e4172827317c224dc5f4803f05a60b3c45d8069010205ec05c8279054a023c28582b301420e92159cc1d0a2e03fc0a187ba855325ac20f88a90bca0fe2119c5e5116d061e0c385ec807f22b40e2841f05ca1e9401f85d104660ccc2998421003a01b44d74273915a080c1808272851330946138c1d13aa1c2c4da865f120101ae456841f038a0f3c3d2871901de26dc11983330046097402a847300d60aa414442738872112c35582b3033a053c12783dd1451035606a88ae802b084c32985f68027005418e801284270a641c7415582aa176c2f288b7115225ac458845304c907ee109845309bd068658e84f882ab179445b85db1152184c30886150bc617844b585b3079612e42a780f51146147c0aa899b095222bc26c875f044606844ca814b0cc618dc2a9880704e610920aac5e5116e25ac2ed854f1146147c45480f50796146c32586130b6612e445684b3132a12a400088af116203bc1e782f9117605541be81fa8a9f22d430886150bc617842c4883d100e157c25988a28a1f22bc36482e5038a153c287453b812a1102268c7ef09a105fe45782e502fd14c645781c505ca09fc28b820306821b24039846f0836143a292c6cb06350c1e41e830687371a8c1cd4521942e15da28cc7cd036104fe45b841f027d110e40e85b710110a1e57e86b483b308243d940d5915a0b940e28517050e25844868232809f22b4172828704fe145c0e283cf03b21ce4119804f080e101449e80d500a6023c1b2438f962a2c741c78442807f22b417281c5083e1bb401f877a8a2f071420f871c85e722bc179806f04fd13e64c5858d01a50e0e58a8383115113965ea80fe89c317844ed40b7907a02da24dc70b097d05fe45781c5083e0a1c38e817e853b0a6414e4345853204f20d6c1ad0689123613b89da88bb11cc2f4443f87fe32b221ec5e30249105635481b880b722d421d805a83a303bc456809f143e00c420a81d10f1510560dd81c101de1f34018878b0f560dbc03d85890e4507ee50f81fa87ff03d41f4814a87770c7427c40ff8c7e03fa1c1cafd0fc20e0a111c75f04450e9e48987c708290e3e57e89fc8707034c2c6898a86ff22bc60e869486b720e440c880a854f20f448b41ab835a06ac11140a9916a02a4408869b0a2e20841534357863e21921a2c1ab08f50a1e45781c5083e0a1a1a0c6b30a4109fe45781c5083e09fa197c6c305b90c0e09081230c2d0b0e4ea82f70a86050a14fc4530c190a7658e80d284df30f43978c5104db24ec4a986a684d7071411b4115993a045436e854518a6328450a4267967e22940b084a305321f940694227916a0c4c2b84087810e1f3a064c53b01922282112c15d00860172111c6250a31086e20f88fa83d3179445541d9915a22bc20f82e509c1071e3ee88a083072f5c31e4115822a12c20bac8b506fe247c1c141498cca1bd20a2c8a3096e071c3f34143931e248a0a0c55501c215ea09cc0a3106a2ac2099c53f116104c613489fc81ff04d42b780e18c1e2fa205ec579136902e621c829c816f16244a140a589361e62051c525143a10fc47c862e809b22ac2ce84928083083c0fb8203041622ec10487cd00f6027c45a84371156042413780f51122114422782cf167e316c451804d014a1dbc07f832915fa229c66582eb0e1e1f7c098862307ce1dac58a8ced081e12a45218391082e028c32083bd18360e442f088b509de1dbc1948371086e2f8449287250a9201041c885e1065a0d0405f8343006e09ac18785310e820dcc4ca8473044a1a8416180b8808315ac2ca81e30c6e05341f581ff0dde06bc2728c9d158a12f42398acd0dd21ad45838a21163a268409a8271142e2fa45ea898b165624042f780408147195c3da81750c0a014c07580a3030602f405b85ed006e089c11180e10ac60762098c20f03ee080c10588bb0412) (ReplayFast.packedGroup 6 0x179445b8057087222d4189802d12d6144a016c8a3005a2ac446e8a43045e163c59f85e500ae22d457e86a5160e22dc1438a21062610e4113816119da332c61888af183602ec60d8ab1148608bc2f28057116a22c457e8b07114600b425a8b15163a23742c78b3f0d4a22dc1438a21062a10e418980f50fbe13bc1e780ef02c22f846768ccb18620bac1d6803b0082316c084862108aa114417d8745031a2b144c582690c9e112c4fe8549187a26d439a837d184a11341388c390b6a32746268c4514620a340c98348817728b44d381890c9e112c2a48c3d0e6a316c05d8455020902ee25a8b1511662cfc5f08c310e8a2b1415f837d184a113461c85b5118e31346228c47057201463ab87511312000c4e2402d916a22c418a85e5116e015c21c831301ea1f7c11383cf01de228417583ad00821f34028841f038a144c0bb836102e21eac05d82f9005a0eac2b640518bca22dc02b80ef116222d418a88a100820eb41758ab111ba290c117858f167e2bf43528b07050e28844518439062603d43ef84ef195e2f846768ccb186222bc60d8c5b0212188422882fb031a176c58a8b1d1316193c2258549187a1cd4154895308d61d1c1788cc3196a241464e80510326195c4b584088783227422a83c0854b22b44f28c9d0d462cfc6658c3109b622745628ca10c5e15144fe82a503e9137e6188c3d0e6a24ec60d8829115d136e153859d0f821e3c29e44ad84121092154ca2f114230c4628844d188a311c15a875105520df202bc54111510146450803b05d622dc45a8435044e0f3c18a80510f020be41a980570aa5112e5f083b705810aae03f82ab11bd096602283bb01de1eac12c442580760f3c0dd89ce88430c040ea81b71331100629984d303f10fe6362866687e7083c35186ec867f0cfc43643ef81020f521eec04105b50d261a48780871f32b4353437d97ae2fa42c143258a562712186c0e902b21e5c186815083232ac40b08a430439049e077809e80a30c5445082eb00760f3c09387cd00a1008659581911651007e010801f0285058e0ab816312310c3631b89e8858b22c416c80950f510b0609a852b09c90aee2f288b6837f0aec0df4283979602c431e857680e322bc0af84190efa01c416282828567132437d83ee855326d41ba8578854b26d4030429d958a28bc317854d13fa24cc27689f8846725ac11942898b4e0fca0d3c8b1034e0392139c07b0ef909b65218106843b28bc31788a113fa087212cc7cd0fad08ce2f282650bb622a2111c8b1064a0c9c08442138dbe1b8c40841d19162156404a81b0835701ac58e4109821218e20d3c3270212288a0c3c6070aba17b201fc03f09ee228a01fc03f0bb622a201fc03f030e084c4584187830e179445b418792d610e42f285c0807f00fc2cf81870ebe06ac65688b502aa189466589e5107a1a8c64e89cd12d609642fc81d1054e2ac40b0808f11ba22c42748b3f096a069c2d785e50bc626542af8125158a128c2ec8ced00021a0c5038c310b1e09f44518c5b144222cc13680ab17c224dc39286bd097a088c4d085330aaa1544521826900e62f545f48a17046509b646e858f04fa288458a8ccb145a0c6c0e3862f068201cc5218bcb0c9e2f54083863f028202c431e823284b325ac2f28264846715dc61e8737089a09b2109c45300d902ae21c8301008a03bc3e6899906660754034807b015e02ac51a41d18b2613a20c3c1870bca22da0e3ccbd197e071c2a84187830e13dc4514187830e12d44544189827a034a0c3c187115e25ac23a4187807e167c60e88af195a22d40aa86251996279441e86a3193a061c5f081d10bf213a459f84b5034e16bc2c985e50bc626545628ab109461764676855f0d06058446e858f04fa1c9450388a3126e28842a484ad0de612f435e86b91342062409a81670aa2316c3638c25142e2fa45ea862f00e50746457841f12d617941fc4187916a00fc4f28c9d0c4a05544b586a3107a332c21c88af183a32b425c82130bf222c42748b3f096a069c2d785930bca178c58a88a30abe2b1455884a30bb233b428988b3095a12145038161011e074446e858f04fa061c5168a21179618bc2dc80730a922f542728c5b1486041c09b8c250d8e32f465f81c71261084e457841f12d617941fc41c78fb21f6c0e341d1863a0c7c3e686870619062631287f7129d061e457841f01721e5c298416986ba309205cc6cb0a1d02ce0c781c6811f044c36b406d8bca22da01fc06d0bc600fa036c5e5116d00fe1e6803f09ee228a01fc62502aa01b445885e1167e114c2fc803f115e136460d8c5b179a22b425c84e90bca069c2d78593076633b45628ab10946176408983cf11ba166c51085b90a9202cc01f88b10c4a055427485af0b26044c0d3896b0bc2114422788af115a22d425c8915040602e44548439115a11cc24d81c9007a12ac0a7825b04b21df40af807f011d02e661888a3116600fc60d88b10c4a055427485af0bf2164c2ec8bcd167e2ac446e84a30b3628842dc85490226058456285e519da069c58a88a90bc2114c66588af18b632b445a84b903a228b4317807317aa139461e87371486041c31e835d184a113461c895308d616042a28c4d118e311462382b50ea2000c57e840081672f8405c85f90bb22f3459f8ab111ba128c2cd8a210b7215240b08ac5162a))) (q (ReplayFast.packedGroup 6 0x1fac6128271089a30e464e85b50cda03ec46386f30fe20182016c5e5116e015c21c802d08aa25ac2e0403182e6042a016c029115a00b44f28c9d18362f842cf8b3f17962ac446e858b0146163c19884eb0e4a152445786a302c2015c2f28ced116e30c445184db158a18bc14c85e71442268409a8c3d0e6a2bf413385db17aa2c545f48a17184a113461c864918b622b44f28c9d1996254c48283c1054a328401082f7143100b62f288b700ae22d4189802d08aa0412016c5e5116e015c45888a1114630c460d8be1005222b42cf8b3f17962ac446e858b145e028c2c7833109d61c942a488b5050e28844d08135187a1cd457e8439062603d43ef8227115e05846768ccb18b61d8458a8a43005a2f545f48a17184a113461c85b5189a231c6228c4700c21d441ba8003017900b65588a2f01462c1c45b88a1075a10e40c4896b08b209942078a5714aa114420b80ca8053015c2f288b7087200a422a896b0b8100a601486ad0d5e2652014c02d107a22c401488a3038a0b941e7803106d2083401987a5046e1bec49b8683132900c659f8ab111ba12d40688057005a22c401488a30e8a128c2cd8a210bb205845628031145a18bc039864f17c20edc45985e5116e0ab458a80ef19da332c6188047195a01242f28057116e03bc0238cad145a2b1427b88b3038a0ab4312883d079e05845588be119da332c61884d900a222dc21c81f7041222ec04682d309520204034803f04f20fe2028c40103f214d42a88c5b1486041c5eb837d17d205042bb872b187a31444a9846b0b021d1c2a282f103ea330c65a8905193a27945e6896103162bf42a64049983a1524225872b187a3144521810706fa0ebc234846b0b02316c2a24047838a22dc18984a902e216ea018c0d100ae00b441e88b10052228c0e285e5116e0f3c077809f0076132450f841b0e7e1bec49b8683132900a601486ad0d5e2652014c0d1115e306c25a8b150c4a179445b88b1005a20f41e78ab111ba058459f805717c233b46658c31054e228c45984f70e8a2b1425185d90b362884521826900e6193c2258549187a1cd40188a2d020e0df4612844d1872316c05d895308d6014445b83cf01de10e40fb8209041a22ec04682d3010201a422782cf0b7e017c4cc877d00ea01e403b804903ce066c0f280f50c960dec0ce8151008e065c0144051814232b457e80fd006602bc64e8115120a0f046508545189a311462382b9056a014207ec8b10bca33b402b8b3f156200b425a8b1501a2228c4598745158a128c2ec8a4311ba166c5108c1b02c209a4039844b0c9e15240188a2d17c2041c1be88b718b602846568315107a03bc07e8c3118362cfc55888dd096a034445187450946166c51085d902c22b1401688b1148609a4039864f0a92112c61e873517c2015c4598b15006228b4083837d089a179445b8ced18b6254c235883d054e02ec61284f7115e136431283cf01de10e466580f506260c5402583330f561144227836f0102192c2a983d5033a0e4420b86d7125216942af8a07097a27540fa86db022a151433f835308be0ee42f6875b0dc21ddc3b840fd866624dc1b786830f7e2252057c8b7062627944b587150aa61144227841706a60d4409584ab01fa08b2050cc31187a1cd4226895308d6306c6128c39115e332c26f8581193a15144f28c4d118e2f340504031805a22c42f288b7107a015c07782eb013e02bc1b4800f0062188425c80b50dca1a0c4ca40af8bca22dc02b8439079e00b445880d101de027c01d8165193a12d44518c5b162a05845588745158a2cfc25185d9148609a457e89fd183623742cd8a2100e6193c2a4844b107a2f846768ccb0bc602bc34183b3132a201c27a87bf179a32b45ea87eb09bd02be2f288b700ae03bc01688b101a212d4451809f12d610e41e7803b02ca327462d8b1502c22ac43a28ac5167e128c2ec8a4304d22bf44fe82eb183623742cd8a2100e6193c2a4844b107a2f846768ccb126e02bc153883d167e015c5f08113017606e425e87ec815f05dc45b826508a200ec1d682eb01de0c542a987cd0c420ccc20b82fb00d2057c057812e82ef32b401f84df0dca0df405a89b50c422ca45958021084a182c243416593ca20cc50f833d12d6103a068c5e5116e22c4016883d079e015c07788a105d6027c0b280d1038a0fcc376841b0df6228c49b81e30d0605dc24a80b50c420c740ec4177907a12e425980310b7a0dbc49e86010665059601d82eb116e0f3c21c84550b8204244518171063a06ec21283fb05661802068c0d10d5a1abc4ca40d18bb62c5445885e5116e00b402b80ef1142027c52188a318b6306c59f8ab111ba028c2c78afd0d6a288401d837105d620f41e7816117c233b46658c31054e136c562862f043a099c5eb837d076e193c2258141184a30f461c8735089a254c23580bb02ca0ad40688c4d13ca05da0b2cc25158a228457e803b0bca22dc02b80ef013e28bc41e83cf02c22ac45f08ced199626ac0f789e50b3e04544e28b2916560084001860b090e05942fd41ef879e22843cb8c31089a254c6128afd00760bac0b08ab117c22f3450f87bd03de000c14e81f50db604542a2835508be11941dc41778a8a327422f8ca1078102ee2f28ced116e332c089810f100e259c3c78c9d12ca137c36b8cad079603d418a83f4805b) (q (ReplayFast.packedGroup 6 0x872050c8b10a76115a04dcac5156218bc1334005859a001408985e3060d001645188a109ee1d7c31287b909b20b2c1cb84230bca22dc02b843901361dfc435881d0cda0ec42b087b70b5a00143be88e3069a0ce44b5840e81372cfc55888dd0bb628b4051859b1442228c45087450bb20584562862f00e6193c2f288b700ae13dc3af86250f7213641658551063622cc1668b1518b610e40038ced199630c464e809b11de290c2f181070abe2f5c31f8141107a0d045e580b10506014461e893b089a254c482874d05e2330c65a8cad07d2078418986610711026e45188a109ee02843c7809a81431a8c41e88a311421d140038057105a13dc3af862509b20e5c29c830b0636179445b88b101ce0c0421c88110d7a25ac04d82650d06113c02f815301ee03d401f80a90de1017e0ae805e813f0c04022899881032c5402b8161000e179467688b7199630c406b81ed15fa27f44da8137184a30e46268469120a1d341788cc3196a32b4189832d0c5101e6180843903aa108418e899880eb22dc21c80ab03b60c740db81b3081e1df41a5834f025901a603f85d502f5017e15785cc80af12d4454405198621cd43958c3d055a306c27240498cee03842bb4037883e0fa40f084350626070c19687048053093c0a840078bca22dc01b88ad0d4600a42c98825000e06e422a883d140e0ca438a4007805200dc45688250d46015c2f288b7009211543bc8329000e126445183f112d61c1c24f883a800f00dc45680290bca22dc0248455098a2b14005805708721de419488b501ea2094351859307d60bd4261884306b632bc5e58b3f19da332c61888a1145e0e7456684330b1e0cc427588a306e625ac2f185db0886166c64e8a21148622c427783d70fbe26dc228844f018622bc60d863307320e0c62d800700d101262f288b5116e0c4c38a40378052015c2f288b7006e22bc024845500a225ac2f085e3016e0ca44db405180ae22d42f28037115e25ac25440498bca015c4b58264806f00a42f288b7009200dc02888a309ee01da028c5e5116e012422a803709b200a42c98623167e015c21c88b501ea22c462d8451089e228c1f383f112d61d1427b8b150df22b1427486ad14860f2c0aa864707aa18ec1ad86410c0a020c56683ed0dd2218c35b859b1442014443185c909a20a82028c057116a03d465780290b26188c59f85e5116e10e46768ccb186213bc18987df0952154c57e818718360144583805f193a2c7403a407788aa164c31184e902aa17842f18589016e0ea42af4075931601a202fca310302172a01bc5e5116e012422a8029006e22c445185e10bc602dc2c4878f09ce16ac08c4037945e0e7445083710bca22dc02484550052164c59f8057087233b46658c31116a32bc11380f509de0c4c3ef88b118b6114422782eb15fa0ef41f38b15114625ac2f085e3136e154c2c48c1b082e01445218101193a10bc3748287160e288458e8075013201dc07a88a10872268c51887b50bae0314302803700bd01de03484f9131618cc0018ac504f603bc1ee4075945e22d422a8a43085e1ba460d8b1515fa228445882eb089e114418a8c5b087203d418987df09de2cfc5f0804d158a18cc36c83830c9e112c2a4827106fa26d40c680ef05f6010431040698c9e112c2a4826e80bf03ac30f4051916a0c4c0a683470b2901262f288b700ae10e44b585c0805b0584558802c806316744228966805b01cc52182688053179445b8057087200a422a896b0b8100a6018802d055a00a4456859f17962ac446e8b3f17c230c402888a3096a1d1425185d90b1e09f43928a21134215543958bcb17c22ac446e84a30b1e09f451089a1158a2c5445689e5193a0ab40b085e519da22dc6658c3115fa290c134807313fa2f543f58be90aee30f4628864900920ebc23489050782328462d8544809322b44f28c9d107a189435185e519da22dc6658c3109b21d7c62d869912a6012448289b50782018425740518bca00b402b88b512d612a2018c5e5116e015c21c803108aa25ac2e04031805222b402889e5193a2ac446e8a2f0146163c01682ad0d46167c5e58161167e015c5f085e519da332c61888a309b62b14081862f0e560a642f38a2113422bf41338bd517d2285c2bb8c3d18a2192402f82ad18622f84456859f02061cac4f28c9d0c922b1445b8ced199612a42528a43006201840fa8469120a0f046508c5b0a89017e6568a4318b630c44a989050b0232d42a2877503ea0bc40308cc3061232f465f893309da0e4a018ca2f114205845588309043a030c0188b1480a300b42f28057116a25ac25440478b3a13fa016c5e5116e015c21c802d08aa25ac2e0402d805222b402389e5107a22bc016875f09b218942f28c1b0d46167c59f8be119da332c45184b50d321d142ec8c5b0e4a15240248afd193a30c4456859f18362f2c5f08ab111ba128c2c7827d1442268409a8c3d0e6a24ec5628b1502c22c1c58e898b17aa2fa450b8c25022a01844da8a43026101265948b2b0042182c20140478bca22dc02b88b50626011c22a8104808f30c460d8be1005222b42cf8b3f17962ac446e858b0bca015c45a8afd077a0cc427587250a9222dc451802d0e8a128c1438a21134204d461e8735158a12d458a84ef0872089c457875f02c233b46658a4304d2316c4fe826717aa) (ReplayFast.packedGroup 6 0xc03088af05ce00ec019859d0bfa124c2ad809907a2033a019c8af116a0804101803b11520fa403d8045115222bc45a82010f56080c07a843711461dbc1f482e7103a1a8c38182130ab6044c27180530796067c05d809501321f243e681d70a4e25d42ca80db02f2093411e825101c60d94019814f010e0c3c038407b818602543e487cd05f225d43a1823d04a20314473406f915a207435187030b86156c08984e300de02543e480a903ae25d40b780db010a0d94126823d048e09440cf808705aa053c22782bd00e101be45a80f507d222bc17381b1089e114406488b501ea10dc1f48045115e0b9c108824b048e1eac0a789750f0601bc03d80ad0ef9032616d82fd04a60934284814f02ea06741ca8070818b047c0a740c3807622bc17381b1019e11441e880bb098e156a05dc8af05ce06c4250844f05fa094c0a78071083206fa040c3cf04d5018645882bb115e0b9c44887e3012a0a22001c0af057602ec22a85051162113c22880bd0bca058425a8005015e0aec05d8b3f08aa1414351881d0b86128c5588ac5115e030c2b988b51102290c1348073114623742c7827d14422c5460e859f17c21764392854910861f2c07a8c5b199633b400188b1015e0aec05d84550a0a1a8c40e8809022622d444080c301ea10dc228844f00760312001cbcb00be2f544098c25187e144439b85b50962018413488b5086e0c4c57e82f513fa08744da808105420ddc00140c5879e05fc19f812a81871d8445440bd915a22bc37683cf05e605fc10488bb05f2037205dc0bd057622bc45a843711620b9c05d88ad0446124205ec5db115102ee05d8005015e0aec35180bd073605242f583b2817b22d421b88af0a5102ee2ed88a8816706c404b81d0815f22c41198453057502a602280a881572f544098c24815322d43c181dd0665027645b831312d60392029c8a9086e03d43d58609013a02143c1805301590286454816f03e203c2047cac50a9a041c5948b2b00422754305891880870fa4021866107fe0f2c047409f800a22d401f868a8137086c45b40818ece109a03cc591075101de07a83e108760bd409d8323091e066410c8311022203d43d5887701b209cc253407594762592035c8af05ce0c5c20f8475074e05bc197868f0f4206f4145828080d32374051859a80bf2f2c4568be10b3e08e202bcbd5102500a622988b0800b179400240238de619e43754013873a2b34219863300d60682002c8b1000a22dc22983170e29001e33585f2800b001c00285db1152016a002c0070bca004c01180570bca22dc00380050b262094014845502d5015e45b88ad009100de23b846e80531db40dc40238026001445085e5116e228c27b896b00ee0992009c4b51151001600288af00ae001c2f288b7002622c412c401380ae001c02d88a10bca22dc02b88a300261d144b5845504c9004e2f288b7000a22bc02b8439000e004c00288af055a30c460e8b3f1562237405188a3096a166c51086b702c22b1431780730c9e15243958b1500ae001c2f288b7000a22bc21c82ab116222844598a2d156233b41dd80370046044c08782f90f560dbc13284a908aa00fc1e18306804722bc60e8ccb13ca316c562843905560ab40b08c31193a24ec014895318a230f407f826d17ad004e45688b10a7e080c17283cf0026008c39c87ab0a25014645084f702ce02ca01bc8a109ee08ac0e34029993a0e3c1f48661006d001602b800700b6179445b800711620c0402b8005087212d44b58068800b179445b8007000a22b402b8029009322c402280ef014100a60028028806722c4174844f05b900a645188a1096a22cc27b8a2d1162001c4568203179a2cfc02b85e5116e017c014874512d6115413240298bca22dc02b802908aa25ac132402980ae03a42f288b701de228c21c800719da332c0198ab111ba028c2cd8a2102c22b1431780730d6e16e45ea863f0282014406f815901d20bdc0778b150caa22c41808c5b186200a45f48a43142e041c02489d5187a07d457e844d0a8a0ed42a34033821e023c4b583ef088100a61e7812b0066110416f892b0051017e45683cf1142136427b862508de01f40e0836500721c641128567019219d2002c0050bca22dc22a805712d60992002c005000e179445b88b10602015c21c84b512d601a2002c0051146017c28085030abe01d4089830680eb001c2f288b71162015c07780790872045c41e86a3054e225c24280010f2e027c1b2824f0cc1017e2f288b7000e015c458800500f2011407780a117962bf412c8c1b0bb62c5459f8c5b11462ac446e8ced199630c40268ac50bb2128c2cd8a210b72152402f8113011e0f2c323863b0bc2178c4cd81b9103a208440b8c9d0b321cac49d80bb17aa139461e830718a21cfc3178081003202bc0c8863c80bf279400385e5116e22c4002805704b2306c02280ef01422f2c59f8ab111ba176c451804d0946166c5108b1515fa026c2728bd50bb216e42a48ac5075a039c1808c5b087205846768ccb193a25ac2f180750152017c1e58a430dae08741d980b10002137c055809e81772b14558862f04cd02be0a18365142e010c21f84de80f303bc022843903aa01e4108809e815707846564075916e01d410880aa80bf20b402f815281532ac460d8bcb09ca2f5458a816101ea32b426f80b11486)))) (q (q (ReplayFast.packedGroup 6 0x228c52188b30ba502f61be8c24817722cc49640b3839a11ea057cbe1064a24b2056c8a5039e228a055c4ef127102a61ce8138814f02d416c40138026262a04ecccb0b8d00de0c2803680e33274038886f0b8e012404e842a8147058426640a1809210aa04fcc3902c627d2037c16100dd02761bc80878eaa01dc2778cac810b3284038407b8ace155a03ccbe10e4a14ac2dc4077920a1d32038c905196d01ae61e873480d330f462940658b160cc2005c00b0661017e676863080af33b437b404999da1c9a022c4c509e21f12021c145114900b602188a48057178445540278a3222c2012c4fd00f1006618188a0802f176c455401388ce028c2a540038006179445b40039162005c45180270006006422a8453002600ac45880171146009c001801908aa114c00980050bc6104c1d98045004900ae02488ac804b1a8c3b7883d0d120c1c28184b309121bc200cc5e5004e10e44b585c0802700142f183e5107a004c20985bc802722b41758127079e00ec11681c9000a0f9424d89948007009445685e5116a009c00188b119da016c2cf8be100262cfc55888dd0b16228c00c845500d6163c1988025179613ac39285db00d228844d085550d46114c66580050ede0c4c2778c5b193a00ac0f18765158a00b45ea88130cee09c420f80ac8057176c58a88a30026009c458801908aa01ac45a800315fa2c1c58e8ced00b6167c5f08b3f156223742c5858f066200945e584eb0e4a01a451089a10aaa1a8c2298ccb000a1dbc277831318b6327437f87d500560c4c4b589b68057306c02f827110262f544c58b291656008430587f2804b22c401380ef075a22d407a8313086e1f7c00282eb062a01043e682db05220bec14984310f6a12d43154019804e03bc45a8019115a009c45a801301de22c41898077075a016c07a84370fbe001400b88a30bc61a8c01288b50bbe0272012c02b110e098c1d9806500f616544b687f5071a0a4416a80250f9a1a5c17187b4804b03d40a5802500e100ae4b585c0803322c417583150211004e4588027116a10dc18980050152021c45a8027000622c4451808508aa1dac57e80f507ce10dc2c9896b148619041de844f08a20c4c3ef80a9082e040400285e300b6188c2f085890032306c6768b15167e114c6658be109de316c64e88250b3e131426183eb158a1bfc2ca8acd052a0a44147802b0dd20f541ac827d0d6e13a40ce87b514421c9404c84f705de0c3c2a48a2f05b6004c110844b1796015c1384087915a0bac18a80ef079e010450f83430ad61f3414882da810b009c45a8313020901ae55880a2804f176c454401b9106189c410852e802f000c00b88b1115e22b438788ad038a107c37683cf010d005e4588017115e09642ed88a88033107c18980a8802f009c60e88af1162000c64e800517c21a8c2cf80a1107a02cc65688a30d1611b404f80af09722b1451780bb073a2ac42518161010a18bc2c78bcb167e0a6408185e71442017c521806b022617942368161158a2ac431788b1167e0eb434489370df61bcc3b78319115e0b9c60e8c5b19da0a7c66580a708a202f400b8019003600d42b28375018e064c35d83a5015502f660e88af058e099c05540a7915e107c47d8329090a0c34066815d006a159402e812d0676029a035c6a3015e22c405e87c308a601aa05ec8b1115e1a8c41e80af053e245c2f1810c817720f42c98479053e130a059c8af015e25ac2f284a8815f176c45440ad896a22a429b896b081102ae05586c6814322bc05088b50626107c054c76b12d61022050c5db115101ee249873b1171009e00188af083e22c4013888711622244457896b0165009e050816100f6221c67689471162224400188af083e0b9c60e8c5b193a00145f0883d0d121a8c2cf80851796176c45480ef081a23ec59f8ccb06261b4c18e8cad07a2209431c87cd15621a5c46e80b5035e028c2c786b704fa1c94510854900be228c2368ac50c5e01cc5ea881306fe32f41638335066e057438680270259028645686ed079e1c3c0e2808786ae22ea042c6a3115e107c1e7870f038a0d5c36083fb0df61fa203dc8b1112222d444387af115d01be2178a1c8007000c35686af1329000e0578003107a001403782bb0466115415389670b4a1232037c8b1000602bc4f2883d057608cc3bf8a07103e113c22880bc80c31dfc40a8837140d014e111850d03ee10a2001c005000622d405782bb04ee018403788a30bc60ecc2ed807b0006001413b80530d5e265203dc8ad103a1a8c40483eb08860ca44b683690a061b5c1e5807080a7001405782bb000609dc030806f0bc622c42ed83b312ce22d4029809701321f2436b86ff079601c2029c005000609dc03088a30bc60ecc02983cb0dae140c4ca40539162001405782bb00a6000c13b806100de178c01885db0766259c17588b501ea10dc050804105b60a4c1488359080e1bfa038c29503be1eac1ac4053800a02bc15d800304ee018403785e3116200c42ed83b312ce22d407a843700a602643e486d7079602842ba87cc80a7179415d88b10bb6014a037c5db1151018645888910465014e17588a9116a0b5c0fb81a6806715243974003800622d42ed88a90f0a22bc4b584a88007000c03088b507d222c402280af057622bc17385db115210dc0378005015e0aec45885db1146) (q (ReplayFast.packedGroup 6 0x6e4441821f077d02ce01280a11156002445084fd0b4a22bc26c86750636161c50081a50e7a06e40308883077d020657e80ca807b0054458801f040622a405088ab004a22bc45088a309ee178c2af80810bf21144227804d0bc211cc1b18125007901f658a80b2807b02840128685114a22ac2fc85e3114213dc26c8625002a20f43b782770b12126c05b83cf100e0724263803d00fa096c12e8261048a1bc40a7803f02b60ada059cab102c2041a039c06f02c201ca040c8ab115217944b5826480cb187430c85e1085901463c7847e803f22ac05088af1152228445184f7004a0f942f1876f0c4a136441e8689016602f464e802f145a0e7452188b300de163c032859b167e288403c855f17c22c542f286511836316c00f88a3004a0f943858994803f03440ff84d50cb2281c562803f097a031c18980f115fa17840828051019e17e42cb8901016e139443089b5156200cc0b4801f1276092436e808081a3178c2f08588817b09dc1648362805f228c25d802e816706b437381b50165001e457886b000d02ee451876f008502be25d8588814322ac05088ab000a22942ce88a1015e17e40ca88a2815f12d445484390e2625ac2e040a18bca22da049c93d040e2522043cbe113ee028201bc46f006e10140494037915211bc074803702f902064a988d3010a021c02f8081085502762e787530b61022e5f080bc81030124071809d09de32b442a40258102009404584531161022e45388ab116a0204012832101d622a421b849080b721144bd404f87be03dc3264025804a013c2ce88aa809f229c04088a1004a228c02784550329013e075804f115225ac132404f83d2229a012c8a5114e013c4b58024809f00144554025945a0e7445088a31166290c037858f01d609f403288a5158a031c01288a7009e116c04080af167e2c5407888a9116a14dc57e80bb0b2e193c455845509de327462d80f5086e32bc25488af183619442f1808b01d622a402d88a481172f84225803312761d1c02f842b0092038c4dc895304920584068876f1156189427b83f10b26074c38d84e90b121a040aa83d50dca20f414b808a81a32ac408389f701fd02be4b580eb1152099445385e5115500964528025114e001445540a18a4214ac068402592d622ac45088a701d6228c27b88a5116a22a407a8081086e00941e585e10bc61dbc05080eb115203f445a84a8814322bc13b8995023212cc0d184450e5a1ccc28340598a4227d407380d700ad00960758a2d1142228c4598a4300de0e7459f86b70b1e09f451088a9114a2c5456280c701e20584069864f01fa229c45584f718b622c40408caf116a016422a80251562041c06f80a101d622a445a80fd095102864578c1b073e19442f18277058200cc5e683b30df22bf40c181690d5e0e84124895308d6028446986dd015e24b4016818a80b3020407588b5114a182445480f5086e03f445588a7002a016407588a9010222d407e84370a51016645785e304ee0b241b1836908521e0c02c80fa81ff27d4295816881fb22ac2f288a681f70a4c26e40f180de06aa075c4b5114d039e156803281b32bf435a40579276254c02b40ab92a60364050ca3f0eaa017c215804901c602aa02bc9b900ee015c07180a081cb0bfc1848bd707a5028e1ce80a301510276662809c80af330c02b40e39986027206fcbd70c7d017e665805e80d7152403540d186ba15da00fc01f0a99004e06f8012817302e400a40cf8abe033a066c89901a1008601088aa809f01bc02740bb819a02ea058c0b11159038625688ac81bf01bc2b4407988b601e2012c4531156164c22a87890a0a1e1c0e585e3132a1b5c2c48155004903561b081f701a903762ed88aa81b70054450875f0a4902be5f08107058602ba00fc01f1259022e31b88b501ea0a5448d808a81a31e5434840b1841a1ce2037c06f0151020645b8991114d00564b5801480a32b1406688a4802b229c00a8763116d007e00f89d4802b22ac00a8455114e221c132805080e3125c45040518bb622a2009c1890b8a112455880128043189427e85a5078605542744015914e264445088ad114e22ac00a82cd00a2008420989948043229c45680151142008445582cd00a21d7c26c88b5086e0c4c2078391083e01c445688a7002a22ac166870b0e0d01c62c286631329014600288a50b3a0654451401f803e27ca010c8a9079a229a00ac8b1002a14dc4534015802a22bc12b40159156229c3b188af115a229c0108015114500864528759115212a445a8117065226da00ac8a701be037407088a701b6037c60e8bcb145a0e7457e80cb077a16742c984a30d6a16845628ab10c5e0584583813d002a16e42a488a1115a22bc2548c5b00a222cc6568c9d19962cfc25a8267162a2f5427280d11276290c18480b1184a035c4a98071137232843aa80d900be020421580210a8601244b9838481c3228445688af095200fc1e185e3060d037e45383cd11510376457841f0aa622d206dc0db13ca22b206dc8af01b622d425440db914e0f3445440d98dba1ec206bc2ad04910346156872e819f0d8c2c4865e819b031c36c40cb877a0192064c5f90652248418987288073097c01c40c38abe19c205dca2d01862282040ca2d0176228201cc039010102ee4518a430175031e51686fd1141031635180308187) (ReplayFast.packedGroup 6 0x5418085fe8043228431284d30bc222bc0c7815702ce001445088a30a6600840488472806322ac018803b0072229201dc02d1162001c0fd4031800e20143fe88010d9a00b400a8205062e1f4c45580310902001c18b86cd0c2a041438f81fc8063001c00a82050d9a00c4457802d062e1f4c45288ab05c222a41b388010906041438f81a88073001445088a309ee0f6a018c007005a256c00a4009800a22840b38008805b22dc2f288aa805719f405d40199162114c28a87c70da9004e45580130bb622a2009c8ad00260064366811a803322ac00188ad0026229445186430b3a1b5c04c8456802700f44558003114a004c45688b10032228c25d801f0d9a00ac1068209011900ae4558003114a00f400988a30976007c36684b70c8620fc2ce88ad11620bac28682dd013202d402189cb00761ef200fc8ab0c86167436b853d0a02014200cc8ab000622942ce88870f86228c0268501015d004e45580130bca22da009c8b5115622b445882eb00261b3444380410a1a025c3e4804b01c1004e00988ab000622942ce84931145004e45a88ad11620bac04c804900261b3402940139156228c27b8099116a22b445882eb00760c4c1d6801304061f8c07682db0f7a114401c82fd0059004e5e688ab115a0dc459f88b500062b0c45184f7145e007c02480a9050e28842dc8afd09de011c558862f114a190c657803d0b3a316c4588be1108a25ec488802b041e07dc32d8031095208c464e8c31006600645218ad70d62004a015c8ab0006229425b803d108a22b42818501013222c417582db016a00ac4ca80650b12209a020c1f700820c9c214402d847e08ec0c9802c808f22ac451850100062294321803d0b3a178448885890b52011a024c5e5115500f6455804f007a22ac00188a5107e167445680491162082c175845305ba02d44518643009a200c08d80ac809f179445b40499162082c17588ab013214342298634807b22ac024803d1156000c452859d116222b410582eb08a60b7405a88a30c8601343fe8803009e02b2024c5e5116d00f645588b1115a082c17580990a1a114c2f288b6807322b403388ad05d600ec1018304806f228c25b884707b228ec4eb403398361394019806b00ad00ce60d84e510c2306c457868d00d2027c2bf402d87160e1a010c8af000a22842d6879b08fa0332002c8a7000a22dc2f288aa80170ff4005401f81460ff2002c0051156221c45380dd115222c4003845312d60992002c8ab003e0014453401f9156228445388a5147a0134451401d914a16741e34019868a034a003c007114d00260ab81ea800f22ac00385e5116d001e25a88ab1142001c27b88a2800f005445880190406001c17280390caa00240b0841f038a00b445585f9162a22a459f8c5b014222843128025145a0e744518a43116601340378ac50b361adc06380731442193c0248c9d0bca0074010803300e201dc0c582c7195a017c2d18593156201f406f843d183a00f402c401d915602844588007005a006402488a10012005410182e5007222a407783cf038a02c411a877b014a0074458801505ca090411e801f00c1007620f8015038a22c422784510bf20b9436b896b079600dc00e813308820154339405f915617e401284150df10126455802513ca001c00a81c51162006410182e5079e08d405880250efe002445480ef115600b42fc80a10092090411e805f00c101de4b584a880c31284049805504fd007e2d285a3004a11cc18d8717097e265200cc02d001222a44588007167e028445088ab004a28b44518a4311660f9400c85e5158a031c03980610b46164c03b8be1145a2cfc45580a100322b1400488a1116601f41ce806f0b3628841db80870d6e193c2f28015079e001c20f81c5005a17e458a88a91162316c01289e5003e2f3460e808b01ce035c4a984fb01022ac40b08afd011d02060558cad09520c4c06a407780ee1a2c01f896b095101de01283e5107a00541e788a1016201dc01f84ce80ef00540e2802509520c4c2fa81f706da1eaa030c8ab0bf20094024878f0df1017e2d285a30bc61172024c83d0d3a201a016c02d000e257c00a403d95fa0392019c8a10c4a036c05c402d8142002445480071156228c2f2876f004a0f94344883d1142026c189803f0dca1ab4270401f804a0f942f180bc803300941f2869308c1002645288ab1142228c00a8007001213dc02685f912bd002645580a1004a228445184f7005d001e25a80a1115e28b459f88ab007a0b3452188a1114622cc27e80090bf20e8c56288a5018e01cc62d8007193a007c00a88b1040618942d284e902aa00941e780190ace00ca00ccc1b014222bc3288a2d11560b345e688a11166189427e8061002a195401285e509b2006423885510059001e00f80151162080c01e88ab001217e445086250b4a13f427488a30746229405088af059a05540128007079e159c0194007915e02840598963000d00ce08e8121107a1a242c4876f018100b61ce808109d601bc2cd8a210b721394019893b158a229458a88a9156201f40c189f50492254c03b805f0856012407189b9010a32b4469802d0dba062c57e854c80c32284245867a801322ac45485e512d60992003c8af10d6009405088ab0012228427e85a509b2189433a831b138e11c400385f30b5a06941d887a700c2))) (q (q (ReplayFast.packedGroup 5 0x193402b8c5b0a02140c0f98c31060e0d8c45a8caf004608a406c84ef050a03e449b876511120fdc510807900a612f428e84d709e600cc52180150d75005e00686cd1156000c452859d032a228a008c0031586028a006c00d12d600f421c84b51151003603688aa800b22ac0368005116a0c4c20f800d115225ac023400d8bb622aa002c8ab001a004c00188a50d46001436682a7003e228a002c8ab0026000c452859d116200144518037078e029c4548095012e0142006c8ab001a176c454400d800622944228003114a22c40028011116a228c25b88ab0c86005c2298041007e1ea405a852701060c84006804b000201243e3802d086e004c26581e30da209d414d84470055004600b88b1000a114c00688ab000622940098847114612dc321843900220b1410b80b505a2025426587930656078c362802d04ea1b4200bc8b1000a114c17388ab0132145400c8697041e22d405a85e1114622ac00180751149003e45888a7001e1d84454400f802e003c02d8059003a22bc45588a70006229406486cd0d461f044518003114a1674321804d0a0219340f983630f5a00c200bc01d1156229c00188a50b3a1b3409081230a7a228a007c05b115e107c02c801d1156229c00188a5019225ac00783690b3a1b34451804d0a02030c45a8437002e22a200ec05b115e107c455800705ce016400e88a9114e00b4001831d06260c7c01387cd116a1a5c05a8037914a1a8c45180550c8612ec01b401d914622bc455801d0006229a00ec01d009e22d202dc8a700da22aa02cc013114d015e001823080ab22942ce805a80371d7400d400d801a22c2029c49d002500961d680088027004c0024019804a0062019c02500650146012813e80230094008404b804a012a027c0250f5d0126012840a808f00942044043804a154a020c02506bd00fe012836a807b00942e0403b804a05aa01cc025011900c601289b6805f0094132402d804a23ea007c02509810036006800f0432148a012c8a70bca22aa010c6431145005600a80210e9e173a010c0150139000e0018004802b1d243a585b08007000c4554009914e00164508005114613dc4554005915600142f288b6800b001400a8025001200ba00ac021000e22c400a832108a60412010c4b511510056450803f11460094004883d000a19640048005004a0f943568994801322ac00a88a10cde002402688a2802b001c01688b108a6005445283e3062d002645588a10cde001c00a8205079200c401c8009114a22bc00288a1114600842f882b0801322c445086250062005400383c90d9a00b41028147007e228c00482ed016a0b7201cc8b10d9a) (ReplayFast.packedGroup 3 0x22d400a83c5005e010c50584110d9a0e4407988a3060201fc29e8645083a20bc00086630e1601ec310401780da229a00ac063011210d40f083010545004600888a50006229a008c8a71156167445880050026228c00888a9107e00541078215042200e43668669122e1e3c29e4015914e22ac2ce80050026228c003801510fa1e443c786cd0a790056003887d0d9a045c4554011915616744538003078e228a006c8a50017000c453400591560034002802900d900160018ac3000a22bc006801107fa002c3668b3f115622940098be1008a031442286a30b3a006c5588c9d101619a400b8a2f114612dc321849300aa)) (q (ReplayFast.packedGroup 2 0xec2288001006a228c0108911025205b407b84630702095412180bf00b900362ed88a88003000c4558011000a22d421b800b114a2114189800700020cb4451884110b5001600288a6800f1674006400388a60024453887f0009000600b800f000e25ac4538003002600142ed85e1114a004445888a90b3a) (ReplayFast.packedGroup 1 0x1156229c03688b11156229c00680031156004445a800b114a21140128313000e0014004843703c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004008000000800000000000000000020008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004008000000800000000000000000020008400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000800000000000000000020008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 101, 179, 207, 218, 235] 0x80004008000000800000000000000000020008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
