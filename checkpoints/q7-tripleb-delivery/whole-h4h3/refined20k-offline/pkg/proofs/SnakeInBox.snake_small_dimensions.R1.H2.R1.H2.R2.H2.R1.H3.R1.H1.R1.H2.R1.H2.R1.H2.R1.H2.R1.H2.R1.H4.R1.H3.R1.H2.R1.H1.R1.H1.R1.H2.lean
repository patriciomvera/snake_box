import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1141dd)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe3dc024e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xffdf83ee)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc39833) (leaf 0x125643484))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf0dda256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1298a2)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x104a07) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b3364)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c668cb)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5388)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x121812)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b452825) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf4de2258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15626c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdb5af24a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb4561234)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123896)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x109e0c264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x113e2043e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x128820)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10714b) (leaf 0xca58d240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x101dfc260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12c828)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10d613424)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd1d9c336)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13583a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c738c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1318b2)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d8aa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeedd63aa)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe45c124e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2b4558a5) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10ce12422)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd159b244)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12e82c)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c678cb)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc638a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e003fe)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d80a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf5de4258)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0x104169) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xeddd4254)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd4da2246)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10a60d264)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f8ae)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x114621440)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x109147) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x153876))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10de14426)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b264)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f899) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11361f26a)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c437869) (leaf 0x138840))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe7dc838e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04262)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf7de825a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x110e1a268)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61dc39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1662ac51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xff5f725e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x13625449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x115623444)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1005f93f0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436831) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe95cb252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd0d9a244)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12689c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11161b434)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe6dc6250)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121892)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x10f1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf55e3258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb024a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x134838)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4d62234)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd45a1246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfcdf225c)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12781e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11462126a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1da1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1288a0)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1025fd260)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xe618c29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101147) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10de14266)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1d439833) (leaf 0x139842))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c871) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd259d338)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x108e0a264)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1358ba)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x108a0f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe7dc8250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf75e725a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b454831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x110619430)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b826)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11562326a)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ea2d459895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe45c1380)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10114b) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1308b0)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf25dd256)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10d613266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c434831) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfadee25c)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b724c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x111e1c436)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac678cb)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe75c7250)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcdd94242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x131832)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12d82a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda1ac32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee5d53a8)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x114e2226a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1a233c668cb)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe65c5250)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe260)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf45e1258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10e615266)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a8a4)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220438841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x123816)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x73066)) (.fork (leaf 0x1c22844f899) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x113e2026a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x129822)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122814)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf85e925a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x110e1a432)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x102145) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13683c)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25f2173c2e705d2108a2cdc7bf0861164e136842280d701ac309457d81e603d4213457b924a244c22c457988f611422bac7770ef610922b9c4510ac30b8c170842287af25ac3d783d70f650b5e16c82d7084513363ba84cc8abb0acc15c84268aab37dc70344bf897e30da2a5c4bf186914de25f8c328a6b12fc6184533897e30ba070c0e116a914c60708b528a5f03845a8452d81c22d3a295c0e1169912462488b468a5312445a2452789222d0a292c4911681144e2488b3e89431284595451189422ca2281c4a1164d14062508b2489ff128459144fd89722b2227dc4b9158d13e625c8ac489ef12e456144f589562a9a258c4b1152d13ce2588a94896712cc54444bd89662a1a253ca79097a129c53544f1897a299a277c9550d9909264ab8248847308e4365896c89db1f8450a87e489d71b9443a44e992ba01fc268c38901c9133e3c484cd90121f7a265c5430cf113262b9857512f9131e4b686c1110a214a262c4430a161e0428244c381d22572260cc490dce312a25fcc2b000230b225dcb2d0b222cba25ac6430c8a191c32484310eda1dbc4be44af82ba2582014c95d01ca00a407544ad80d2018a01ec969053200f415044a991ae21fa041c52501062592250cb1f088a2c82248cb3b167a049e4b0812712ca166c4b7448b96ae2d64243c14912c103865a484491695037657980dd15e9002e0058b0515e62bd4243800b096e12e458280e115722b2456d800b160e2b8c5764487959a269456740e195ea2bcc557899d1561002e25f80e109722b2c25b8abd096a2ab42588a9d0922122c25084a9095a121c0058e051c0628b2005c00b1475121e2438a48895b12b452944a989522982250c4a114e1122e2458a80892312bc54740e1897212dc25584b109662b7c5708acd159e2b2455c8abb155e2ac45548a9715120384253849114d229ac5328a59041a295a070ca7914e629d407084ba897f2b8c57844bd897a295421e8a56897b124452c44bb8aaa257225ccabf088e2b0225bc4ab096a2aaa255c4b7097212ac253849114f629f453a8a6914d6299452c820b14ad12e62598a8a896f12c454c44b5896a12cc2578a8c896b12c454d44b39506000c54244b19522110c54944af891612ac53f448b8942122c53744a18952128452f44a9895a12a452844ad895a12bc7018e01145512be0058a38895b121c52344ab8916129c536448b8942122c52e44a18952128452744a9895212ac7008dff145112ae0058a368953121c52244a78916124452d448b8942122c52644a18942129c6ff8dfd144d129e0058a348943121c52144918916292c24884a11bf637e451144a1801628c2248c487147d122e24584911bfa37ec5124491801628ca245ca41090f255c51e400b92a628ba004c00913c6002a242c00913c2002a241c00913be002a240c00913ba002a23cc00913aa002a003c009137a002a002c005131a001a224c0051316001a223c0051312001a001c005130e001a000c001130a000a222c0011306000a221c0011302000a21ec00112fe000a218c95912aa25e2213c95712a625da212c95512b225d2211c95312ae25ca210c00b12a2002220fc00b129e002220ec94b0015106e4a2800a87eb24fc00543ed927a002a1f3c8e300150f9640e800a87bf206c00543dd8de2001a1ecc6ef000d0f5e376800687ab1bac00343d38dd2001a1d7c6af00050e6e356800287331a9400543978d42002a1cac5ab000d0e4e2d480068723169c00343538b4a001a1a5c5a3000d0d162d080068613167c00342ff8b3a001a177c57d00050aae2bc8002854f14dc00342898a6a001a143c533000d0a16298800684bf14bc003425d8a52001a12dc527000d0966281800284af1404001425589fe000a129c4fd0005094627d8006849f13e4003424d89ee001a11fc4f5000d08f62798006843f13c4003421d89de001a10dc4ed000d08662758006842f13a4003421589a2000a109c4cf0005083e2668002841b132c001420b8992000a104c007098e0012103c007098a0012102c00709860012101c007098200120f4c007097e00120f3c007097a00120d8c003097600020d5c003097200020d0c003096e00020adc003096a00020a6c0030966000209fc0030962000209ec009095a002a09dc0090956002a09cc0090952002a09bc009094e002a09ac487001104ce21380088263108c004412f88420022096c395001104ae12f800482530974002411d84b6001208dc257000904661298004822f0944002410f843e0002086c21d0001042e10d8000821308640004107842e0002082c2150001038e107800881b3083400440d7827e001204bc13d0009025609d8004812704e40024091826e0012047c135000902360998004811704c40024089825e0012043c12d00090216087800080e30434000406582160002030c10900010176082800080b7025c0024059812a001202bc09100090156047800480a70234002405181160012027c0890009013603080008097016c002403d80ae001201ac04f000900a60268004804f012c0024025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fc0ff818e93ab258c28689d28e571cac4b449d392c6191c30b48d99b4a23646d349cf993a0aec64f49c397a6192c5ea49bd92c619142c4861a8f8333b43e08cee823725a414c811b053526ee0028426935330440fa8c0e934b2f845f18bd317aa2f1c4dc8bbe933b32743ab8c9e8f8f1f1c4be46358c6a259214ec29d12d1237e46f896e931f25a4150898f0539139e11a896a80930124273895c933722dc49d47bd92d618ac3de4955900a1f7a3dec96b05960d6c17d47b98b4e2554218416582ca258234dc90d121625f22a6c7bd0f7225f227dc96d046a13d623383ba89a7136439441fd8b6216e421241f583ea07f44b2869b12b912e60c48187084512de2dd85bd084912ae4b6839f08020eea250c43d09a512464b1861b13ea185a087c085021e108a077c9650b2e191431c40e18f021df421240dd92ba130c4cd80ee81b70ccc197897a817b1f8c50c87de801726744d280e1092212c459c84a109f613d400584ab096e12e458d8b09163a2b3457180db159a2c2454f80bd12b5036e5538abb01ba2b3c5668b0b16122abc55880db0a9a257206ecac9156e2b1c56e8aed01ba2c0227ac4f515ae2b8c57544fb95c613ec5768b0300162c724d2c48b16c526765b28b728a23122c5b044b18a22267427c8b03096213ec577499d963213e457e8af315ea2c5c58589a9161113e62588ae315d512ce2538ad28963129c27a8ad8894f13e44ce89a5096212cc4cc84a6934b260c552499d92ea2ad24ccc99912ba29cc2738a74933329cc0248a74931b30740038c1e9317315c0028c589313319438a8c66930f261c4ae8d29071a349a4c3cd27103234a2356c95f0d5a25b46cd88c91b391ab66cd840b1b3911a62348dc711c63712234c96d0d5a371c2348dc48d5b1ab44b849859bce12146f444fd9bde00246f844fb89ea2b7427e8975096e2ae227ac4fb130a260c27a498592ea2ada4c1ca9f12c62a84037895a898313044b7418f831e25924c0c66f084a1c143ef497f92c624444bcc58f0c2525de33788fe92eb2abc0408ab082c3325c6558cad193a327c64889cb191105764b582cd04520bea044c96102ba02240b049738862259e223842692b325c448885eb1209255e12282790441255635f873092a711a4475845a92a3191c32285a6927f0004135893e929f1d8c4be494b8e821d2c271894508621d6c4be49498e961d141e984e3086125163ac875e927f08ac110493d92c6163c4b189110d12186249dc8ab142e2292494c61912c5248e2c78618922b225443f48fd9afa0f1c6bf475f8ebe10c247dc8b711510b1e16388f98eae25a2479c96512ba14642b282870c7523c64b6885314162152308c61112c523be16482c1084d23b64b28197031e01dc21381a3033a25ea3e5cced19de1cfc3e5896a833306644b2446988d2238c4b6445788ae25c2472c971125a20c447f4119864a0464195482b905220ac21245d38ba6257a471c92312c522fe4b482a1007a25b41e183bb0252024c2134117822e109a201c3fd080625ea386c7070e1a1092024c04912c122e605280a7084522861d583a9084522764ae856704ba158a447c55d053521ee0ea81df137619e2435c467073e1172427c84f12d9212e6be88891afd10de451883712dd102e20588bf12d110be21b842f03a51ace16786b2908f2014407897c908717742f1897c8cdf1e3c337481d8df6109240dcdcd08fe373a356cdc51b8e1ab448a896a8fbb26ac0b1469791ae1a5a3ecc88b111e25f2016c02d12b51f4641a883308491f1637e87288f772e2c5ce47af8a3218ea076c0ed12b90f361e6897a8f5b21e4506887c8f5716bc12fc5850afd096e12d825f0ad11ea66d784811b611e9e4d981d48edf25740f980ee8edb07c43414749873e116a39fcced066e33ba39acd7d1afe225444b84308e4f25740ff80ee810703bc4ae40818102020c4ae472199823352387cd3508f234da375cdd10dd503a64ae81f701d11bc64e784588c7f18fc4b246ef873e114a376c96f0dbe0ebc36546a58d4a376a375c6a51bb11abe357896a8dd3220c440897c8dcf24ac493897c8d9721ec4b7423b84761b2a370c92f0b2e21d236ec6450c7d1b36495869512991b2e364896c8d67119c22a46af85ee270c17c46ad9b8a11bc6e346ab92d21ca450787268d531f144be46a59baa120c6eb46a38df61e3435986b08d2f22f437b86968c0b181430184248d4316a447f469f8dfe1f8a34ec59912dd1a5e41888ac8d0705fc0e9416782ce2582340c8110fc519f63a8875312f919de373896e8ceb0efc4e183c08ce71d0c50787408ce31e2440487e88cdf1e3421246698dee229a333c6ff114d122624184888ccb11544b8433f89060cfc244465f84d2098c211450f8862169c36b874880df01bc287896a8b2709cc2c9465992e217dc319c913120118c622285830b6215fa316c1dd136e075a315c3350662109a314c16112c1189e48688cb128d189600488dd12562532310c9711216249c2d5460f8cb21774353460b92c61d443a986130c362434485897d0cb2195c2d345fb8d0a1a1c4be45bf8e8a28343a445b79226245c17945ab920a25c22d4c839107610922d3c7550e9e10c22d2c499030e053c0e945a38e1e235c3a045a188ce114a2cfc96909b61d54396459d9006202c4be459b8f76166a174c7f30fda) (ReplayFast.packedGroup 6 0x1a14003860e85830b243ae8767058225ca368c445105e180c3d546ad8d0e12143fd88cb123e251a278c8e10da1127e4a18772835f127c0d744a7894e2be42788917162113fe25384ff0f522bea234c6ad08d128e63568a38946b28d451c4a659af63632531cd791b1929866bd8d8a94bf35e46c54a5d9aa2359a52dcd511ac9296668987ca94af33ac6804a5599d23402529cceb19fd29466748cfe949f330466b4a4d993232ba525cc9b195d292664c8cb0948f326c6584a458a6a321225fcbfb097d290e5fe84be94832f445f24a3f979e2f9251ecbd117cd14c65d28bb88017002c5ca44a78a62129c56a453195a22ba227ecddf09f914a66ee84fc8a23377c6f144f39bba378a258c4b11701002e258800b170512ce2798b6c896328f428885310a5212cc2588b36947b13cc5b84a3b89e62dba27ecde109f91a966e986a488d3370c2344a399b8211a24f0cdbf13c128de6de89e08d5b36643564a359b2e1ab248acd95122928ce6c989149033364440c4a319aae261e5178d468f9734943e5454b9a46152a387cd210e1e261c697470f8e1e34f2517ca2d145e346c4c38d2a945f1c3c69c4a2d9a0a28ae6788a2999b627be66389a9996e2666650898d9916262e2608c768a6b311c29a452f988a14ba296cc430a59262661f8526898314cc4c4898b187a1304626498b9316316a4c4c98918d112fe60684be8a4b302c2924501981214024c2cc0509ed14ce4c18533130a300c4d48c12930b2634610498397da25d65eb89579782253e5d5894b973625165c4852b96ee144e2458b6689ff2c3c278448b922e122c295851316622c3427f448b89162d6a48bcaf70f532b4457244bd94ca12f22aaca63097913f62aa84fd130a37b227ec4fd1be915562aa87a9130a37aa3d4c4fd1be51ab63d48dad0d5a368a3d4c7a91b6d245648a8dab0d5a368248ac7a91b69206640c8da90d5a367a40cc7a91b651f2e3e589871a651f2e3878d408a97152c4c38d308a971c3c69f45378a6e261c69645378e1e34ea29ac5350a6e130462a45379316318a29ac98918e114be29785350982314a29ac98b18c114be4c48c6e8a5b14b429784c118a114be4c58c5e8a5b262463645278a4e14b42608c4e8a5b262c62e4527931231aa25fc4bf0a4e26a460d4527931a30a2292c54b0a4a26a460c4525931a309a280c5370a0226a460b4501931a309227bc53509ee26a460a44f7931a308a279c4f30a5e12cc59a852689e7122c5af44f189e214b42928501166513c62458b5c897b13dc4ba898309e612f427889988f8f00cc4ad438d9a32345c1c68d1706de34621c6c7f512d50a8640c838d12b9088632186470c9219144a586d90862138c3a28945129d045e0008969054200f408b82208ae725c423d8572822311140a1812502211ac66768cef0f961f1a334c96f0db22452284c0010e0a1b7c35845058886142428244e7917a19a21e1c91112da245c48984e707851d26000895680f3110c04d807900c51ace4b884670e91116e4b882cf08ce1acc4db845a93d31acc4b8425f888a097a366c44300fa018a351c44300d20b4403144a980021a8a004c0090d99091e4b78247095109d61378275099d0b964b882e50af113162a385f1098926b63f089ef0fd1186e0ea89ad03b118664b1861b13d2186222ac97108b626dc22a425b84b6257233ac67512d90266223809888b311644b8445188a225c2513c45b12e118f631e89648c7318e44b246178c2e258a30ac61512c5250630d89628c7718ec4b246378c6e25922ebc5d712bd0bce179896a91cf000435844818902239a428c85112d921de43b896e90ff21fc4b7487990f225ba241c483128121d643a896e90fb21f44b744a3890a128a06ac0d512b514e622385388f631ec44b54625901e1892512c00104411ece3d9896a8e631cc44b4472f8e5e25a21ddc3bb12d9288e222811085e30bc44b542f585ea25aa17bc2f712d50bee17d896a873b11e41ce42f985f225aa2d6c4490b59285e2218062819f033c4ad40d181a2256a069c0d312b50a6614c8968805710f4015416382c6258214bc29712d10986002826094270f0c4b643b9877225b21dfc3bf12d90ef61de896c87830f044b64429890210a20afc15f12c1017e001805e8aff11142bf4193832625920cac19512c906460c889648423001c1084197832e25924efc2a112d10a7e14f896885370a6c4b4485390a625b242ac85512d9173e2e7895e8bab17544af45d18ba2257a42bc85712d91ca63948968929b12144a3472d8e5a25a2482c90512e1241e004894c91ff23fc4b846138c26258a426c84d12d9240e48389709203240c4b8456b920225c2073c0e712b90396072895c88a7114c4b845698ad225722b3c4430a09158e2b1895c8acb15ac4ae45038aca257227cc56712b9129600484a489bb25b446288e3109d00ce019896909ba257a259c50309f22c4c58a8b0b16122b8c4ad80fb12ba2bcc57c8ae709662b342a28ace89f313e457989df12b62b8c57384b3159a028c5674a1183e6077a507c27904fe108a505c9610286049425749ff8fbe28443f249f992ba07fc02080e493e70e8c21149ed8012125425240eb81d625724f1c8ab1426228a4ccc99914ed13e627c8afc88d311a46e549e188d237224efc4f915fd260e4c18aa292eb25d455949dd92ca))) (q (q (ReplayFast.packedGroup 6 0x2e142ee895e94cb23646bb8b1714ca28e45198b498d4a28dc3758b488c6b18dc4fe8634969f12dc4514b4d8de61be421245ed8bda258a55dc8bd15752d2e32385190c7122a637b88a88833105420c86ff168f22d44564ae58cfe258a487c96d121e2b7635e884e801712ec5b28b4700152b6e6a188371a8912ee4af84bb12c5236646c896e897b12f44ad4ac795b625ac5638ae512d10e364ad838d15ba25a25a4cde509f92d1e25984b0968b14f428e8566807307942aa8612805b00e4016802a86cf0d9c1b8897a9687051c0a488a496830ddc1aa4b3f86de0d744d64b3d960219442134b3b925e20c44844b39961603ec5844b37808220444ae4b3586ba0d52599c6bb109d2cc64ae8b2f8a7a15042124b2d884a1f442cc86309657032406282f2954f2a9c4b24b29904e2422126c21b049a140a2b1c5830ba108662b482190ac52c9e016803700552c964b186450b1a24a2463c8c71647102c4b6434b8c260d2c30b4b2188e22c7e22f845c8adf15bc2b6897c957f25a42d38abf08611afe4b485a70d7d2c764b485a708621b04398472f8e5e1cc2466c9690eaa233258dc5230c812c661fd897a958707c45614b179b1235a46b84b158d6a239a0bbcb8502ee2e1a329cbd30ca62f52589cb7512852c362048b0c962311ac2444b0f92c6191c2868b04961b11b42514b07999a338467b4b0592c618544f886168f5f25942d389510f5d129e57184a695ab24444b1455595aa258a25ec555006612f2581cb850bb62e1a580c96b00da0cd4357433d99da0cf46774aff92ba01fc0724afd97522ec257dc75515552be607a895c95ef07dc0eb465597a619545ea4285854e0a143d94af18c760c2431a4aef917a2292576c6b911cd2bae13e827708452ba60bd817d08452b9e2718744919b25a426d88cd15512b4e4b1864515a52b9661c823b18752b86116842295bf00042114add9a2e0dcc68c4adb987208e461d4ad983c607844bd45818b0215fa56bc2a1070616fc271895c9597190c56546bf88621ee435f872f93ca1cba54cc9650c8a2a6256ac58f12bd248e4af81e51246258a569c96303ca24a42c4895e82072c2c58480ff0206109a1a9c35312512b46568895c8daf10c42cd86d70f6d2b460fb80e4959719244be4ac999ca33ea563cc39046e30ea562c1f71587051c0e9421f843e085c2814ac18b4e10c436b874a957f1b04396423d8ba208f42ea4abd916622ec4be4abb83fa229255ccd61156f35d46c34ab58dca235c3a54ab3946a28cc3528a3709e61bac2944ab18c8e10c2557c1f912f52ab65d88bc6955725a426d88bd15531cac503872c954f191c28d863a89af135c2504aa592d222d4551c6c50e5208fc3984aa192da22d440f8a80953f147c2b3440d881a0fe2492c1e103d618b2237c92508de25aa54ec613050a24a2544c7650ec225f2540c96d14f22a224d5c5bf12dd237e54089648ec7114423d89648ebf19fc5498678846f08e411b896a8cc7198c32e86610ec5198e32d86610cc619743af897c8ec71d8c21843b791be10543a043ad875a0edc5134193832626ac0ca4a9b830a060c5144a998b2e18f246dc8db120d2a5e040807b0ac529d62338a748ca325ac119833105f519362d386510c992a561c180a106a91eb63d6896e952716cc2d784248c9f14643278636952313642504837906e25ba547c29b13820a7a546c4490c55097e2d7825e8dbb25942cb86dc951710c42d386d90e952a264b6885710aa1b042c6843087b321541ec884e950f1fbc3fb86e8904b208c4128424950b1aec4734a838cfe16d433c47b98f7225a2540c5190c8e29fe31f89f70c7529f635c850894e3208c538417188f611fc47f416b82d605c43154a7b82f6044253cc885110e10c253bc9110ad51ef64b5896d046a0eec50980930f79267e4b28197133e06623eec9610fba18a253ac46f0ad529ce2da88b7115d29c635e850893e70e844f94a6f92de24bc4b24a6d84522892535c67902fe1a444b24a6992e211ec2288a67830a060c2114a31845a2892517c125144528b605b838306a911be471846f12d9266e2da899a945700bc0a5802a8ffb14ec2b3437386e61ff44b54a2985020a0c211482f905a20bc21247f98bd6258a326c67d0c9a169a363c7130fbd0dbe36387f506de25aa363c7f912d108e611c86c712d1189e67d8cfd0e7e33846618ccc890b1fdc24286870c4d27be03680d4935335646b949999ab235b229bcd491a3a14da4c6ccf31a0d262e2998ce2931333246714987999233724c2cca3197113062608c8c930731e4646497598f2324a4b9c9851311255e5ec8bee929f2f645fa494b975a2f0a4a3cbad179114ae2958b9c928b2da45bf448b89162de24a1cb6916f1245e4708d81146235aa470c8cb146235ba465c8e1119628bc6a548e1930e356a465c8cb0a6e28b468f48cb8ff628ac68447fb8f5628a467a47ab8a6627bc66f45338a6626a466545338a4e266465d452789ee263465244f78982262c64744c1898213dc2938533188113062608c7a89ef1ea427b8983180d1ea6353897517e11a9e32b895717b5195e307894f1789183e307894b175d183e2958945173d14ae289852b1719001e34280070c1e17742d386570d4d144e245851316f512b6221801305ae12b2245c4ff09162daa031c443014a01a40be80628ee7) (ReplayFast.packedGroup 6 0x20b244ac3d11129326e1d082cd045a1d223d8c7b112d5057e0af8960961b17a428385170acd2aa6554896886d70dac5864c998bde160c2d7857e951f2a3c4b44a718efa29c2649c181090e19b40e944ef846e13ba5a8cb51170d251651d8944991f07d4348862c93df27bc4ad4c8d92ba01cc0754c618bd2318231ac63512c9322e389871108493216496890288131024203897a98f7244c4804c798be615aa63bc9710932114a638c8a1144931be2c1861298db1b144b4483f9a1e152a32cc971107e1962635c8371062114a634c14518cf011401540bb8176108a0ccc96503e204940cc4c6581661092631c3a5074e108a4fec96313fa184a01cc9630d12163c4fe8038987330e44b64c618a1630a262fc38506a92cb64ae81f3016e0e1407540b3834205342f38b2c815f02bc05984228147028c4ad499192ba03ac4c880ec94b3296452d436586ca25ea62ecc7518f9312e6258c4d12f5264e4ae80eb1326020a62dc81f11ae29ca62cccf718af2dfc685870e98ab2e144218b8682f32e140bc8b8698a7257402380e88327064c4b24c518d2219e21c9c3930861313e38488110fbd207662284ed0fe22072626cc9d058e327a412c8250d6e239a625cc9f193a0b0c624c99d12d1272e64e89cb193d26364c68536988b1e0c6224c47817a3116167896a903b0b3c4b547018e022072621c97108a6274422c4c1392c2051c6094c418a92151c3e84c3f8b7620d44514c3d81f6256a237c46f12c530ee4ae81f301d513ae46b84ea9873163c45b884e93fb27f43084c37823a109a61ac965177a270c5e38bdc89ff256c57184fe986728cc55ccb7b157130c66c38a32985f1fc44b44c2d92c619145824c2b8f0e1e2c2124c298f1614842b34c2792da24445b44c2582a20034139802f0ca93086017829897c7150c6104b1987fe2c6208dc0c70192046c2be49a597c626945de8bc698470b3c23d886a83b7076c4d181d290fb29e443e4c218f1220344ff4c1f848a0b345184b598efe2d6232ac423117200aa329c6530caa10c260ec0af1831306e2f586a0879b35f46bf88fd07992fb65e9865d17a926fe5f687de853b25a414e89bf0535223e4b48401111d16462c8895e983301ec50b4bfd813602742114895879e25bc213889517f9305e1b4897a982b2dec6b04c13882a12ba608c9bf05ed303e2a48547084926864b58233132d039e07289a101cd27161b787f105ed08ee19589c5065108de11b823b12d1265e4b582fb132e0bd2606c125031d2b564b58c0d046a2b544b64c0d92d60db417d4c0b86de1f82604c07f065501be037895a980f17cc4898908980b17fc4978908911f25a4133888e84731ae411c84ab12d1045608a895f12c619fc2f98c039226184a5fec00308612fee4b4896d046a22fa5fac6e311cd2fc64888908899f133c4048bed8e162602416c82d17d92fbe4b08163132205925f6c6fb15092fa61b68bc297cf22f44574b3392da10944178b3294df0dbc3f882f280bb01740888a6e97cb07d431e4bd997b2258a57cc821125a2422369c54315f2256a254c6d309512f6e03f80e697b317cc4bf4bd78a9219ba2a2c0d10052046421340a3814615144ae4a9f9912329c654899d18ea260a2f6c53d153d06062f6818112c9034e49788fe81a32574079807501d5014e068805301a510361fd840c97a325c40bf8578979f0b2c055837f16692f2648885b7178b08d44b64bc392d208d420082989783257427c89eb0ac92ee64b4822f13bd2ebe07b80f912f52eb609584269757257c2c788b70ba12ea63848b8c973f01f435146ef92e2119c37746a192e224bc35044ff894e13fc59c8af2973b14fc2d98b9b89ca2a425cac96d0d7613724e3c969052e271c14f49cd92d60bc44e682f2971b20442a187de86830dbc15083410fd12e2e2248430971308dc4b44b8384762d344734ab391b22aca470c38d15b612f456384bb11c129661c68a588a6f2b6c1c68536919712ec56d838d097a2b1c4658d728e1f0e343874a3b897628ea4b9cac712e514b6563852c8d4f12ec25e86a717e914be563852e948b2b1c52244b3897612ca258c4bb096114ce25e8ac7097614cc66e44f789762b1c25e84f6898312f425d8ac70981195e25d84bd0cad1eae25e8ac709761eaa293c4bd09762b1c2938cb8891712f425d848a8f5312ec25e87a8970312f425d86a717dd14ae25d84bd0a55144e25d84bd0a2513fe25d84bd09fd129e25d84bd094d183e25d84bd0c1e2f22298c00b0a61262e25d8ac7097a262a51ac8d9146911a646c84689473236451c491591b22452519c8d91465297656d8a5c94b72b6c52d454b871a152a3e5c38d1a2a1f2a5bfcadb1a992dee56d8d4e847708e411d896a96f314f43c787de96ef05040a2842296e725ac11a835b05960bca4d3c1db134e07720a7c14f02a2108a330c9a5174e2ec232ec6610cba10c2503c96f086229e436c86ca8f671b7c57647b18f62281c3d949af92ba0284075415f82be26bc0b34b71993a0b0464f4b6f92d20ae4018829e80df01bc4b14b6d84d609c42114b6b92d60d743574b69904229e442a490f905e243c2124b67828e07c40ed4b6383e6027c0ec4b61897a12ec5ba852a96bf0ad415b897a96bb1c2c5adc8090fd52d663f887e096af137c26a84a096ab17ac2f9896503022d4e0f881dc96a3)) (q (ReplayFast.packedGroup 6 0x2e8265fcc81197d366e25b88ae9b331b6454589e70e8d365e2a885530e8136563e8859910e9364e40a8d9189ca1d0266fc49119bd36364b8845f08e2289a6c5c6e510fd26d64b88a27136a114a558c6451561337e30b861908de337a511c5910c25149e2c886108243048451144f7972e320456684f7130a356c2934b49903628e45a44d81859e32ba6bdc62b12d535e60b6816489bf204438487e289af137c26b494f929e140263cc971122231e214fc969084e1574111829e9ae722dc4554d6f99ea1dfc17c4d6d8122267a6b5c9e512d104ae09580d7084d359e3488d658bca2a0a02cc5931a09012e02c804b186d358e1c384a49ac31e343af4c7b92e21dfc63d4d5b9396322240dc81b12de373449c8dce9037206c4b249a5979a26926acc971106224120b6c16b02da036a6abc46712e211bc53a8a2112010d4e1ca83529733192c0d48964972f2e5c0c08b988cc325945df8bcb0cc135464b882dd08f6349a6a7c971092e0b543774d2792e2349c2284d4d982a35d26a5c7050e1610926a4c971073e351e4b8847b13d130861b68c2085470db415144ab92da08d42554d459306350e4ab8972911f25a42138031111d35064b682351a81018e03e82d100c535062338a129a7f108c45c85610d9934f604680d7133d34ee11a89de854700c41514d39930e263217ec62b059e0bf269bcbd3034a2f5269ac49d1345144e566895d15ea2ce42894d33884a30ac4734d3188f62772567c4ff159b2b340518ace918f2ecc5e388c6999301fc6644d2f8e1e3252696c467073e1bbc4da8a269a5720fc6194d298dfa1c0c2124d2793b2115a692c5ef0be21092691c5230f6d0d7e2dd857e86af0d5c1af4b8b86761f245c54d21993a23bc64f4d1f8a022f745f94d1d993a328464f4d1b859a108a68cc095084d274e5978c4e9207240c47f434b93a60d2a02bc2f300ae0bea280cbff0a0125ce5ff89728a4b2ffc2924a4397fe290a25fcbff097d13de5ff84f689832ffc260452797fe149a68bc0490e8d240e50089029a2b060425c863312c5344e4b584270c5608bc17c4b8b9716109a688cd110cba19144cf4d1188621974323899e848309045124d0f86de1c244d6895b0efe34361b6896a9a1720c4684c8d7115934164f9840107f11d160248045166e1d120e9c1f103a502d605a80410055340624c89a299ff15843324c3b92ba01fc61d4cf585a61e0c4b54cf3809212ba678c35b05960d52675c66f088a2d2a319c9710efe18ca674c95d008e2b425f2c9710f1223fa57ecbe1134a270c57e469d88f61a744b24aa992ba011c06e484183ae1e9c5f247b992d2169c3dc84db1551102e2058841106e0eea5b3c65d12c5268e5b389a3158517865c285e1170d338e64e8767193d231e5ef8ba712950e4e11e83930ba9101620288c712d127963f886f50fd126666c18d85109635544cc48959afa35fc44b88948baf175c4f285d499bf0eec2c8c59112c533760a6813f0a92133a66dc0050861335e4b281f3032a022c0c74cd5818e032414c4ccb92da12ac20080938126284a664c1f3031d331e0a4876c998301cc4c94cbb8e2628f265cc6ff0fe226b265bc5f70bf2109260bc95d013e256a1bac375182d32d62cc857e99671bfc5ac4b3b8bd62cea338c7090ce128f62a08a3c99631c242664caf92e2290447f4c8788de119c4824c83881625b445b895e980325741c280430056031c2614bff98021a245ff44b189622dd45be4c81996a32cc169878312d522566be88951afd287646b896e909b25b42c786c50aef213450e884e8ae315c42bb843085df095c1778424885b11bc216890498170d746054bab86aa0d8c1ac897a941301b4067805905f121464af867f175514fe4b688511412215229dc53b0a7e109260dc97d0c92246c30b4b93915a27ec4514b89893a051c0ef4b7f92d20d6c11a803c926712e46318a228f4f1e9c0eb49079266241a5bdc92f0bd62444594434b869610c25b4c965125e17ac54c8ab10c792d4e00081ab09722ba44b88c1b12c92a36051866f0fbd2a060fa81f10c751f0e67b8cf90f8233644c346a98f861aa2520c2d30efe25aa1afc35f12f505d66c1891482db05b40ba862a947b1e2440687de9373290451e8bd317aa2f2c5df89b917792976631846708a9296e16982cb13fd28164b1891115390fb642783ed10a5238e4b8856b140a240a364c14716a5131e540896d14f2238c4fa892110a6131c3648431151a0bea2b1c95f087a00ac21280330ac5193e43189650dd229e4433864e8f971f2c52e452d8f96296a280c5010a5912c62588b9294bb2dec52e454b96f6358a29ac54b19e63432297c52f158e14d46434b318a5e320a387c52f1901152e3878b7e817734442a540b9817202ea344c95f0d12258a056cc0f015a075c0fb8b308beb17d42da867f14d5209636a8824907b06c441e870d17062e244734b4b941e108c4f98c1e921f2da44b646ed921e25b21d7c3af0dbe1bb44fb887e95ab1dfc60344eb89d625ba35ec46f15a908e635e823880bb019402e47b3969625922aac6f30f6507960f285550ba12b5e1bf8ad692771004205895f0b6a24ea3b1c5f312e217d42f28762994b17c428587fc94fb1df453e4ca38be6258a515c273145512b600684ac816706c405945ed8f1617b2650c75d11de1d9c5c5482d8f1a) (ReplayFast.packedGroup 6 0x32a6286851b0a71309625389429803325454fccab1721236646c8cf7153e361a4c1cca71952338c4c18bed1a8524ce639893297f320244f24a0999ce33ea49ac07f132124ce4ba899d194d236e2c883b884fb24d446d40a9815209f4600401792b628244b54013802e004c499482582b606ac4124a438022003c612452f948614ba25fc4bf0a5d29165218a44974712fc52245118d4a1442279c6a509e5293e65f8a4e974332fc6694b91997e3342258c4b1174514965fc852492732e445d0447f92de24e423f89649a7f2ba469f4dab893636aa52eca5d12e12d4e0ad8b5294d706045354d3191ae373a696cd3112c930866108968973b34b44b8483d835620f25c1c1ab03622e0a1d7c3af12dd1be63c08df480e31be45ce405d80e20172095c05b02550bbe10a82ee92e738444b94e2587920f2c2be4d298fa234a21dcc3b912d92d6e3f88b5a9b9325745d78dc912f526be4ae8baf135d224e4498d7e963724dc2cc8b1a898715f42614e239a8a361a5ddc96512ba07fc03f8bbb1a612e065c089729c43259423d81949a8b35146be4e1f8e12228a70ec5e50cf137be0c7804f032d253e5ee894e8d4f37bc46345018d4e140270dc8091569364e3728d929c33119c6214e17901a36ca694cd291b5e109270acc631369384e3dd89469c232e9c5c04e0f8fe21bfc3f44e0d901a2cbc3f24e0b903e25b265ec45f175d32a66548cbc93b3126c4ec4e038a8e322a6f7ce0317b9040e5858b091bde040a704c7ed100a1fa2703c8df153210c260dcc1b12c538164b882dd1a4d37c66f8895c9c07270c5df4e01916a259e40f88aa879f35f46bf873507a20f3c4b34dff81ce25726dfcdbf12b90f4e4b786d907a621fa6d3c6d91b4d37f65e9866317a92e5e0d28b96821f25c416e8d5114d206140874a0792e205fc24d8d2681cf01fc0ff80e6840708241018207140d2c1e5838c5683532f4c5ea81a9034a157240dc83f182a206a6fdc54b1ae927661bf82651b810ee61df89d9077128de64e8c9f19c628da54fcd75017630524e5ccbd13962a7a6fccc91194d341e683895c9bef1fc437f87e087a70f741e94bf797ee149225ec4bd12852e3e5c78ba09beb142c6f44ca7994e32f26f9c971122617e42b54df183fe13a26f7c4490ae137b628b85049bd71fc460784ec8993132453c4de98bd22d126f3c2b304c1378e09289dc9a8b375c6bf43258f762eca124c119064a19dc1244b8b8816229a4f0c7bb1295225e6768cef067a2e2a3d6c597112e1eb2375c9e10dd526166a2898492af255c4b989831a3a26125c5c7cd17152d2660a8dbb169137866ae8ce118b12fce5f985009bbf01fc66b4b499aea361c5198b489bbb25c465b86329bb701fc4fc4dd9848a28925a3c81f168d1ea63d48972956f297c60a8ab711b1375e1e783d1084d375640f88d7168d374e6078cb0935324544d48d829ba301d44c84a2b80820274515453b8a76109427284a09b9f20c46e54dcd906615526e5c5b517cd37260f784c29b8f25bc2cb889710ed37162c48618922f245c2114dc392262cea6e0c2dd06c202ac1aa4dbf80fe039a6dec04901b9227e44f8c410fc136de40487090fd136d633f89629b671fc437f87ea923f247c48d897c994b109428fc51f1949301e418892d180d36c64c189849b5f1ae45fa4dad8156027c0518c4f12b936ae16e8361145936a610787d0929b1a1c4a6447988f22b626d3c75d13cd36962f385e908490a664b4836105311b0e36188589b47039c4ae40c1818202fc14c4d938e1a364a6d0c97105aa34b24bcc963124225e25cccbd317322f526cfc14d1565367638488ae9b3316442e84cc99992259269cccd91a711b5636a8b149b2b0b741b08a9497cf1bdc5f34a2394260efc2378a228af30b742bc4c819902258a539c81f14e5341e5d780dc990324842c789fc95b727dc56d4bff8e1220443f34bbb82b203920baca5f182a05d25d2c91516912e5e5cc842696c30cf4213833b99da0cec6774b1f916a1bdc4574adb8406081c56641759aea35746c38d7102ea2d22487c1e9040a2b322c6c96d03d208142c6890e87a70f4c4f34ad78ece2b5a566c96f14f221fc3d686d90b2e10c21ebc44708610a161eb828508612b1e6cc843088e711cc58f44c189822612449c88d112625f2559c96f1b2a109253ec83314f9279e3a389e70e9529966678ce0946f1d74218435783d6075a096c96906ae25ec4ef812d06a912ee4c684bb0e7e330a123c67712de1b2c4fb82469333191c3228acb0eb610c248bc5610e911fee4b78d691ae2266229bca370dd511664b8845f08e6116227fc45f08c625ea25ecacd09fd12ee6408acd172e2ffc29b8ac7097a12ec3fd8d069037206c53248e1972e2b345b048d990362aca40ccb97159a32045ff88e0871b32045cb8acd17fe236425d8adb071a2b1c25e89171031232e6408b97159a2ffc465498599022612353cacd172e1a9a527cc81149d1c8664087208a6732045668b9717fe14ca260cacd172e130232bcacd172e195a3d5cc81172e2b345ff87aa89172b3424547a9959a2e5c3d44b81959a2e5c5c0452b959a2e5c29544a7959a129a3ddcb970f75183e5cb8acd0c1d14c65cb853080172e5c0058ba51775262e6408b97159a2ffc4c546a590361a92375c81b0dd532f66408cbc97472e5c5d14ba1972e)))) (q (q (q (ReplayFast.packedGroup 6 0xc4e03d8a0e81bf037c4b8896312de1dfc5ac42bd8dea2d6a06fc95b01be0af44b185e51b7e259215ec14701be39a41cf8415057a1e0c16e89630bde17c4189896908020fe424c432d824a23b2189c7f10e0226b215ec0df1cd20e7c4b18763093105a62ba8d2881bf256c1d9895d013e16d415e8e69073e105419682bd02d2258c33f83fd0766257402388bd01be0ecc1c4895c81bf2b4462980df062620ea196c96908020fe424c4313810213143f88047082a207418982b10566399435c8c0f0ac611142b042bd82d2052c0a1856083670f141e48bae82d305a44b48e69080210541cf814707f212620b4c3b312ba027c1fe83b312ba011c1c98e6903661054415814715a2314c0b480f701f2037c30e883b04860ac408e82bd065a11dc27f416992ba011c1cf841515a2314c07b80f901be05a42be873104860ac408e8129065a284c2388477163120ee4ae8047082a130a30ec77517f105a630e83bd011e021c0b4482b87660e244ae409381260eea398c77517f1187604b808d02d115fe2d48cb487fb0ecc4ae8047070a0284629814715a2037c16e8e69073e125c20a83f9080225a4206895d01ee02841c28cff175625bc6988d8c87cf162430e43b3876612621eec83b0afd0ece1d985431cd20e7c20a85b512c619fc70e8e5b14d62594200896907fa37da1d9c5431cd20e7c20a84970b6a0b744b1867f028e38740558a6b0cf210344b2887b03ea11cc0f08cff06fe2eaa1c9c5b50932256c4b1858f082a39a41cf88b70cfe174449083b3028e0fe420089690d8a1fc426c86ff0e620f9c11e83dd0726143430e8dbf12c90f9e42c882b0a1625e21d9c963124219fc734839f082a150c70e8e5b0bea19e44b2840107661a344b7896907fa310c40f86c50d5a0f9c5944e5583ea395204ec09d005539a64b78e4d12d938763488e1c952f150c6b342db952e1a8a13bc2db04ed0ff63bf82e4856f0ff415b898e9ccf048c2134e65808e0e245014e638a1625e2557c1eb155d30be38a8267185e1fa2551caa312d13986490884c9cbf2b640ef439192c616242ea83910c3139762c48cd08b33166464c4db396be100c4ef4d6387262152674c9710be618ca426c96d118a2132539cc8b14e532ce0c0856a994b11f46b141b3836625c44b7877f12c62d664b885f31226338a1f3c969117a25a43f88db30dfe201c39888af07ce1b9a4e0c147093a0fe244fc16f084d213e4b6866b916e209c42741b38b6a06cc133889f12b619ac6df827b0a860e7c13389690fe21c544d68b590f0638dc5e8466b92c619fc0d9827b04ce25a44ad89650bca1c544e0895d071208dc3f8872f013e33a4040896f12a21cec53f866b0179004e089811f002527062f285430d2219e244fc96912c625b449088c5109a25ba0d9c1b309311cde45988ae876320446a580bc8367258c11b81b3106e0e7c4b689210b1e22dc42741b38366258c11b8737082a06cc4b1823712de32942a185b50cfe396c4e083b112d237dc6598a6b0f0631da39bce5d12de051c11b841507f210144e089690fe2256c39b8dbf12ca02cc44f4e5d92c632944b741b392c608dc0d98837073e25b4490858f116e213a0d9c37f05ba258c11b84150b6a397420a89630cfe0b743b185431cb60dfc11b896f194a0fec4ad8a6b0156051c43d81e103662c8467f8baa9cbb25740238e5d12de051c20683f9080a0ffc4e083b112b636fc6fa80a112ca0d6405984d31b86363451384771b9139764b18ca512dd396e1fc8146994b25b445b89210b1e15da630c54718c131be2f78c6e91cf15d4652489f89a637dc44f88e69c97052c7254e5992d20ac437a87570e5d395e046809717dd1cbe39789689cab049c2574e5396ca2c4a473c5490a8e303c0708c8b11cd36fe4ae804703fe36fa501ce5312d118de31b863914062592729c2b10dea1d5c398458b92da162c44388529ca313945484e4f96ae1092726c70918b5286623b897a89a725a450c878101c21c0426944c99102220c2644cff88ee358a589c945162624e2660c47b19fd130e4ae8089098516564ae80f3198116062ca85809b7f25741c48dbe9c97050c2114e4986fe0d526cdc6f7116a207c6cd4adb974e2ec456d89629c8f20e42aa4ce3920228842b54c8d92ba03cc6464a4992ba02844ae81ff00fe0e0c2a24653991229345248c9d193e338c64a875d0e1e194c722cbdd0a49390e41b88a293ef21fc4fb86ca98031c3c6004e33896e38ca101c96f103e080a53fca7f12c939064b885ff125e3562289c95b15c6144a71fccab149d38f666189869c77350c4e18962897714cc25d4e39933a31d25c5cb8b114538de24c877f12e131b6636872884ef09dc6ec473792d21bd439b8730933332244ce8db08817018420547598eb2266271ac26f1b2930d65d88c348a23144427e4e338dfe229a70bc5431c2d38c623d856108b938be02483b69c5b16a46024e2b85020d4425c8b8891b314b46708a5f11b138a632e86149c4f14942974e118b4e2a2c27185be817733dc05d40b981721db26fac0a118bd378e5988c949b9f33e405d4079830a01e260cc5611831245e4508916981311ec6044cd392ca11ec0c18de299a31794558861895b7251c353461d8bca2ac430e452992de24b46c544f389e614a2101c96f15b6080a65fcc3517e515c658585711611) (ReplayFast.packedGroup 6 0x1b86736896c8c071b844b743dd8c060f72415c8231055286e4118b44856f099c15b42bd8eea0af2009c00f00251de63bb8dae8de31de4603456b92e21bc422842d992e2241450d856a80f30b6403c409980da0262300c78f0c011d2617087488ab707d42ad4d518f0a391a28fc77b0a3d32166428970998f007400c817694d3008400f8176821f25bc6ea896904e20d3c1a6826b1d3229a441b8971021e25841a888d7198e0d3c74c8e911aa225b438a8c5b12bd331e6638e1e9d33043c4af8e6512dd37560878dd512be39944b74dd59d22043c1a787151aa225b46ea896e9d2f204c46a80089d2b320c4524e91821e25bc0bf89711cca257a6edc837030211bc21a87e09537376c4ae4935926a2572426c8070cde1f843f587ef0d35043e4b0834f06a20a041418e9304de25a41418281069e0d341a88e9112e229a40878a9b114225c423d845712c63a54237896f109a257a74ac96b173e256a749cae915852c7e46b8b1e9d23257c137896f1a6225a2747c46f1679366e46b8d9a9d1b11fc23d8c7a8c17258c2c18cb70c153a2e493862118462b544b54847908e16fa5adc77516b5254e23f8952926724cc4b44e89880200f273fce7f12d53a1e10c84309a33059401a8d1899c7338c4b84223844609025d2cdb917493a166b48d5f0ff635c46c48ba49d0708dc1794e818f8e0a6a73fc22905e539f6024816293df03cc4f7472f846e1cba578c96b06ba01a417948f392ba20540fa81f111e62bc42874d9391ae364a70bc22d077908463ba8e1681fb07bc07e82109ccf1f740b2803f1ccd39ee46b881f172539e60188296821308b408481169ccb20c4732403582ca00d42574e778a86204405e4e7591ae310470f48a5914a229a454c837073e28744544e73916e257a738c069183902be25c80af158931c6638842280f301a403c4bd980de2f62737c96b06da00c46894e6d8b1e244442a4d3b92d2100469d4a0792e20b745034e6b92ca2b2c2f28a7e95df16d45774a5799ce295c52c8a5f146a144429b8a331b0e35d460a883f0e7e33ea731ce6312c539a64b582cd04520be2732c8d716471c245c948c991922c8a730c2a107061f8a5a2c6bb17e918063008b44865319dc37283289cb725c42f5892f0b5538764ae80f906f603aa1eec5af07b9374603782f69ae7183c5f94c0392c619fc6014cf999f2315a694cd4b171932d60918165012a267a0c9c96500fe064a5f8c5f317e132be1b784ec98db25b411a8cca9807300c4b14c67900e25f21f9c77f12d608cc1f94c2f92ba2ff4211804101b92ee64b482b3102202f43f1896b06de2ee2608c0490e812fe62a4854717c91a5634a862497d32ea42dd85bd0cdd2f962d484250cde14225e6c66f16f520be488882f1211285e03d8a169703015c45f4af992221e2457c4b298d26189257ec95d12ca01fc0ff873b0a890d4e54e835308612aae33388a5943e22923b4c9690dea1ee225ac03309b217121fec3fd0ed212d23a4c3a90e912a165bb8c6685eb25ac60882f494eb2ec43308bcd15f929ae00f801900ea18ac195499990121c24372874092f3121c6b94901884a2cbc54848ed828e2aec4af4099866a01d4079809891cb126448046a78e1a14ea307cacf14762df45c78bb30c1e1a9c4b1489f86ba37d2264c95d14f2132427184f8912725740798dd090f72efc5c04505912635f212ec25d0a0920ee639899890571b7c54247e192e219bc2b5476b92c6142c6404177970a2e1c4b08177113d156e040855b01c9035e06b808d03211cee4b2812313b9034e4b885ff01a51cc6043808f17dd17c64b4835b1785046603f81188adb25c43c488e486e70e7c4b8896f07e2256c2e283731a62257a2b2c971125a2f921f9ca410662265a1d0c62b132d0dce1cf897112b60fcc1d183a107de22e41b986b912c10dce4b083a30742256c1cf89710aca0d741f885c50dfe0dcc4b783f3106e17c44ad839f12e20fc42e286ff12de20dc221856d0f1a257c45e81fd11ae22ba2f8c9f30caa257c59b88bd0fc61fa446b82590f1a07f4457456592be256c2f8896112de235c2b2456d92e223fc497806312c915961cf897107e2171437f88bd07de0fcc1d183a111721ae44b78837115e16c42dc866f11fe29d42b283a3074222e41f885c512de0fcc16889f30caa319c0248b37008219cc52d895d0dbe2cba2b2c927125e24ac4b2806313e619546338b2700922cdc020874512c619cc4ae8753090a18cc3a886df12fa2cf40fe8b2f0892169c2b685150ac91ae60c081d30ff2259230ec32b05421d022f8c95b12be0e7c4b883f10b8a34c44b745c597d225a22e1c2d5195d0c4e27687e904f31c1460740df81be099c4b4896304f220dc674839f083a25ba13cc96312de170c06f826704f625a438a87f104f21f8461783130d721cec39745c392e21dfc5ac4575922638b22b1c5c50b861ca220ece6112d909e606f827904fe1e0c3bf856301be09ec3c0877d15261dfc3c1826712d2258c356895b0cfe09e413f8715082a17941898147017a387433c82a1093212e463b895d1b7e07d420e845108de011c04f8da303be11fc58784c31caa020456980050c7210c425a8aaa8ac7259453484988627150c2b1854312ba011c0518c0f15a211141894563871225721fecacb0ed612d21d9c5431c390e4e4b488c518d9)) (q (ReplayFast.packedGroup 6 0xc2449444f9913a13e4127843096c707dc0a3809f16bb078c0ef4b5b92ca04946964b4f92d611bc4888bc513992d366ad8ca6965b15944b7434386860dbc4d641f39922329c0f98c9e94af2e6452b4aed8aa216fa573c0a101461f7a563cc63084615841158dd8954f235c4b74a85834a18621c9c4d90725296e4b8882118f1295e4e18bed12ca000c69b8426947b25b440f8c38940304fc3808e3293ef037c4d149ed9562166c654843093c7143429c477990661de24cac6ff11e5264e28d87bf0f6d1ebe46f8a990f5e2b1a4bdc0a7005e2a12498c96102ca26540b348f38b6a229244fc8dd03fa227c38988a491bb20cc38888ac913f07f43e888aa912310f42118961028228ba434c95d0a46203434885430ad10f5e58183d702ed21062ff8c508ff312e422e47d580de27323b6c7110e2637723aec4870b6a25840f881dc8e3b27dc4b746a99c4a2eba338c17f12c62e9c61a464d83c6128a312c95f12da163c45b834703fa358a2edc8090eea383a2eccaa70b4d16b623f89310ad5165e6158a1a8a1f2ac44b144e192e212e437744d580760372219c26f13810f661c589ec876f103c209897a87331d542df439783ee0b3c24c83830a562cd21bfc46f086624121a6c75515cd0d1e4b6858f116e0f6210acc83114a22bc2008e0a8427135427084a081d32d3457640298f12202438580e900521faa05bca6916e100a641880e9005225a43858215053609d41b786e51012235c4578405016e084a14dc8310513235c45142158b72257a109c9690e821d3425082bb1d01041e0ad813f1062235c5a740b7805203a40a6813f099e25a413a849d009213944b0895d145a257405b8347062a2b42074c0290e1610f40ad814d01461524597820f042a03a41b78106841b24b46428a0111fd07ce65389830eba3272083c95b12d21b9440487891062235c4cc88a3115e1d3413382bb080a0a6c4c78e7312da08d4115896b1a2a041c4ae878900fe07cc4c98963018e244c1448b62820f25946e1896281d305340ad8b2f12ba15244ad8215041e028c01489690e161b944048789087a03a4338826f06c2127441888d7133222bc3a68c5f0576101414d898f1ce6041c4b6823512d63454106896500fe2d8c0638b2c841b370c4b1402991ae1e244048029069a0dfc4b2821312b61c2c372892d027e053428784cf0fd2083c10687f70fde1d343a087550e9e1c6c1cb814712c10e5e4b081f7076e011c2e183970c4a1fe41cc809f0712156a1ccc6391562258a1cbc1f7008e170c2cb89650dca07dc023892d0f123954314839912be1d4c2d3864d0bb616b41cb85d90b12258a2d6c97d112216b42c489628b87049c60945978e9e1d545b4896287331d4c4b288090b2e0e641cb85d28b2f146c35487b68a1f1e244048029042a1b1a1a6c8310d8e235c1a6437f8052256c46b870b0dca202409f814d147a133c10787411b7e25821a6c21513c50a9e5cf8b4a851312646424281999a295a109c029197625720ebc73f19ed00a63c4880900521c2c3f5821511ae20c45f3895e81d31c2c41888d70fd6085445140298e161b9440482130fe225ac4ad8a5b0e3a12744ad80ab0fe21c2c21e828904f60d24140834d12c2051c35c802900921394568895d01d207dc4b181d7061e2be40628b6b12d900a64ad80ab093a3a4c4b281470d721d543f887f706de1b94404892d0f121d0446e80290a3623cc3db81db054e12e431c886911fd00a64b2874f0eaa02ac49684310c9a11242cb863d0c7221040fa80810a46257c49e8ad300523a3c4b6428992c21d5438e849d12b602ac3f8896b0faa0dbc38586e5101224b43c481470d720a2424e87f112d61f541b7889e85132574272883111fe170c3b6835512ca258c2918bc106fe1edc07782890a1d296e40486e514b612743858bcf11ae1d2a109cd0b1062235c38d88a304261d3252dc70b04f628743a5471d90621c7244fca5b14591c7638585490f122d742de86e51012056c09f814d1cda1e24496870b0a922d6c5ae836f1b3625b44b589630be6321c66e85c30ca223fc2de880902b604fc0a68e4712b61c2c0ad813f0e4a1c741058dd5113e16fa723c53b0a921c2c5ad878916ba16f44b0843d125a258c2f988ff1b3625b44ad896b19ba391c64385c31d2201a4050836f1cce0bec116842312be39940fb8e4b01ba004c2be4e918a92256c3858b5b02b604fc0a68b6b1d2213644af4e918a76399a736c95d0a76139438e88d70e99227e24b827b113d399e4b081f707060c3c6d14d9b82b604fc6cd4e478e161524024878916ba1b9440484a10e3a235c3a64e338b662a42715c971104e25626eac8d71c6537060938d2c96ff037c4af489f85aa227a004c8dd00112cde0248b370e81205e4b4826f16fd002640b80088be325a413785f09b6716d44af4a1988e228626d7c46f08ce1f8228ac5070a2a159a6bdc01f003229043bf8d7b0475364e1038205167215c44ae4d73893221aa678c38319e123ce0fb88f28fff12c45b284b28f2325ac4ad896906da1ffa169c96b05a61e42086c2671b65042608681089203399c4b046a78e022402295c2831c55140629585008c1f12dc353452b8a56183a542c011150915fe0a6857e99a314ac6b943918722257a660ccc112e1301e668896297b3126c6e04b45827e364a572cae517b1) (ReplayFast.packedGroup 6 0x1f7c3898711002e25b44b780a704ba259405281d10392349457c82a912b602ac00b896d12de027c4ae880d01460a1c3ef87110e26349457c881f18f209744b280a503a2072423d856a855325ac47384450ae50a1e12e8965014a07440e4878905c90a0626b8aa0841b08344b8425d84ba027c4ad425d856625ac3ba82a90502005c4b680a312ba21a43488523101a08642cd896f126e1edc36d828708622c6c320825d10e229cc4af42b3802e25b44b7881f0566235c4b742b38392074405285ad056625bc372887e856725bc15981c903a202942d682a90502005c4b680a3110a0c9c04f895a864f257434885230c760a1e4ae85230d220a1a178c21d0e950ace154801712da0acc4b78af912c50ace0e481d1014a25c423d856a850f21a440682871d0d0aa62f28962853701bc4a0428192b6027c4ae80ab01460a043c48c4e85030a044ad80ab014a005c4b681d10392028c14d88d712dd0a6e14d8cb112d50a6e2b5896f08fe221c6c54281802e25b440f896e839b258c2f9892883831094380859683771b042184199882e1292052c963033220dc052866d02c225ba0d4c85713ea214a0ccc0a50be625c41d583a91172256a052c83712b6029c055809f014a06644b7816112ba16ec2de8c2b1751066645088370aca25ba0b0c8d71c3d005e00b80ab12b5041e23f842c802f005c4ae809f12b5021e384829a802f005c0438971074a0e9c45c895a810f25bc00b895b014e02944f98086820b049c64c40878e12041a01acd3713762fb200bc01712ba027c4ad402592c218ac01a803b082605b40af4017804a005c043810512de257c4b4826710621c5450e8b92820b021c0128969002e1c541a8810512de041c13688b912b5041e5f4829a820b204405180170e2a0d4404387e306de2e343c68025039a0724222866f12de139408385bf12be03fc22289691cee25ac11a8b8d14822de454988410a7625944ad87c702262c0447789c6810f005c38a81d10392028c082881112e20484043410586a2005a012c01706a20092046c8390dbe2e0a012c0170e2a0a040e88cf5004a1d8c4b1402592c607240e8808d12d604ac012896f002e1c540e080a302c21fbc3e7895b013e2574082806f12be1a543c6878f0cfe1d7c038868d130216a40cc814d0c1506661c38583193216fc474869b1282049c27188d30375041667a816106de1f3c4ad809f12ba02340e481d112d604ac3c7802512de005c38a80a3033226042d48445117204142db895d0f1a1e3c46b834d12be19fc5498583153a06a2140cb8d182d06ee1e98d1083531604545419980e2257a0b0c0a30d02257404f895a811b005c38a8e7712ba027c4ad4025804a257404f895a804b20444b78017004a07440e481c10146256c04f80a512ba257c38a80bd12d627fc067808d19d603fc2d98715017a25ac4ff808d13922d2c6758841152202fc4b2412b9c3225c207fc67f12c5033e45e8994817f0124505408d92e2311c05e86ef12d5021e4b58c470b41005e00b895d013e256a028c969046a277c69d8e94802f0c9c4b581d10392005c4b884671885005e4ad8017064e25ac0e481c1014602ac26f8ba917d21c241b78a410f1e1e34580896f1062235c14d88af19060144384832712d61c9438d860f13ce111433b8a31117101464b48bc312be02fc7378e7312c6359c69e896112ca19d4025c1231ad9005e193896b03a20724051895b014e029400b896f12c6307c21184450be63a5c41886ff12be16d457788bd090a359c54188af12ca1a3446782d900963a2c426897c809716f44af88bd0cfe224426c8d98802f258c00b832712d6256c4af85b512d20db411a8b6f037607441b580ab039a07240e080a30be6359c33f8a8312c225942a8855300962594193896b046a07340e4811311720b346ec404b809611145178591011a02fc3e38851109217445468c831136263c6d782a90aba0bc409580510331012e4ad832712d625a41b6823516de06ec45c804b010e0a7a046c95b12d20db4547855d010f03fc03680ce802f0c9c4b5895f0b6a07340e080a3002e1f1c4b18d670cfe21444b089650352023404381230cea24c464181608353256c4b1804b002d05860b785d280970c9c4b589690be602fc1b6823516de012c31586af1482355c4b7404b817e273200bc96312d2256c193896b06da2a3c585895f046a2b8c0e681c90382028c0dd85f31ace25945df8017064e33144b489cf159e28ec258800b013e2bcc7298bb7137231d44b58b6511c22ecc4d28a45118e14943878a4b0e420db454781a916ea0acc2e28d8f12be08d45b780ab1a0607340e08ae500da2e9c6aa8d450aba05dc3d4808d010e140463f8975077a0584653846717220a0200bc0cf002e25944b08123126202544cf40178aba012c00b82f11482355c4b7490182da240216cc467059e0b625cfc401082a0fe216cc47b08b90aa611a8a13078635042358c8705b211fc1544087811e021c498408d812e023449842819ad236e41404b6b8aba34ea5b4c5a904191a0637a8680870f31bc4b14227844e0902193c95b0156027c090895c855325942ae8077032a067c02d8b5f194a0e1c154832682431c2473b411382260482424c71309410c2609f814d1a9620243a042ff85fe0c2227ac2370b22212427a896c913b25ac2338b3c8613))) (q (q (ReplayFast.packedGroup 6 0x13c440041159b6a164408a81cd12c6181c30c420192da25a44b5823505aa2e020ccc201071e06621dec7150cbe2bbc4b443959c7621ea1afc969046a3082176c68b1cd50196032854312b9096641885ff08de321c602878512d506160c2896a80cb0194384883111ae2e4c4af406580ca256a11cc8d710e900960938bef004a08040b64025824e21a401241858662268203cc8cb10323612032c07912d234c44af401d92c225b44b582cf003a265c199832f04721174030806507760ef41ff8185004a07be0f782011631061636f8184847325b418084770616264407b857d1632024a0c2c3d1143a1c72076c9690e5a1cac11b8a6e80f3258c4af8961145606144b585470a9216a42a1836d059e126403c85ff0472028c2cc8c0f17ae0004602882f08de1af45e4896d0ca212ac03482ed073e1004211809300c20e842be845d00760c0418580ec830b01e44b18913030a096459d418580f206144b1427993121f0a0c2c5490ae901e603c896083070d742b540798472151c2a485a906be08e413c85490a8e16a40c1818512ca11ec4ee812716b601fc39d81ff0a86256c16780791ae630bc211896d0da628ac3158969065220b460786d112bd0d7e4b58ad512c506164b2847b13ba049c2a4849900020b841d48c0f0c0a117423789090efe25ac6b9896d12c6161c1af418392ca09e40c182390a92151c2d4896315aa113c21d844d12b6150c05188d70e1212dc4578395080a25ac03f82251ce625b41168997012618ac2be8184872b09e44b2895b14ce28ac4b48d3112bd0e2e70b896c830b00ec3934183830a060c227843b089a256c2a485470b52150c0d880010f1a0e2c53342799cca257a11cc23912b5097e4ae80471be108e612f8c0f047216ec2c28543014609e41ca831312d10e56497896511ea28844158544862724b4497847f062623d4497896512ba10e41ca8b5b12c10e5624c895d0f0615841ca8960887324bc496847f15fa2582189c96b059e2bf44b042398b0a097c2a1895d11ea23dc1508383181e2fe4189863f059e10e44b582390f461644601895e8c7f150c4ae838304be0e2447a827905420c4c60786df0b76258c497896511ee23ac510892b124e11fc051863f125e2d6c4b0463f8c7e01e450b896b00de1b543f989610326196c4b18663160a257a32dc74b11a6196c174463f8a8625741c188f504be09e41a08c0f000216ec2c2892f12ca11fc051842312c207fc39d8c2f14560e543698969113a18fa32dc67b0cb6185a31fc82b12d916ee4978965030a060c227843b089a161412f854311ea2884607800114ce25841c5cc0f0002257403f80a303fe30bc54d8a2b1c3a1b4c07b8383071625a413c86df072a20ac5c1896b0742265c4b6809306662c622c2ce6512bd15162aa896d11d225aa12fc54512be25b447b88eb1442097c2c28865116e21522a2c5bb1cea028c2a1895d12be18fc2a2844f12c628844978c991b8225822a2c8f511ee23ac4b08709125a24bc4b28dbf12ba07fc03f8a211256249c23f89630b06326433f81cd024e21bc4398191150a196c524854505421fa43a587f305d21d6c331463f893224bc4b2847f12d60b3c435817e872b257454d8a2b054235aa1a2c345072a18fa1d0c96b059e0e822e8c0330ba114ee4b689210a75075e662896b1312075a216c5e50cf610b2178c2f10e811efe28686470f7e14e247fc9630a1a320247dc9cb194d23a624c8c2290fb21f44b748cf92e20b7424b8a26916b1bd43c6882a9163311452089708edf257404f857d0edd226e6868e7e9123207c47d4675926e348a047c08f0ce922162588acf147521fe137849707f1059e4b081671c5e059243cc6df12dd21de1338147173d15d63bf857490e325c46748a2118f521a672b87310779215e24e8bce90a32c2c61e8b08909b233c45888ae908308245b348238e123422394c2370e511f9653a8bf68f9f2e9c53a47c78cfe257a3e2c8b50d761f1221fc47f087e23fa1a8c35112dd1e0e0878d948ec7115c4ed866484fb2b2c2a9827c8e4b20445bc471b925e17ac41880b312ed1c0615088111b4514563c785148def11bc4888c428db711fc22b404b8096259220bc41719fd1a564b08cb512c90c9e23f832686131b8c699420b84160c22229c82117e10a264b8845312de20dc1cf82888d030b3c21184b91ce119c65238a4b1ab63252112c96b044a0072336c8110dbe352c3a04641959e250a305c6f7158103c64038aca80eb03cc03a80f0803b008400e83a112d516f64b686c1110a06a22dbcbeb0ce22fca2d6cb7d171d168607089e48a4b149433841a9835225b22cdc96b01b6265a2cbcddf12c90f7e20d83df07ea25f22c0c26d144915e624b85788aef00c44e3456b821e2a52139c96904e630822a9c693159508be010801d045d15462bb896c8a7725b44118adc8a03235c6ce44df9d1225a226bc96f10f2287c43b405b92ea016a252cbcb17c10cae644899d1bf1016e5a68982809f013c02d832a885b1a2c33c43d78bc20f5a1ccc36d12d60dbc3bf87e4870f24bc4ac436b80ee35ea1a8ca790e390d3637f8b46845f18ac1178de6864f24bc66442e5848a29b2159c47f08f62412154c6f71c210a1e00b896d12de39344af425d8ad611444b5878313c907262718398814b258c4ad80ab013e257440680a3050e) (ReplayFast.packedGroup 6 0x10c24c802712d638dc5ac8962804f0a1c013825f12c1009e013841512c1009e021849912e2009c2f98962804f010c24c897112de02fc4b4805d0efe22c44188235004e0dac19a8107132e256a013c0bf12d2010c4d8892d050e125424781c3039612644b8810500ba22c43c4878f00ce10041338543004e010c24c897112de02fc4b482870396041403388310802099c08382b300fa010c24c8971017e25a44968d0e80fb2fec4888962804f01f42228113191615745dc829d084e009c505407d969601f4198823a80cf0e8c153895a80bb02fc4b48267020a010c24c89710396070c143896f00ba20dc4f980d300fa0b4465186cd0aca05c4033818f032a08ec04582eb16d5017605f8969046a10041338105008612644b881cb050e25bc41880ff12de010c24c80bf12d226c41728971106208d420082670396070c247849512c617cc52d87871aae05c4509896100ba065c0b28def01b204d40998365117d03fe5a5807d05a2328c3668d570ada05c44b180670476296c17588be817f257c021849912e2072c4968287136204140e180bf092a123c0a7818b12c625bc2f98ce31216150c4ff8813100e03fc2428961024a29ec0b28591108616d42b5418b854e256a0a7cbe3106e27cc03e82d1194605c4198823a817f053c2a184450cde257c05f8790829f0a9c4ad410592c600344968543020a256c4b0826912d220444ff410592de010c24c8971038626c421e878f0b5219bc4b08415008a12bc082895e80870a1c0a789b302fa05ec4b7892d12c606040bf887112d62d2c0218a0f005a25c40e38961082a01144188089095e1f1c2b6862b031a062c11d88b119c624344ad8db31486132c4b4868d0d3d010e4ae804309d1053e0a7896b050e250c4b0414f850e053c2a1825f12c1053e143814f04be25820a7c14f00c6256a0a7c95f19360f2c211843d029e25bc49689631a9217cc4b0841503e2011441884af024e18c43378c4e8d3f3a5c37f884d0d3d0f2e64d814f12de24b44b18d490be623a400783a312be19fc4b0841503e229ec0928877141616440b28969009212143c88ceb19c627fc48588071026210c2da856a834f01dc23a81a70329068e0d183cb16210756344867f03a9250e5bf8ac2925b257c0a8849d12de256c13d883112c225ac4ad890313ed05464b8847b140d00b60a8802c91d305fc474490989320e7c1fc4903830205fc3198962918725b42c7891d11861542480c5910b1e25b423384aa89ab257407a84d4905720ac49c8b750c8121be5d389631a3e21bc4e18bbf13c123de52b895687230e4454e86c3886229e436146978d2e1272198c33112c123d631582f691d7258402381f7011123865b284a686630cd419889008ebb2ba43ae46e78d361b9c482478b96ca20ea3acc95d03fe2f6a381ca1d082a22aa355c96b05962cf21c9c39312d1198609f8d4b1b210a5611b829512d2136435541ed90d219820cfc1ed033e01cc0ca44d18c822782244c04709a104f63ac8ab0827720243c587b682730a841c189fe826f25ac09d8137027204f4199859b045a108c5938b3d0796068c244463f9a82024c5d644a7894e24e45ba8c248a6314c431f465190ae21a44dc857f0ca10a06381828091a732b45c848cb995a2e82463ccad149d22166558ba08ce32cc4338487b9662325a387c70f0ce121be5ef8bf28fff1ffc5da400b8ffe002a258c4b1176921a62588bb690af12c4005484191c2251a41dc8e1129520be4708bb290572b3c4a246c5959e28ea253c4a71289043608689688217231436241098216042240ccb6912e119b60d8866c9003099c5cf47fd808a2cda074c1b101d11f9632f8ac6870f22841c345a38db2168a25bc833096d09ee13d88568f8b1dfc6e147c391ae259a2bcc57912e1145629e851483070b2c0c147ad8f5a25ba1b5c78906d51efe4898b4e87330d841cc43d993de256a0fdc1fb07b11eee40f8b1e84d309a44bd4791829a28020c9c47f03250b9617289708f0f240c4b8451b8a361efa3bcc7c512d11d8e3b18970845f090c11745fd8a3a17f43fe46fd8dfa1de23c2c14d16891d6e379882a856f0adc4b440138282004a2ebc1e9108116be5718acf147612c45b28b130bae1d6c4ae8af5167223842d78adb1c4d1d6e5678a3b09622d945898bb70bae257c5ba89430eb62a5c4af475b92ca2efc3308e27118e1eec01a8bdd178e2e9c5d846c58b1e29e4362892110b11bee37d878714351b4624b8e34897f12fc418896e897f257c36885b517d61ffc5678e530bae2edc25f8bf7174e29d2368c60718ea257c45e86ff115e235c4b7469f8a8617cc310869f1d2e319a34fc97d0cc71fbc34f465b96fa00d45c740e78706039a31fc9b90c7d195e4428beb0bae2edc25f8bf7174e29d2328cbf7097d18fe3f284be8c0f1ffc0058ba7176a26e4522860714e902d6017814504e202d2303cacf1ca518162538a3a8b5f2edc5d989a48aff25945de89c3094900d65cc8cc70bc200d20d0c5e5034216bc2c1857e8baf002c5db89b885cb20c406942cd859a0b921c3c971106e27cc4b7838712d916ee5a2870d11ae1f444514599991622ba19cc33904c1161e1db89c0872b195c1ca4585907625a22b5c5d712bd15164eb835f13e513c633e897d11a61d2a25bc70717e910e62a38c0f19162fd21c7c4ef0f22)) (q (ReplayFast.packedGroup 6 0xa66357829905f5117628e8a7e8437049c4ee40878e12235c04384371a8d03964b58467043502c64ae838515d602c402680e488a7235c3e888ae835306a42378e82883725c42338e14879701bc511425f84de097a1d1c5b50e6d0d961b2882f178d0e3e11a846700ad0dae4b5836d00d20a0a1b2cd1f006a21ba189cbbf062625921adcc7506b501f663e807c86b702dc0f98b0313c102de63a8969192207cc65380b713c10d2627288e6864b1ddc25b421b92d625a411a82ab1a76137c02b8c3684030c9410042178436085c2e7433395ea157c57943318efe370a03ec87b00f90c4e5d38aad10de00d468f42f391a222cc45342eb80c6010a16cc26f06b628b2168c3010616039215dc8d7187d0ace4b78ab10c46187c2a9888b09ad0aae4b5823508ce0bea14cc06f08de355c14c8612854f043c7244299855619ba141c96b046a119c17941cd928207340378bc884f311bc30b425f8e2a235c45140838d261a2c48f407392ba01cc079808284b3258c2f2864b0c31092e1b7835d0fd1092641d8d4318ea25a46d880b709ed04766768cef067a04743e687c911ed08ee52b8984831b33340c64239892e3682100cbc710dd07be15d8a8e831b35540c6898918ae33f46ae881a83af20dc59641c78dbe0bc20d8c06519c506be46b8998823304846e980bd12ba0a8408c41ad842610c20c9c71505420d243ef416b88e2118422a415b873e2002096c95d03ee2aa2074c9650aba069c5af40b9891a2d72012c85109ed007636f8961004a02e44b6839f003a04b400e86df0de603a446b89e6825b25a413784010e0e235c4f3815b0efe20f409686df12da25a41cf826f0802056c3bf883d1072235c24c8001125e051c43f895b081e104c3018299131e00bc16082c30972332c12c84ff02d504b64b2849908f60b744b4840104de0e7c219817f03e2103c209845d1642256c23180ab025a07845c4416b83d6076a0adc96912da25ac233835b0401003e0078a67022103a64af8025003a02e44b689631aa225ac47487530ea21d3c3aa8d5112d6119c16a815b035606c44b2892f0bd6254470386990d1e1a6c582806f12b60d74179823717c900760b58969004a03a46a8896b05aa257424c801d05060e0c59a895a803b05ac4b48961004a02e43c6808d12da35444b5846705aa000400e8e4b15e2256a00ec95b000203a40b58969004a02e40c9878d011a25b46a8896b08ce0b54578842312da25ac233839f12ba20e424c801c832705ac4b48d5112d603a405c896d073e00944b08499000225944ae838305b22a6c533416b92ba009424c826f1b2a256a074c95d004a02844ad40e39a8600d44b940b9817225940d8815b0cde2dec4b140b9817200944b0818101c617cc4b140e39a6a256a05cca7112d6009436f882d12d20d6c13787050362056c337882512c2126400080b91c9a257a05cc47b05aa051c0f8817f145a02e44d3895d001e0eac53d81250d1220443fc88d70b2211bc4b182f11a2224a2012c961004a038c0f88499028e05fc0ed895a81c700944b080e90362056c33780650e0a1f7c150802512c206ac694895d099e11ec03f8be500021d6c53886b712d60b3c5358c090666258c229892f01c625a44ae8a2b12b5038e533824903261cec125862b035e000c01d865d0eb2038c0d640e992da05ac03281ab036211ec0ad866f0e0a1f7c1508d2912ba12640008d51103a25ac4ad886b01d237fa0b5c96d02fe25a44b181b102b619bc03287050fbe0a840d58d2912ba20e424c8001184625ac4ad8ad50aea0c4c5ad8bfc81d30104533402582b606ac0d88be50cde25844b280e91c5a051c012884511ae0eba012c15b035606c45f2823712ca19bc0748e2d00ca13b43d0846f06de25ac16782fb139a01bc694895d08361c144aa8b29125e258441c86df004a25b41cf87a1083611bc11b84010e46235c5098669071d00964b4871711ae25b41cf832f066611bc49782370e3a21d43a381270092071c1ff81ef004a0edc0b5815e838f258c23785ff046e284c27a888d0d362b2c33d894081d3056c0d581b10cde258441c86df093200040e380e912d2075c0e38961028e06c40ad866f0dbe06ac41c80e912d2235c5f286b50e0a0004408866d05e201244ad8965125e126452184b903b607d44b185eb1c0d075e4ae823b12b5071e4b0896502b606ac0d88be5046e20e424c896b038e075c11c895b12d60b3c4ae81f712da0e7c0a38001029e027c0ed8b2b003a06246174239847225a446b870502b606ac0d88be50cde1b7c4f38717135908e60eb896d073e12644b0814712d6071c4b2892f02b606ac0d88be5046e1c1433788390dbe31b42008a130472235c3d68669024e1c7444683c704be19b413c8049082607e4257427992d60b3c11b881113ce0bc438c82c109de1b3c24f877107ca1f9c4ad80a306da2494326859a84bf12644b0800112ba256c11dc1f7028e28ac25c81da83af06c40ad866f12ca2dec4b141c792ca056c0d8866f08ce258c5bd896c83870db43df418d84f2075a0c5c2d11a3505c6462891d0fee25320b2c8d5120d053e04f8af6826b29dc4b8413383ba26c40ec410588fa07ea07fcb3911c239145e38b65105d03666908c48817f38fc03388c6811730944f0407d953e234c033cd5b1921017646b896e808709a4211402792de) (ReplayFast.packedGroup 6 0x104c056898f0cee02f41508893084e332c2378463161e341c6508d1682eb04ac6218cc308de2d9458784a7146e2ec45268bc70e4239146978a9f19ca295452c81750a92310460780e1074622bc28483af1c121b5445d82370862071c150880f11262b2c6eb852a82eb25744b8849916ca0d644b68c4308de2c3c0a3801703ee077c0f0845f0256330c5b18a2b01be322426a8b3915ea1c245d38dbb1aaa02f45ba82a1112635140ba80130ac2134c22885931a0a108c1db822b0b020c8470e4175894e2ec45e38d0319b22d842138cfb000a20fc21881750bc2315c4f08cf7129e2b8c67087a9098914ae46d861889a7257460e807b018a03aa262c663199910164b6896512be256c14a896f12d208242f288bd016603442a98363161d081e4b6896512b6257c14a804f041219fc38485e50802101446689690aa6081c5878c070b060d8c068896e86c71e54269435995ea2dd46124295809e25740fb897109321c2400b814705ba1b441c18d8d12d20a542958a9512120d641b1896f143a103c2098dcb1b9226bc6208049010238cc26287d08a57013c4b8895d0da225a43f882dd041207dc38485e50a5606dc63b846f161e22f43dc4295809e25c44ae86d112d21fc424c82dd1b1a0e0c10481f70cfe1c242f28017080a0ffc1fd88cd0ed2081c5878c0708de160c62188cf036e061c0c484770a5626bc5d78d07152a02041908c2f008213146388001052a10922e3c2cb021e2cd22d0c00b13722e9c3ff457598e625a4644899d1801154e4b487f10ed1131e408896d118a1bd40e484c68997257459c8af50f150966571848a801f0494007819b0b220962250c96b059e119c0c28cc714d212841b8889c894325a437a896b059e2e146638a6907ae05dc0b683a10e9e01b44e2872e891331f4195425d85420972229c971059e1aca21bcba709950cee2da88bd08a50a262378b73195e1efa11dcdb10bae34dc5b841ad86de398208cc48912b9013e4b7895f023218744b8895b009e257c0d68965047636fa143c2690fc906b64b680cf12d2276414385b50bca02cc54b895d025a011c1c481f701ea368c040807b04d219ec63187e5098a004c645857d08fa23cc0028231190622cc46b88a3106631043af80bd0d2620144b185e50b6a258c565867f19be1864285850d0b1206b46324271960617842ba426b900e1fbc3f140b599b2189c0338ce4810f336452a8a5119ca1cfc661807c80cf221403388ca809f187405a896f12be08ec4ad895d013e02d403f895f0b6a19fc4b788d70c3a25c40bf81f108f604644b68a070e1223cc70f8e75010e11f415d82f3106625ac05e82a1101e201438089f90092013c2f28acb1aca18bc26287d10942172c30c423b8b6a25c40bf847b023225b45038121010e25aa08cc81f1335013e23d8121017a2574150807f19a61cec6ff81950ac200ec0278119084d06365df8c8919b208044f08c7d03e632444658ce50c4d047663a8969191233b4677833b023a1f2464e823a81ff02f42a485a081a337346f540b592de257c2a9818d0c3a257c4b780b501a216d44b280ff002e25c424d870908ce0b74678826b04e212e414440ff952e2572068c0cf12d102d64af85b512de235c2e3895f12ca1ad44b7895f0b6a235c0c6861d12e2126c16e801712b61c244488d5515c61b142d78cc312d619fc4b285e513862ef46448dbb1b1e33641c181f7016a36ac59c8161019e2a5c73a88f301a213545b2826b0cf210b41798c7515ea22ec6a2882b105e35a425c86930d622e9c41d8869134a2f1c635894f01fe194c237860318fa1c844ea8ce51922294468e84368d6b2a5c4ae45c789ce25a22a9ce4d12d911f62da88bb114910de6538cd9199a189c46c418d92de235c4b285e50c3a25c4384895f0cfe16d462d80cf152e23cc73a843705e610b433c896d12d2320c45d81f50d26005c0c68467046a024c4ad836d09aa0e8417e80bd00de201460d418d92de257c2da8e7512ca10b438482f311e622ec4b580bd0cfe179433c8693100a154c04186b119862ef44e18a9715ea181442b8a3f019e31d45ba88e110d215fc5228c5b12ba35546818c890c3a36ec6c78cd912b62b8c59c847d178e39143298d2f0e42294452c8b650cfe25942f289c3177a32245d38209161e24a441d8a370b8e253c54f8b8719ca1ea43318db103191a7e2248b3c841319fc0f482091cb91a6e54b895c8d173224124899d0981180e6448de30c0519ee134896b06da0b3c3f28013113918764b78e6512bd0b7e16e82df16b10ca6194861c8cd3350c331cc7f192223ea311c8070cc5175e5ea85d717a5187e0f381e9146d185e1038209146d184e4af870918b625ba301ca9f1c7201f22ffc3b708d6166a1dac96b059e119c1da83ff0d6611dc2cd457599b605da2b5cc73126625d4465455b896e156c07745699b763a122b2cb0f0215157e12d8614813736ec55b406b91420eac04d806b183106ee2378551164a2a740dd44cf9856133a27ac50b0ef61ec215ecc0f057913be2b7856887cf07a410483e68117257c5b28b030115016e6a1805a81cf039c4ae44e98d82216226bc049024e058a267cb0d0849132e709886e896f259449b8a9882bf0124093815e892f287420a874a84032efc100447d96ca20ba17fc2ff153a10c214cc29912d50bee150881115fd))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc02889dc80e3041c10d4051824a164a013c96f0dea00244af85490a8e0cea004c96f009e25b4038870912b602b40288811001e07c42f98017028e04a44b48401073202e44b6800f0be602b44ad80710252257c027814712d2100446b805110220e64004870903e2005c03188e9046a21c41398115171a1c94520878d0ebe2a4c346813903be0564027896d001e17cc056802700a220444ad8071001204a44af806311d225a411a840104e61c2408a8b8d14821e343928a930ebe1a3409c8691073219fc46b81f1088a0494088866f133e16445ab8661039a1b6432e41598b2620c445783f91702188455e840f082611ac23c40b992d639dc438810f05be10cc0bf8b4108e6103c20980b901fd04e60a389690802235c384817b15d2164c2c08831115e0fe44c786770c4222ec5448496822b003c2f9896d015a013c474887112b6009c028812912d208d4038895f0cfe100446b8709002e171c08785f1102e1ef44c78115006611bc56b8da70f1e1e34307858305fe0f72094c00f1a62257a038c96f0396013c007849912b625b405681f10be621c44b5806312be19fc038896908020db411a827302521c543858115148219bc58084450b0606841ee8423039a049c09c81168253013c4ad800f093217cc438805112be01c424e8b8d0e4a1e343af8691009e051c00785f3015a07c40e5867f093a2e34520896b12d20db44b68b01046a10041f483f70d2a17144c784df084e39bc09483ca827306944cf411592d625b44b4823506da338c6ab828900da22fa038c95f00a2003c4b6804f015a009c004849d093220440f885f3090a1bd44ff807104d61c943c6866f0b521d7c2c183dd0c421a34278867d0dce283443389ab118212042f1815e80a325bc027896d02721c2400785f3015a01444b58e8d12ba04140f8807f002e256c70e814710e205fc5088b6312be078408a8d31001d04564b48783080228ac05e82a105f624d40628183081e05645dd84ff0d52066c71883c10c9604520c1c04f145625b420080ad001e051c1fc833104da334c69f413980a225ac0278499040d01464b7804f12da256c02881ad015a25740c1870911d2018c0f8807f002e387426a800f0be621c44af819312d20db411a8a2b027232340368335054235bc3ef4139833a04e420981b28273256c4ae804f00a2003c056896d12be06b40c9896914560db420088e90be621c403181f100fe005c70e84d5028e067450881e10366103c1db80db08ea068c235842707e604e2082c413020906ce20088e900c6051c1fc88310b26049408983270c5635646c086bc833b25b44b48235080223a40f8814702f62ba42c9818b106234145fd811708de11ac0918e5b033a0eda0d6c3ff08da0dc432641939a62003a028c00f03261e344af878f1526290433f895b009e25b4056895d03e2005c26a896f11d217cc43881cb037a0144007895f1a6225ba028c96908020db411a83d9056611bc02888e902460c9c6ac4051884e344c0378a2307ee1c240948050832725b4056804f001e17cc4ae895b002e1254247896f039606f424e8063028e13b46ab836f07b204e41f0804e827325740d6819302722fea0d6c95d12da2a6c49a81ad0afa024c0898ae0835b25b411981b314250676049819d020e0642056c96f12be003c4b281a10be602b4032825c815b257c0078965009e25b4384895b015a25ac2f981ad052a257c698800e852b25a4200836d046a09cc16c896b12da005c4ae81f709aa0b8c5208b01052a0acc2378e4085c725ac4b68d5701260e8417242d98d222e343928d60856725b40498b3c852b25b423383f3084e024c009822d0d01089e0fb896b12da0b3c44e80891cae1cc4009804107161a020d6c1ad12be02b44b58965009e0b2c113895f1a62003a113c96905b21a6a0d6c95f001e25940d085f3009e126412e870912be003c4b2804f044e256c056896b12da005c0de892f0be606b414a800f1a62257a14ac96906da08d44b6896908020fdc418837f117d09762a3854917ae1a82113c49912ca0684497867f0be61a441d985b30cde1a8447285fd0a3a183453f40758712011c03a41ad92ba224c0d683d884272dd42684207801e17cc438896e82a3100421940ad92ca003c198896e801f25b40278971015a23a40a8896b024225c40bf804f0932005c4748bd102a225ac23d895b12be051c0f881df03c2310c23182e305c211644ae807f1c3a0edc0828b191212081c344804f093205fc23d857b03e217945698b0f02ea003c2c9420799a615cc2c989f904ba25a20bac969117a154a07fcaaf1cbd02b64b2895f152e256c0278971093225b400b814712ba07dc056896b08b604ac23382cf08e211dc0db81870312061406880f701f215f458c8093045a12e40208089081e0edc1b384a281a325ac617822d132e0c041858990815b25b44b2895b12be081c20280ad052a1c243f886ad12de19fc2f285b5117a02cc06880ff0efa1e043eb80e1100a1d7c3c884d904261ce439e8733056608dc3cb8cde815b31d402789710932037c4b788d71ad216bc14a8d03191208245d38af50c0a12c42bf801712ba07dc26a867f0e1217944e18bbd1aaa33642da80b302ea257451580df12da005c0fb84d512e212643848147036e061c0c484b90ac2164c6828001044e08ac2c08d8d081e) (q (ReplayFast.packedGroup 6 0x13408c4295811e1d8a136c089030a109a0d1cd550612261c52c8cf90715059e1948b1714660b6c1bf8510825300244ae8057008e02840c9896d12d6023c359409792da0e7c4b5846706da100411a8128811f25741c483231b45015e4b58971059e02844b88057032625b44b58467073e26d424c40618246059c04b808e80af25c44b582cf00ae02844b8849880af0024404896f12e2064c4b680a112d6119c3778709034625a41b6823500ae01820d1c19312da25c4050896b0d66002423381a3045a0c344cb41a3832602844b7896d12d61acc4ae84e100821c244b285e500122024372831d0646368c0fa81a311ae1d2a030c96d12d6119c255806112da0e7c4b5846706da100411a82ab06d6164c31f8ab505920a8a12fc2db09e5073e2c98b8082df0c246708a59062606da09ec96b06da0a0a050c96b12e20b3c0c9896d12d602844b780cf12d208d41b68a9712ca16d44b8867f00120a0c155826d06d601bc12f82951906229438a87130e2207c40f78b6f1a4a106c2f681cf19161f4422285830c62010c2e885d5024e0a7c0b78930814316d4050819312da25ac4b8800912de033c4b4836d027a0e5c136413d92de16d4050897100120e5c09e896512e225ac4b780cf12d20db42da819312da00241558dbf04bd0a564b68969046a0db4233829484bf25b44b4823506da119c37288d70e1220243a58e43042a024c31f88ef1cf104f60c9896f0b6a02844b88009072e02cc2f2896d12d6033c4b4823506da16d4233828305560dac037813d04be22944648294827b17942da867f0dca235c384880904ba2e2c178874b08fa164409e8940872f1c244048e75188d0a5614a863f05ab00c415c8296852b25a411a8837074e318c14a8c2084bf380c6148c8a8473297c54f838e836f297c41f8b488143064c4b6896b014206dc11c8a9712c906de4b7896b12e20b541ae819312da119c06785b512d208d4136836b04be0d3a050c95d014225bc4b58971032625b41d78d4f036e0e5a1d7c5b512d60b541ae819312da119c0678969046a09b41b5825f069f25a446b8709042a390c5fd425f8e2a0d3c12f8b6d114a102c635438b9aba0e2a1d1c22d132d0e46171883f072213ca1cccc3105b50e3e1718ac9071e14421c8cc3305b50e3e69582da871b1ee435f889905e10e2e6aa8329162e28cc16d84f306ff11a46b48a6286e332245268e390e1d0d9667b853486b32df449c43498a96298219dc54b1aed0cc660a8a60865330546bb431399ce33f2184cce514a90bfe42b8a3e85eb215c4dc42ed9b7228e2172cdb90a6d0b8e6dd8a3485bf36ec51c42db9b7614da16cc06f0acd002e1c687ff09662df43208939176226945fb8d2f153e339467d883f182a35d45e38d1f18fa32446538ccd19c233dc62b8d5d1ae2362448a86eb001626e4522870f0e42294452c8a6308d213f43528de4801b00440068e4b11ae1d1401541bb88ce06ea07fc65f01fd072e2ca81ca81a7107c069419d91e20672166c3090849058e3ee8162852b283c1de42898e3625c2136c38f12d509a633f83e684c713d44b5425d8d26241a120c31312c505ae167816a83af0e7c0eb414d829a198211dc1ab0cd906b624781ac841308244b14239847225c2016c27f0059069e0d38964833f067c4b2423383be210210dc5f90a29081e13182cc83df003413441df905620ba0e6c2c911f1072e6468073054230420e1caf516ca129c4af8ae30a260d920dec8330a3e1c3440a89690c1e0d2401981ef0e9903d617883d3086100ee4ae80f5007603720d9c8d7172636a43a041b192ca24dc2ad41a998c2322a0d2c96918e612220d1c965126e12dc2ec416382c618a409381f50c690276023814b04fe0272012cc8918ea00920c9c19312dd06862a48c2b087106760d488548337049456f41939c9a257a0c1c12712ba28ac22289650d3a34b42b084d500fe299c30c819104da08ac1208b96804b00945818248827309442e741298c7e0aaa069c2ed12c9013e6448af512ba08ec0124009827200244b585f312de04a4438400992be00244b68e4d12dd0026027800913ae256c069806313e6056409c896f1a62257a0acc969046a09ca09bc475026d034e4b7813912be25940d0895b0012013c1cf88371cb6034c337843d13e601a40e18d3112d104e6004804f12e20e7c4b6895f1c9a25ba094c009009e0e7c309896c80d70e7c4b683a9075601aa08ac30b05e901ae5158681097225ac490806a822325bc38488d7040613e42df400992be25bc726800881ff0b3402140b98e8628543a340ad8bbe211a038c26f08662d041db4051954e1c241944027887a139416d8422801f08f41c8400992de00244ad854312ba013c0138969145625b420080ad03e2005c03f8e1d09aa257c2a48547001e17cc03285a910e225ac031836d046a01440d680b914822f5c58082b3034232640ce80708173013c4b6800912b6003c2f9806510e225ac02881ad004e25a411a836d015a018c2a1895d145610040f8801700fe387426a8105028e06c46ab83c30386024c0368427033a0f141e480fe80a3009c4b4896d001e17cc004806510e225ac11a895b06da02b403185470a9216a402784010a8607c400b84d512be25740de81cb07b201445208bd7056606840388c9880a325a44b682350b5210046ab86a1087e) (ReplayFast.packedGroup 6 0x1d1c11f813883072ac41a9849108de1f52090c96b0e7e2bd4004895d16ca129c00a809f09322b142db8cc50c0a21a40a387cf0a4a180c5f58b3912be23140fb868312de18b45d384d503021a240908c8915c6020a090cccd141216940c486f50cae19c43908a53059e212c2c7896511ae207c0698cd919c202ec3e58d690406297c0c185b9024225744af88c5013e25ac0fb85a509322b140c486f5028e1a0c4b281810c5a1a2400086bb015e30bc51580c5018e167c0dd814a824331940b382170eaa136c2df82a1024225ac167846701a20314064828301d904866a98d4d1b0e0b7c28882db122a360c6b88d5d18b204846814183801200540a3895d03ee027c24c868312ca25bc46b8203103e257c462896b059e163c56281810c5a1a240f2823d006613640dd8ab112461244037814b00020ea463289530a0e2b32090c35d0241059e4b582cf03762ac4248806f04aa141c1298a790862302c34f819c829725ac167895d013e1264562818903ee051c31685a5015e30bc020802b01920fc417b82d1144d034e46b896501661bd4344893710121b940a582f10a42034c07785070c15052e45b88d70dca1bec0e081fd04160792090ca2906a9034e4de84910c8e2b0202cca2b00b1005600a896d12de257c3848e7a802b25ac4af896f1cca00540bf88d71a8e20dc5914015801225744b582cf08ce06140fb809f09aa25bc00a862d01a6011c1c48075155204642138b2b018e01ec009822d0caa0ab426140d3824233644b5873f198a00245f58af50c0a25745b284a710d215fc5fb865103ee027c4b780150c5a2e9c5d88cbf0ce21c8452881e3124a35a426a8d8f12be180c3848ac901a6126c2498e7b1a06355452c883f1a9a298c171851105b628cc0a18d8681a725ac39f800917d62bd44ae8b65094e07dc04f862d174e2ec465f8cc50c0a21a42bf8bf70c062b2464486510ce21c84528896513862ef416784671672076c0c3818901a22cac06280c9046a08b457186af18e61a0441d8c7d0082350c0f982d10b0a33341d68987131235540694143879a35141bd889281a325ac4ae81f7013e0374068804114b900564b582cf12ba07dc04f84d508ce257c0a48141028a1a0400a83a5045a29744cb83a1060a235c51887151122024c64188a4824325bc4af8e6512d60b3c004895d03ee027c090862d0286011c06e81190192031418786ae828700244ae81f7013e0484316896f035e012406e80c9018a1abc187830315a10486090896f12be25a445e86ff02922aaa090c95d03ee04840f7804712d60b3c4b5836b011e2972090c96b059e25bc0d7804912d608d41b68467001225740fb809f05560dac0908145061a2972090c62d16560372041c4a7176225945de8cbf138620ec334406595c620ea00bcd550715002600b80090eea020c032895e81072d644b74065802e01940908065001225bc0c9896d01060e7c00b81430a861bc42fa857882872a5c4b240e79a3a225411c40df9a8a067c1e640cf9aaa059a052cae312ba2ce457a8ccf174e0092032c95f0106257400b80e70012176c4b48a2b0eea25bc6588c4110121c2457380cf03fe1b9446b81cb032625b4032839f0cfe037c05281af05e201240a185ef0b06060c64c41438012176c4b4896d1962310449d87751b6e235c372870912ba07fc0328dd30342000458a82370f421e8c533847b00fe38840c787270cba049c36986cb1bae149c1dc40e78106033c004801712de257c06f81af0092039a067c083002e25bc4b280cf12be029600489370eea037c05280b31c3606bc6e988090dca36dc10e832510662c544c987a10f4609a421840cf92de00244b28937002e318437288d7019e020c004896f00ca1b444ae40cf92d21bf46cf80ce8107005c04181210286064c4b680170012020c108896904ca257c4b783610b6a052a0b0c7d10599052e10887090dca235c15d81bd02c1050e4af85b5002e0024041851f0e1225bc15d85ba81a70d9405d852d0715020e00b800901061dd45ac896e819f1bf415e4083828636fc04140a58e261c446308c64810725bc4ae8143008e257c00b800912ca17946308937016602940d4847d11e622cc067814b0542200c4058ad11596020431b863b01a6020c2ce854d0906218442e8b928297029449b895d008e1dd405e87e90a92310460782cd0dc61e643db838901022b42067c95f12de050c067896913b1050e4af85b50012005c404870905e625bc23e81af0dca235c73a804905e213340a180e712c9050e00b80090eea202438487eb0fda16d44ae81f711ae2b9c49b827d04ba10b406e82e9123e153407d848304121f644f64017802e257a032c9710be615b2014c2370599005e00b80090326050c4b7878912d625b42f98d5712d208d41b68e650052075c200806504ea2fec03689cc8287005c698896e80cb1e242a38064825325ac1258b0080cb019440c40a188020f0a00bc1930142005c0948971093225c44b5896d059e2e72094ca9712c9015e210856f0ee5013615f839c807735a455c401792ba07dc01d805712ba064c4b6801700e900ee4b8896b059e25740fb804d032625b400b803a809b02844b8895d00ae011c20a819312da25ac233826d032625ac4b6897108ce028402b895d008e04a40048295014207440a1814b032625b402b896b1696))) (q (q (ReplayFast.packedGroup 6 0x1ae004895d12be002c04f81f712de014c316868903b606040a18d5512da39946c7818703120294681868312ca019c57a8b65094e195c5f5860510d22e9c53a8bf706e232245d88cbf1bc600ac5de81e3124a13546318d8d00d6336407c896f11ae139c4af40f998ea31f40438c9114b2048407c8a2708ee35a4625815e82c3038438488d70dca24dc4048e1b012a0bc436b84310a420f540b04183861214b20afc1390275050e38488d71122398c53881fc80a725bc4af81470292235c38481430012257404f81f700a607640f081e312be25bc0a3814911ae05040a285610e1222446aa896d1b1e135457a8b65094e195c5f5860510d22e9c53a8bf706e22ec46448e651a4e11dc238847b1ad2312c65f8de30056057c4ae809f0706134c052415f9a06034409c813b09ce31d20a1c969117a229a09dcde318fa021c6488a59194e297c05a83908273050c4ae40d1835e0c8c18e80491b45014e4b7814712be052446b805309ce25a204ac6e51012264a029c009028a12e40bf8af512ba2d94253865717d61814434809f03ee2e9c53a8bf706e232242db8de3005606240c0896f028e257c0a488d702821c244488d5512da363c26a800b167208ac732809519b20294681805303d2225c1e78a5115c629640418015159220fc198803a80a700244ae8141031202946818beb03ee257c5b2800b174e25bc0a281471b1e052446b85610e1222440c08af5094e16dc0bf86570c0a21a453a8bf706e232246f1802b097225b41158e65012a33644b289c318c62ef46aa8b3915c6020c41d80151a860c2463f8a59016a20fc00b80ad01a200240a281471b1e05042b0896f12ba257c0a488d7013e1c244488e6517d607dc5b2800b174e060457a84a70b6e05fc0c486570c0a21a453a8bf706e232246f1802b097225b4115809519b202946818b3915c6020c6aa8015061229644b289c3177a20ec6a18c7f016a20fc05684d5036a25b46aa809f051e0a4c0298d4506620b8c27982db1466361c6b48d4c81a331d40758ce1199e03446d8828b193900ee17184f305b600ec51941299ad23532075cc5919f21cfc08e8e3c81a325b46448128815b005c4b6818918c6363425c822b1aaa25740fb809f09aa088c5128d6901a225b4631895d03ee027c26a8a5d08ce11dc18b8321112603ac70e842701ee02b2068cd4d1986298c66682e319c213cc62c82db067a0342094cccd199e330c6d8846701262dc204dc85b1ad235fc04d41219912324466c8b6512be33b4677833d0e7e225c3e682711986187c54f8ca7016a333441f8ce1034604744f08b75184903e64b6846f08ce27546618a37153e329c5648ccd01cb20fc6708120813333646aa896d01260eec6b48b6116e216446538619016a192c41f80171a9a31645318ce105c633342798cc305b60264068ce23146502b62048092814b2db46d5409592ba2ef44b2809f0e12235c37289370eea20240d78e1b1326012406e80f3194201ac22481b10afa0c641818dc704c101ae372895d101224dc3ba8993013e06bc02480dd01e609c468e88d70ac21c2417887c112da270c57a84a70c0a21a453a8bf71912378c6aa8b390dae2b040408c751b4631f41c1831d1922340c52e8b75194e232c6618ae3014a294c3d58a09131629646e78365002d019e3228dc4802b221400a8066805738fc05f8015933a3172005c00912ba07dc04f896b002a16940a38499124a18b456286830d12078c0c0818912ca01ac2278441089a10ec0058a0f033225bc418802b12be02cc2c7891116f62f34502878f0f1a10f45a58624805725b4206813880170054004895d013e1264562806b031207dc2d2895f12de02b407288bd002a00244ae809f09322b14035844d12d607dc2d2818912de02b44b68709003a10ec220844f028e1a0c4b289c30c5a078c492895f0166235c41888af0b7207f4337800b1062235c4b681850e1225740fb809f09aa24bc0a3896b10121b940d784eb0a521484094824b0092057c6eb813b084e089c06e8095067e03e41db400b99b2002c207841307d6166c11680af185e0104063802a801735a45ba895d013e07dc2d28499158a0624072899d1aaa25b426a896b0e7e32240a38683177a2bd45b284a70b6e2e9c662895f16722fac0fd8059044e1284639835d18fa2b8c681832b098212ec299800b199a26241b280d08297104c0fd413992d6036c2cd822d185e031406486ae81a3357c3fd40ad8012027c24c8ac50876113c4b581f7028e1a0c4b281810c5a1a244af858f127a25fc502806f0272190c32488211222257c2c78485118a1bfc4a880d109b6085c05685ce827325a4515836d1cfe12e2068ca7909d22ac2035c0150012257404f896b03ee169424c8ac50312051c31680d100d504be4ae809f06fa03e462940d1941e2574023841503c612640a381f7013e2aa420b8389018e027432a88a1048a0fe40b582b1025e341a035c009002a257404f8499158a06240fb81470c5a16944b5806b12da119c16780d1018a031c595822d029503964b6839f12d6119c4b48a2b06da164c63682d701c9048662c801680d725bc00a800912ba027c4b581f70b4a12645628189028e1a0c4b281810c5a1a244af858f059e04844b48a2b06da164c03584b9116e235c53682290cee257c2c78709103e080c1238183042e) (ReplayFast.packedGroup 6 0x126c384806512de235c2738c7513862fac57a8b3916ca2e9c57182331a3e31f46488d551a06014c253860510d229d45fb853106e234bc015808714b2390c732896d028a05040fb809f09aa363c3f482a1112635146b48a5f05c6144416d8a331b0e353441f80b50106329c6608c3b189a32f204cc33105c6144416d8a331b0e35a46a640959912129c302886914ea2fdc697870911ae2e4c732853106e2340c6c780bd0366216c5718d691afe08cc68f806b8056021c63e8a59036e00ee6448c9119b2129c302886914ea2fdc05a8083194e351c30f8cc3112e00ea032c95f002212643848e7b12dd014e0a081450ac20524008849909361c244db800b12ba257c0fb8775101213344b788d71b861b940d781b3016603447218665041e142c2f4816108de30b201dc60315910046644800b15ea1814004895d16ca129c434895f03ee027c59c8beb0cae2e9c53a8bb117ee0dc44b784d500a62494316868303b61a240f18965177a32fc0c089c31bc600ac033801112d231cc0d2841d0fe231f401d86ff00d6355404a8cd9010e02d42968065089e274416e82cf0296340c6618139107e33341988ae319c220ec6a18585130e33e46ae817506762c5c0f382df112e14444c689a905b5025637289370eea202404a838c80d725a447f88c515462c72032c00912ba257c4b7800b002225a420e803b073e07dc02981db0312061c5f58af516ca129c04f8ba717621a0c65f860510d229d45fb8c891bc6069400a8c7318fa18b434489650302019c32b83710056270c5de892509aa2ce405988bd02ea1f140f388ff161e36346b48897079e3554237836312a6294c513809508ee336405a852d14be01ac681883f1a9a361c16f851105b624546c18d711aba31646708ccf0b0a01946a1406b813e0e0c5148bab07f6103c4e0403b80122fac57a895d16ca129c04f81f7174e2ec40298683197e18144348a7517ee32246f18011034a005400589690fe2257c4b7841d0c5a1a244b281db0302019c32b8371005606240c384d51b1e02cc37f88bd0f72079c47f8b0f0c8e225c6aa89130c32294c1b18dcd00d6191c4ae895f12d222f400581f7074a22a461781fd0ac603ec28b803a80d701ac16e82cf0ac2340c661843d14b233340b08a0919b20392035c969083a25944ae87f10dfe22f43dc8b0f122635a40598c891b1e079c1e783630c8e143446b8c73133a254c04a88a51046227c09d85630a2e37b4681879b0c7214e43ed886d01f636f4339403b8f36278a008c00912ba257c005809f03ee014c31686890d0625940ed818100ce2bd45b284a70cae2fac3028869174e29d45fb837119122ec465f8de30056270c0c48187177a13544b78b39014a340c008844f085e0b8416785610896330c21e8a2b008200bc3018d8f0286195457180b31aaa020c41d8161199a350c66c8c7f0612338405a8a59107e005c62c80eb16c20a341488092802301ac008800912ba07dc02981db031228ac450896f030e164c46b80af013e1a0c4b2862d03c6002c4af841d00b208ac3e2840f082631c46c68d07175e2b6433b804906f638741b480b9060e00ea035c01112ba00240fb805303b6061c51580af000206244b788d70302027c34189650c5a078c34489250016257c38487c500d6257451588a10b26100402c822b1b1a103c2098c71131e0edc68386770586345a035c96d1242207c47f8e630c49003e4af858f1242207c45b800e80771d5c1ce4011801225740fb805303b6061c0c480a51a06257c005809f0c5a1a2434189650302019c57a8b65094e195c5f5860510d22e9c53a8bf706e232245d88cbf1bc600ac4e18bbd09aa25bc59c8d8f1cca02cc0a1896d1aaa00ec2dc816119b201ac0088c2f01e635145718083107600546a1830918fe296405a883f06620b8c27982db146604a46c3406b95ea00244ae8b6512be00ec5ba8c25001625bc0fb809f00a61a0c4b2862d0d12076c0c08067016616e40b08cd9028635547328d8f030e06240528d03094e195c5f5860510d22e9c53a8bf706e232245d88cbf1bc600ac4e18bbd167202dc004895d12be00ec2dc81f7013e014c341896512de076c57a8b65001618b4344818100ce02cc0b08cd902863554253865717d618144348ba714ea2fdc1b88c89176232fc6f1802b13862ef459c806b002a2b8c41d8d4318fe02d40c1800912ba07dc02981db030e06240528d03001625bc04f868312ca257c31686890302019c059803b0b7205845f58b3916ca32245d380e115ea2dd425c800118ca1fc403584a70c0a21a453a8bf7176232fc6f189c3177a2b8c41d8d4318fe02d441f850b028625b41158c6319b239946c7865706e200ac26a80ad0522026205bcc7518fa021c05b8a59016a20fc00b8ae301f320ec0128a6501d5026666f84a70c0a21a45d38a7517ee32246f1801519b225b403389c3167220ec6a18c7f19220264237846719860a1466685e119c21a2c0d1406b95ea2b8c041403b801225744af800b013e07dc4b780530c5a1a240ed8181028635544b6868312ca02cc7328d8f030e06240528d0300ce2bd45b284a70cae2fac3028869174e29d45fb837119122ec465f8de30056270c5de84d5167201ac21e8011185e03cc6a28ae3010620ec6a18c7f0076257c46b84e6807731d40b080b5010e14b441f83310075)) (q (ReplayFast.packedGroup 6 0x31f443d895f12d22ef44b28d6914be0b8c27982db1466361c6a6883f00562e9c4e18b650ad6350c571883a80572b2457d8896802725a4490881f07262a946d28564801f25740028009013e07dc08c807b1b7e25944b7800b12be07bc0078499005618b4344805500122fac57a860512ba2d942538869000a36fc2bf8bf70ca207dc04f895f12de046403d81ef001e1264015862d174e2ec465f867112ca270c5de8b3915522b8c41d8d4318fe21ec05f80c7018a0324344848d0926276468189cf00161f1407b807509aa04bc02387e51a8a318c0098b610aba15f4118824311ae014c45b876b113d014e6aa805319862a7c5298a5900ba12646c789b71a0622f444f87811c1e35a401d8a5f19b20e3a02ec297080e1024354833880ab25b42c78921116e207c47f876b0a761892029c46705f900ee04783150f6a27a422a846f04c500ae0a087e512da235c40f8978801f002400281ef12ba027c0fb811900f636fc4b2896f0016257c00f87e5008625b4000858f124222dc40f88d70aa208dc3a48979115618b46498689001d007e0a0818703b5005645e86ff1555003e4af876b03fa003a008c18712ba011c0fb809f070a02a417380b118a603246fa400580162bd4302800912ba2d94253886905ea257c0fb809f16722fac64480110932126c4db8d8f1a061c24002896918e6267435685db117a2e8c5ba8a4d19b213544b788d71cca39ec452889f11ba355424387810a1618b47048e0f1bee2b8c344880f003e0bbc0ef8ba700aa019c4d28cd1072a05d45fb8de3005631f404381a50b0a079c52c80b5199e225c41f8de1019d001600580090022126424d870912ba027c4db801503ee259403f8e1d091a135423d849312be25bc73d896d01be355402e8b93106e39946b48bbf1a06363c5b28b3915ea2fac5d380050eea1e0444f88bd15c6070c63a8052800b2e9c00580090022126424d870912ba027c4db8015003e02f40fb896500fe387424684d508f6124c4af896f1cf625b406f8d5500ba2e4c41b8e65032a34b40918d6919a62efc6818d8f16ca2ce457a8beb1c1e00ec63a8ae303861a244f880530c5a1b940a2815703660bc4660876f0a16095c23780051c5100ee5d3870912be39ec6aa896d172620dc732800912ba07dc04f84d51a06363c5b28b3915ea2fac70780bd18ea2b8c0e180530dca06bc0d982f1039601242858257084e37fc00283110cba09e4332401f92ca11ec4ae8cd30542202454d856115f90056004895d03ee027c26a80110932126c3848d031b1e123424989b700162d944af8b3915ea2fac4e1801f124a18b43448ba712de235c7328e7b172625b46aa8837027200ec00a8781113e22f463a8ae30466347c6b48052802b00244ae895f0016004424c849b03ee027c00f862d0d1225bc01d8cd909aa249424684930e1239ec4b6813911ae2e4c41988371aaa399457a860516ca129c4348beb174e14c453a8bf706e2270c6818d8f136e322459c8e0915c608cc68f8de3005635a40298c75133a1ab46fb88bd1c1e199c5ba889f101e0bbc2858055072a198c00a816f199a333c66184c11a8e2ef202acb85170e2d442f18c1a80a7181425388690a6229d45fb83711912378c035403b81661c2440484cd0dca06bc0d9820f0bd2019c0b0401f801205244e1895d03ee027c26a80110932126c3848d031b1e26dc644800b15ea18145b284a710d2257c59c8beb174e29d45d8853117ee0dc40298cd900ca25b46aa896f11ae399405988a509ce390c63a8d2f003e17342e48ae30a262e1c21b802b010e31f452c803b107e033c6ae80550f02038404a87d71092012417d8b75177a020c07c40558012004424d8d0317d62bd44ae8b3916ca002c4db81f7013e13545d3805300ca25b44af84990e1225bc732814911ae390c64484a70c0a21a453a8bf709ce31d4697801f15c62ec428988a50b922e1c21b8c7d007620fc6aa853106e200ac0438a590d0a22ec6c78e0900aa203c282809880ab1c2446b8b931cca363c6b48d4d14c60b8c28882db1466361c6bf83cf10b60bc200fcc8900122fac57a895d16ca129c3028869174e29d45fb8011093205244af89b709361c24032896f11ae139c63a8d2f1c8639946aa896d00a614c41b889c303ee027c26a8d031b1e002c59c801f0f02025415088931a8a2b8c1198d1f0056021c63e8a59007620fc04c401f991200245f58af512ba2d94253860510d22e9c53a8bf7002212640a4895f136e124c246849b0e1201944b788d709ce31d46978e431cca35544b680530a620dc40dc89c303ee027c26a8d031b1e002c59c8ae30466347c015808718fa296405287f5007620fc00f82a11126351419882e30a220b6c5198d871ad2353200fcd0300122fac57a895d167207dc04f84d5174e39940a4870911ae390c64484a70c0a21a453a8bf709ce31d46978b9315c6270c1198d1f18fa00ec41f853106e200ac0438a591b1e02f46b4801f1a9a17a453181b305c6216c2888d7f0731007e6488ae319b200240a2814112ba07dc04f84d516722bd45f58067015a007c07983d916e2037406a8cc3194e2a7c0a98055199a03f409c816e815b32445d38d4514be0b8c28882db1466361c6a6883f016a020c6538cc10c3e185c68e846f0a1a0d2a052cc890012004424c814912ba257c4db8493091a) (ReplayFast.packedGroup 6 0x7f4647845c812f06044b5836d12da259416780050c8e237c3d98c8f0d121244037889b033a12e443387fd1485002e3848005102225ac004896f11ae05ac4b280b3059e04ac22d84670302061c0c4847f08ee025c4198b2f016200144b789650166025c4198b2f103e35544b5800908b611fc0958189030e06046b484670e1233140548ba7096215fc5de89c305fe2fac5fb852f06e21c8446b82cf0e7e04f41b682ab00de01b41868337060233640058a511a0629640688d0312d608d46aa8811191233143f180c918ea34bc06a80e6816325a40e488bd0f5e1a3c34c89eb01de0aa432387b310da1d2c0a68d970ea61d4463285070a722c1419b83f507be265c2fd8237045a250445c8b770fc6158c49280b1114d03464b285190c8e237c3d9853910da365a064c81112ca072438f87f70f5e1d2c34c89eb10da088431c409792d60b3c23381850012116c23b847f0256061c0c08709000a204466280a9174e12c42bf8bbd12ca270c17f8beb17ee14bc1b8872112de235c0b5873f07a6040c1eb80c91aaa03444b582cf0e1225bc46b845b0256061c1b6823505560c1404b88b90b022e4a04bc96b08b60b3c1b682ab060a04f40368235019204ac0c481870e1225bc46b8b93028e164c04b8b2718e103464b485750392294c55887af03ea27ac5ba86390b5a049c2db81a5199a282429680df0156071445c8d03045a20fc4cb830d060a33645128ce118b2034400b40df92d61cfc6628009015212c42bf8bbd12ca270c17f8beb17ee14bc1b887210aea294c6aa8b750b5a16dc0d28ccd141214b44b4899d117a31cc0c481871ad21c244b788d719122d945c98075124a2b8c32089e11a8616144c480bb1a9a298c0588d0318b215a44c689870f56336419981ae816306b4167835d14522d0405883b7121103566c78401039d002e055800a819325ac1678467030a1c244b788d7000a002422d847f07a60f5c23b812b0312061c0c08d69102233140548ba7096215fc5de896513860bfc5f58bf70a5e0dc4390816b0e7e212c48780c91a060354004896b02d6116c0958187031225bc45b82cf0e120db411a82ab065e0c144118075080206b42c9858107f20edc45c892481ab25a42ba81c90552294c3d787b303ea049c5ba85ad0b6e06946668a09107e1f2c52f80d5038a22e41168997061a0c1466c8a3119c231646fd8d870056034451940d592d635a44b7884b0e7e00245f580a9174e12c42bf8bf7198a15d409585ad0b6e06946668a09177a25944e182ff0a5e0dc43908a53107e1f2c52f89690302001446b870908b611fc40881c90f5e2d9432089e11a8616144c48c591bf6361c0158a33122a363c6c181471ae2323c6af80d31a7103466c781ad07d635e2067c9651022235c384822103920aa433e87af0a322bb429c40c9916e11dc4b5870912de0b3c00480ab06ba208c03a8a29035a24945a080b10b0d02fe5b2882a817325ac06d836705f102de272884881630fec58c8377175502be0c48187050d02b629e81ab1856383416c89c481532d9425940a596ca20aa047c965011e0d14743409d8a3213ba04cc58f001205fc4b289b70302001428e825500721854647814f0432143a04acaeb179d023e323855e801f02cc64581fd001d021e16a896881072efc0f6865b094901ee4ff80150b7230aa03ac14702922292035c9650d4e003c0248ab10c72170c50e8e0080cf1a3c34c897c80cb1504363405d92da20a456e4055922a00aa029c5b1165e27fa023c541173500ee2f485e71b4a07f427286a680570b7c12f40138e1239ea008c24d043e173a007cb2f1c9d002e1b08b6d06a900160048beb12ba2bd459c809f03ee18144af8b65094e21a40058005008e25bc26a8dbf00ea04644b28bbd0afe19444e180b30f8a2fdc007896918e622f43f886ff083a1c3c6a280110932126c4db88a51b1e340c2dc848701c218b47078689174e2b8c5d8883b197e350c63e893310f602fc0158d5500261bfc45e88a50b7210744b287c5016605a401d883711ae2e4a009c087016a296441f833105c6144416d8a331b0e35a46a64011801225744af896f0016003c4b4841d000a027c6df89650f8a07dc08c807b155203dc0978417003e004c31680c700221054507839f07f2027458c85611b190046004895d12be002c4b780051b7e2594007809f12d21fc437f81f7002618b434481db0302019c0088969117a163c490881f154a23fc36140119aaa31cc5f58af516ca129c5d38bb1197e31f44e18bbd16722aa4571883b1a8624cc30288690afe2fdc43d80111a06194438780bf00ea135420e8d450f8a03ec6c780530a3605d2029c087016a20fc3e5833105c613cc16d8a331b0e35a46a6402b92d2207c55288ff0215004e0048beb15ea18144ae8b65094e00146df865110d215fc5fb800f18e61c3c04f81f7174e2ec465f8c7d10f602fc00f841700ea13544af896f001625a420e8d450dfe1fc445e89650f8a046403d8aa901ee0e240238b39028e05145bb8c630ac200046c680131aaa00ac002800912ba027c0fb811900f6007c0a2856112be25bc005800f12d210746318dbf12ca1f1455480fb0712011c047851b08a206040d8817480573364043802b048a09dc5758bab046e1044501402b9a0629646c78b65094e2e9c5d88cbf0c0a21a42bf8bf718e6)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc37f8d03030225bc42580b312d60b3c39f80090152001444885b9007233645288a5914be02b45c38cc714d217840bc85c10c562ac41b38dd1092100ae07f809508aa25a42378b9509ba1bfc0b8853f165e08dc4408883009a004c03580a7122e22440fe851d015e29e426d802b14fe2c14347806704aa2a1c40387e6815f191c2838b0480d725a40b886ff116e259405180df14f2136c007802b0a3a01aa051c69910260592035c96501aa29fa015c02b12d101364b481710dfe22dc4b288d510be21843d98a7909b6003c28e86390057190c1fe8a870e5500a646b896e802f11fc37f89650166148c01c813f0b7201aa001c009015225ac5d38965001625bc05982cf000a04ac22d8467030e06240578185012a25a4681800300523364015809f014e22e45798b4b045a363c4cb833502ee355466284b10afe2ef44b289c305fe2fac5fb852f18e61c3c390896b0e7e294452c8b750b5a2d942db8c2500fa31f44f080168057000c6aa800912d604ac0c3800b031202546818cc501522e9c258857f177a25944e182ff17d62fdc29780af18e61c3c390873f000a25bc059845b12d200a466c8a5114b2032437f88bd08ee35a4233816b059e00ac4b58009015e25a445e8187031202546818c73059e119c0c2847f030235a439f8cc512de02a4002814702922ddc6c788ab045a265c186833519b205dc5288a5901a2297c17184f305b628cc6c38d4d107e2b2403e85b716ea16b2015c925009a0024492847708fe06044b5846712ca0b3c002864711be323c01581e3082228642cd80db06ce0de411686af0972032c0628c69054a0e72026c0a301ca297c0568a0f035a2d2c2068c691432166c06d836700660de411b86af0e5a030c02640179592350c41f8933160e005a056c96b0e7e33146c782e309e60b6c5198d871a9a20fc564807d0b6e2dd42d64029830225ac23382cf0a460c344cb822d097210f401480ad0fa103964b582cf198e29a40bc8367113900a637f8523061a02b401489968147028c4b540d19afe225442e87b28193235c4b740b190c21eca051c8fd112a0d9c58040398a460c3405681c0805706044b5846712ca0b3c0fa89eb191e18e40f181271caa24c4022816d074612e2001c96f103e25ac005812b08b611fc0c3818108ce001446b8013005606fc45c8c1f045a0abc1568089095e0e8409380030f6621f2015c00912d6002c4b7881f11ae004c09580af12d21bfc0c48187124a2d1c20c8a0f07f210341da4013828e25e2005c96f12ca02cc4b58009015200145f588d70016126424d8d0310221c2473d8b9312da20cc22d8b2f13a635a423f87e300261c2473d896d12d60b3c1b78b0108fe119c46b8b93106635544088d8f177a25944e182ff0e7e331409e8235055601bc1868337174e3364258857f17ee14bc1b8872114a2296401585e91b4a00ec0fe800f05a613941798215069e1e4c2df85a30566127c1f281cd0ee100ae64480c901a231d469780e6802725a40e488bd0fee00ec13587af113e1a3c34c89eb04aa08840778639055221b406884f107ea2c12005c96f11ae25944b582cf001202a400288110e12002c4b6881f0b1e00e44b481c90162028c05580a71a06004c6a9896b0e7e33145d384b10afe2ef44b289c305fe2fac5fb852f06e21c842ba8a5314b225b445b881f12d216f4384881103922ac42c788d701660b3c0c084b9000203940008709102225a40e4881f1096235c4b280b312d60b3c39f8cc508fe10ac5668d69044a297c1eb8b750b5a16dc0d28ccd141220fc6a68d87005624546c18d711aba31646708cd90f0a133a072c45508de2a8430a850703fa1662009cc4308a2004c5ca847f03ea00ec3d740b192ca25bc005896d116e207c01c89690b7a1c24002881103922ac42c7800901ca25944b7800b12da22dc40f803912d216f4384800510220724558858f12d60b3c0c080b1030225944b7800b12da22dc40f803912d216f4384800510220724558817111ae11fc3d78acd0d1e1a6403a88af191e037c3448919092219f42838098816311542378b951542248c06f814701610396621861b0dee2e5401d892281331d2c36f81fc8073002c4b688b70b1e25bc40f8005102225ac00488d712ca0b3c01c80a3013e0264053896d116e207c384881112d6235c4b282cf030212e4000822901ca25ac114836d0e120b3c215815d060a160473d40e588aa11bc1a38e7b1b5a22bc2c081fd0cee09541788ab11609026622886f708fe2154487801303ea059408880e109c61a1c566825b13f900e64b5836d001625b445b858f12de207c3848005102200240b58965059e00e4005896d116e163c4b7881f0e12001440888d712ca02cc4b582cf030202640c48187001625b445b858f12de207c3848005102225ac46b896501660b3c23f842b121e39ec03a8593012e2b3407a84e3038e19dc2df8b2f14da093c5e08a2b0971026622a846f068e2154443807501be29e44a482f1038e003c128823f10ce2cbc28e80990b9e37a430488630c7100e662184510c361bdc232847703c200e451e885500de08dc44482f901720cbc185816d095a39ec03a8403081e0fe42148593058a0b1c31585bf023e39f2009c013028e076a070c8831102027426440df92ca191c46f80d59246323a058c8b7103e235c4b287c312f2) (ReplayFast.packedGroup 6 0x25a44b7800b12da1c240028965014622dc2c788d7000620dc4b58187031200541f883a907b6228445c8273005e290c11b800d053a1ff4461885307da1d843b2876700ce193a00ac00312de002c4b688b7106e208a003c00912de002c4b687090032235c0018837002600144088965014622dc2c7896b059e07240b88007198a26746448009015225944e18bbd05fe2fac4b7800b12da1c2400c801712ca25bc005896d116e000c41b8709000a20440e481710012235c00980a30b1e25ac167800712d60db44b788d7001625b4001883700261c2445b858f059e00140c48435002a0fc44508a43014e00bc00687fd006e1c64263885310c6025a00ac003106e002c00a896e802f31cc5d18a4d0e4222dc00188370b7a001440881c91562235c009884b1aa625ac39f8181030e06245d384b10afe2fdc2ba8a5300360fc41d488a11ad222e400b8b2719b22b242968a5f003a25b40b887091022072445b85bd12ca028c2c788d712d60b3c1ae84c711be037c3478c8f12321eec344867d02ce026200ecd03107e35346c380551b0635c46ae8c5919c233340d280a50b6d006e001896f106e25b445b88228033126473d400783b607d400c83a907560f8c45c81d5003600ec36f8b9504761aec3a583510e3a115c02483ed0ea21d4c28c856f0dd211fc0038162803725940dd86db0f5d00664b688b71045005e0c089650a46034c6478a7e802b25b445b8822801725bc46b8003106e0e7c3848b928007002c4b688b712de207c004800302fe3404411400b801225ac001817f1a0211ec4b78e6508b5000e4b7800512ca02cc0018831125e17ac00a896f000620c44b582cf08ce06140058017000625ac005800512de259441880b3117a1bfc00c88d712dd006645788ad0b7209ec37f866f135a25942f5892f1062204439289d3137e2f9436f84a90e2e1d3427185571c0d005e4b4813d06d619ec1b6823500da006c5b7888f0e2a28745c9401592da163c45b86e1179a150438985b916ae22bc0588c26801f22dc4b788310166235c5e687090b7222ba005c965000617ac4b78831016625ac167800511ae002c4b788d712ca000c2f5892f106200147328811003a2f9c0fe851d043603bc154400b92d204f40378e6510221c243008901003a109459781fd001e053427288af0db2212455885cd1281000e4b780030932002c4b6881f116e208a005c003091a124c005896b059e119c01f801511ae25ba00ac00912d605ac0018493002e116c23f8d690936340c24c8d8f091a002c4b7896501661cfc66280a9000a2fac45e86ff002a0d3403a889f11ba22b42dc8d55088614f428e85e916ea16b443486510afe2fdc00c800917d602a44b5816b002e2dd42d688690afe2fdc328845b08fe35a42338965059e1cfc6628005088e191c3d984cf01a22a040938cd9126205b44cb823518e61c3c3908a5114b2297c171851105b628cc6c38d4d107e2b2403e8cbf174e2ec200cc02918e61c3c39080390032294c52c8a5f05c6144416d8a331b0e353441f8ac919b2203403d403f92d20dac33d836d046a00fc15c8031010e0aac203816d0b36040402f401992d6119c1678018807331cc03e8cbf174e2ec2014c96b08ce0b3c33d836d046a00fc15c8031055605b40b1805f082204042cd40199afa35fc44a873507a2006458084db07420dbc3944017970a2e1c0b980e4800725ac004800b02d602a45de896513860bfc167873f198a25bc0028beb174e12c42bf8bf70a5e000c4b68d531096207c2c788b7002e310c22886f71ad2119423f8477147a0d1c42a8237110e22242b8802911ae25ba014c01303b607dc0f58af3005225a463a89d9045e1c3c68183d70e4200ac6c78b7511c22ec465f807d18fa294c52c8a5f05c613cc16d8a331b0e353441f8a09199a016c12c89e0805725a45af896b06da0adc08689c70172036c1bc80c3073900a60fb81f512da207c00988b70b1e21544418881068e259405180b302e22e54597802903ee07d44b2851d0bd2023c0788a80805310940fe86a711560a0402484150a3202740b1880700ae1ba200bc00312da22dc2c7896f103e25ac00289650016028c05982cf0302061c0c4802b198a0024054896b174e12c42bf8bbd12ca270c17f8beb17ee14bc0c4800b030e03fc639870f0e4225bc001896d116e207c4b485bd012a340c0c0884b1aa60b3c39f8005085635a4014809f037e22e45798001044a005c08183d719b2294452c8a5f15c602fc2db807d18fa2b2441f8d4d1b0e01546c18d711aba31646708ccd1266350c4f08b75091500a6004896b0016000c4b6896f103e2e9c0c4818701fe00a40098d69085611dc23f8cc5015212c42bf8bbd12ca270c17f8beb17ee14bc639870f0e4222dc4b485bd0dfe025468181810b1e212c6a9816b01660b3c39f8005124a0134507841507f201ac37f86fb00722cbc2dc8e5080d733645288a5914be01ac004892512ca25ac16780050a32191c46f87b31502323c093868903c624c4248816d026201bc1b382f680d72dd46b4818712d6062404a8d0318e625b44258d530e7e3314035896d12d60b3c0568c7317d60cd41388b650b5a16dc63e89331a8612f44f040ad932e08dc429859f14f101ae6668ce118b235746b88d8300aa361c6a6883f159201f42db85ad0bc22b32026cd690856)) (q (ReplayFast.packedGroup 6 0x1e9c481896f081e104c34481e312d6140400582cb01b616e414c402592be22f4001896512de0a242dc8500803f39944b7401d92d60b2c580401b92ba2ce457a8c7512d22d944af800917d6132c01280e3006a013a00cc1e106ad005e0bd81d2802b257c0a3896f0023000c7328970801b32dc318400b846e08d44b6858f122219aa003c9710f1220c4106400585ca1442001c95f0e120024003817f1a02000c4b780050016126c46b8811172602f441a801080170024003817f1a0207c44b781db028a01d445b896d1cca11ec0bf81f1003e15846934007800625bc4b2800b0f8a001a005c96f12ca000c002896d103e163c49088b700ba1be40fe80b31916235c457400792ca25bc0018005000e00340a3849902b6002c4b44013814e09fc634400d92de1c2446b800d10662e4a006c00512de000c4b2800b12d2001c05986f913b22cbc1d84007800600643be8dad000e330c004800d0932051c002896f12ca02cc46b80030df2002c4b48013002a076c0f581f9073e310c231845f1896322463a8beb174e02a40fb8af310221c2400c8b7511c22ec465f8c7d1922329c666823b0efa20cc284823714e2355436f89e70daa071c20080171a0612c42bf8bf71a5e2a7c23789c3177a0bfc29783710e4207545b2801b040a2c0c2c4808b0e6a27f46a187a30f3a36c45718bff19de19d44c4854f14a6282466c80bb18b22c2c52c83311aba0cec58b807900a9006e558839f00121264621845f08de051c0ed81eb03f225a42008431088e14343088591077e1c741e383d11bae0dd4160857680330024006839f000a25bc0018965001625a42008499028e02cc46b86f9002600540ed81eb1886118c22f8017165e0ec200bc49901560b741b08070802b061c0c485930029004e408839f11ae0004170822b002e1602006c96f11ae25940598003000a1c24408801312de235c384800d10662e4a006c00d0006259400286f912de02cc59783b0801b0064002896f000625940058c750c0e1c240038cc311ae322400480a917d602ac702861b174e11dc23881e303c212c45b28c4b0afe29345fb87211a5e00344198b92801b2a7c5d38965001631d437c800d1aaa20446c788d719122ef46328785029a3364184882b176232fc63e8c91194e333405a8ce10a5a006c04d80bb1b9e33b4677833d130e1f3413882130239006e38488d7172500664b7870911ae00644198b928033259400c800512de000c37c80b3165e0ec200cc189030e00144b78003001625a440886f911ae02cc16e8b6d002a00041d2893f002f319433b814c802b06240c384b916ee10f401784250caa012411d400b8df229f438481fd008e3192003c96f11ae25940018005059e002c24c86ef073e114c0c3818908fe204437c80150d5a001a00ac969046a10042c9815918e2138433b8001029a2aca005c96f11ae25940598003000a1c2440880130e1225bc46b800b106e2e4a005c00512de000c005896912ca1be400688110e12028c46b80b308b604ac23f8181002a232445d89fb09f608842c886190d12173400780010efa20cc36a8189030e06044b28005117212e45bb843d191e10940e38e06802b259437c88d7113d004e24d80bd172600464198b2e801f02cc6328b2f016d003638488d714e207f4448400b92ca1be446b88bd113d001e38488110392259405188d708b604ac23f81810f5e1a3c4f580ef1c221434587891b0f3e033a001c0090006001c0bf8d01106e25bc46b8b22800f000c003896512de002c1cf8e648017003c4b6400792d600240038965000620dc167896f11ae1c24005896d0026006400681db03f207ac00b83a9075622e430d81e3003a00244b7896b0e1225b400c800307520eac45c861b11ae20dc00981d5040610541f881db03ee07d445b858f000a204405180b3059e05c400888b912d6010c22186a300d2006c5ca8014802300444b68811014600cc06580cd033a0384597875b0fa61de2008cc691142110c351801b01021b7c5ca86bb0eb6004438e876307da162c218888101c20c6c190856f0fa6140c0248e58803b25a402186a300d200542378461147a08dc015401792de235c00188370e122e4a00ac1150ec500364b7896b000e1c24005896d0032235c0018837002622dc4b280b3059e00140c08187031210d400683f1082a0ea445088b9008610f4022802d18d225a400a88df002e1b7c35d859f06a100364b78003106e003200bc8df006625a4408896500122cbc212851d0dba2afc2d3821901da032c0a7401592d60b3c0fa8c8f0112032c06688f4801b1c2446b8b9280171c244b788d7000620dc1cf8b92800f25bc4b280b313862ef4001883712d60b3c39f8cc5001202a40028beb1912235c005896d1aa6212c2c788b70e12004c00c800712d231d41b68607001a076c0fa81f715e6009c1f883a9075635a410188b916ca2e9c0ea84a7096229d45d88bf7197e0dc43018c7d0e42294c00a80170bd2006c36f823b16ea0d440248c25040a364c521835b084633343518a090a5a297c00e8ae30491009e4b7800b12da000c41b88b7104500764b5873f198a262405d8d4d1b0e01546c18d711aba31641b28d03130e2f6418f8cd88037204459780270849005e4b288df12da2ac453c849100de067200ac7091022235c0f481c709c62cbc088400d800e) (ReplayFast.packedGroup 6 0x25bc00280171986000c4b888310c66060400487c512ca07c40ed877f0f0e19646f9876d000e235c7328dad0016123c24a83f707c22d544b48ba700360d0c4e9800d14e220f44f3802913be0b0c47782c7034e2b6200dc00312e212fc00481e118ea32244b281f1125611fc5df877f19b2340c5b284b312be2fac4ae8af509aa04e459c807f064e335c2538b611ad2046c0f680dd18762fdc024815505420dc46978741170a2dd43f489ab15c6144c0e187210db2063400d84cb0fe637f463e8a51107e261c0f987cb131a03e452f8d5f0ff637ec010401d92e239944af4017800625c43e2896510621dfc32c876d003a005c6df401d800625c44188633030200243e2896503e2076c3bf86591be61db47328dad07ee0f845aa800b0b8a0d7c00b89690062031c0074017935a274c3d28508801f000c4b88dad12ca07c4418878708fe001c4ae80dd00fe0c9c66b8049024a18ac0c580508017235c2aa81fd17cd0016001897112de20c400a895f001e00143c7878d03fa002c4b488bd0dfe28744574005800600644b7800719b225ac39f800917d625c44188787125e2d94259801712d2003c4b28dbf0dfe26b4571882b03da2fdc6398cc512be249c49584850fde31545ba8641040201f456485a1174619c43908a531a0620fc3e58c7d00c607c45df88d71cca36b40068811189e2f9c20a8c9b003e014c3a688b509522e9c02484e30ab2153c6aa89e1141635a45f68af31616353402d842309ee298c666802d1312261c1e78c59131a361c6ae80048023000c4b888310f1e257c3c681fd0dfe22f445788d50e06213424289650bd624bc05982890c42321c26c83f300221a9c597862300ce17ec4be8acb0ba618f42ee84d680232574475801c8017000c4b8878f0f1a07f4520896b03de081c1b6800b002210541338401005e00ac4b281f11b7e018c175812519d612d46798541109100be15c82a2805725ac4b888310bd624bc7158c870565008658b8ba4800b0bb43fd89150009005e4b5896f000625c400c88310f0e24bc4b28063001e36fc0f8847f002a257c0f7820706da03fc5748125022637bc2ae88311cca099c0138d3a801f25ac001897112de20c400a895f0012235c3848e65004229043c7878d03fa22bc5f388b7119225a40ac836d00162c040158811002e20444b8883111ae07f45f389690e1222bc45d85eb1cb6003c05187bf0b9a172c110829a802f2594031801712ca07c4014817b15d2164c536867700c1005e00b802f12d205ec5748593021229b2017c9a307ee17140608e6e802f25ac03181f112d20db45808159002e171408b8e6f15d2032c099402b92d625a41b68b0102b2000c4b888310012257404f81f709aa0acc2378e5b12ca018c03f80170b8a00ac4b281230052060408380d7032202441df402b9a26045c065802a804325bc00c895f000625c4732870911ae25ac41880150f0e11fc497896503e2018c0178811167e00344f387410092007c4b48a43004201dc0368335160239a40c58ae91819008646b8709000625c44188787001a279c59f892f12ca00246d68e6500161004013801700660024001897110621e1c497896503e211fc0108123006a060435c819707d2346201acd57026a024a019c8ef1a7500be4b7800312e220c43c3892f12ca07c46d6870912d625740178c8d00e601b419a834100821abc0c5812502f60c9a017c003003225bc0038cd912d61cfc6628b65096600244b88dad10621e1c497896503e22e9c2588beb15ea129c29881ed17ee0dc43908a5109aa257c46b8d031a8a00bc0048019000625c46d6896f10621e1c497896503e213546a2800719b225ac39f8cc516ca12cc5d384b117d62bd4253853103da2fdc1b8872114a2257403f8e1d12be399438488d71912340c019878708fe25c406b8597014232ca019c62b084e35a40198a2b000625c44188787125e2594082896b00c611fc2dc8035030232dc0cd89dc806b25ac1b6897110621e1c497896519c6355c050815d078a0f2456c875c806703644578be7116e31d46aa8d2f14b22a7c52f8ac9107e35346c382ed0a220b9448a8d831ae2357462c8ce1199a329c6488c7d04822dd4612402f92d215d45f38ac916ea16e441f86410f9609040d28ccd19c231641a48d691bf6361c176851105ca24546c18d711aba355409a88b5196d00ae57486c88053012c69e83be803f1c244d6881111ae2f9c38b801e801b2044032883110f221cc00689d2802f164c1fb8016804f1c244d6881111ae2f9c391801f8a12014a00ec95d013e15f40964019800625c400c801d12d20024055801512be25bc41886970d7218ca00cc00312e20064418896e803325ac165835d003a25a400480ab002a257c0018971004e018c087801f093a06b435c8019002e171c5a0838112de235c5f385b90b6236bc09b8b190b0d009e4af801d12d222f4001896512de009614480b311ae04fc2dc8598803b000c4b8801d106225ba00ec00912be000c4b8801d12261dfc31988e30302259469a8e6512dd00761b08009015600544af800312e225ac00582cb003a043c4b78e65093a05440d680191682103c20985fe803b0d8400e896b004a257c001897112ca25bc7328e5b04de1004237891117f500961b08009015600544af800312e222f4012801f093a34d40a886b90032))) (q (q (ReplayFast.packedGroup 4 0x2c9c564852d001e0f8c4b5835d0d5602240118372801f340c41f8d4d14c6003c02c802712b9003e0d28ccd19c231646ae8b171ae20bb428882e5122a360c6bf83cf1a8a218c3aa89e7039500362a2800b92da163c48888b710aa0034427400587e220dc4b885eb125e38ac482896d004a22f44b4854506da01a43df400192be000c4b88009002a00144b6858f1222209c45b8855109e25bc005896503e2003c00681810bf217dc0ed8001073607f450e8598801f000c4b8800912da209c45b89110b1e213c005896503e2163411b88d70e12399445785b90b621f8433781810bf232dc6d681dd03b62ccc37686df07ee0f841f4896912d609cc4c78cd50d2a0db4160803d13ce003a000c00312e225b44888827116e163c42a884f001a17e42fb8c8b030225946df81f1111208dc3c3834308fe217c44f8599091e12541fb83e10b7207f459986ed000225a415b8b6f131e25ac175822f056a0cb2006c97119c616ac1cd878f10be21940fe86310b31002e0018971104e244472d4005802a257c0018971001200644b78831000a18cc3e2818112ca07c40ed800b003a123c24a83f707c2000c4b8877f0f8a25946df8cb912d220c43198181001207c40ed876d06861e1c32c8dad13a600345aa8a71107a07844ef802901d1002e4af80150032) (ReplayFast.packedGroup 3 0x2d4c0468b3f0026032c4e6400f9cca25c2006c0ab06ba0b2c34b82a6800f25ac002896f000220dc4af800312e225942f5892f120a0a2421e8007000625c4000883712de2594497878712be1e3c3c68e2b12da2aec476827b0021001e4b4836d0f7e01a41c38e64800b25ac4b78001106e257c00189710012235c5c983ef07e200144b289a3030205f4006800912d6257c000883712de235c5c983f100060fbc002896513460604003873f19b22d942598ba709620bd40be808503e20f8c0a38cc512e22fac5f38b750b7216c4041866f1bb62fdc3c381350c8236b4297837112da35541ac82411ad21c844f9860314a2)) (q (ReplayFast.packedGroup 2 0x25bc00088371cb62592003c3ef13450016384896b12de000441b895f000625c40048005000e018c006896903de003c1f789a313e60604005400f800625c44af8e6512dd003600080090006257c41b896f12d600140038dbf12e2003400783ef134622f45a1850110221c942dc85b1151a07f46ed866f0f4e) (ReplayFast.packedGroup 1 0x258c4ad8961001600144b78001106e257c00189710012240c0038e648017000c4b880051226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040001000000000000040008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040001000000000000040008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040001000000000000040008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 102, 156, 174, 207, 219, 235, 250] 0x400080008008000000040001000000000000040008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
