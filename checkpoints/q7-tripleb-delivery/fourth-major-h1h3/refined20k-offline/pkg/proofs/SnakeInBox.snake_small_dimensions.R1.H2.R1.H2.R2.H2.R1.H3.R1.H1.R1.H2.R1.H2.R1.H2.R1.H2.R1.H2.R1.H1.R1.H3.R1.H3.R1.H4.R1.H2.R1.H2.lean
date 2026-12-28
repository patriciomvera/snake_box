import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6b056)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1161bf)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f470881)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xd619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456891) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x10a177) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1be35c4f897)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc53897)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11718d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10a169) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x11518f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec4f89b)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2cc53897)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee19c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x73066)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x115195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a23346284d)) (.fork (leaf 0xea1cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x106151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf21642a819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842e859) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1762b45582b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14227c4e89b)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a819) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a631461883)) (.fork (leaf 0xd618c2582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x104177) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1181dd)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d4568a5)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc59897)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x72064)) (.fork (leaf 0x17a2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x118a2f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1161ef)) (.fork (leaf 0x14227c4e899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x10c177) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1101a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc5582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1161b1) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1141dd)) (.fork (leaf 0x11718f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f636c5d89b)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7506a)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544a855)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21e42c855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043f879) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec4e89b)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x10815f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1622b45288d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3e4868255985a0952146cb3d0cb62bf443a428b8b02160c59e864d0e560872087c10f1f850a260878fc084f309e459f42858a7a2ebc299428194d22d1213fc27f0d55087e59e82d5175a087a13fcbe50d5909f63e286e484c32bac130427988062efc202426d8e5622743cd879284d33dcc24f8f7484cf3eb42ab8fae84cb25745f4895a84c7273c5aa410f9f7a043c7df425d84ba2cd2130c70b1029097e4398c1510f109763528bf50d4d096e59e8245043d09563278a1313bd09464b1896516a9093e59b874d18121d2a119c8ed12a508a62368bbf08dd08964aa8c2112a50846599888b0421088616a8b3c843f0b4459e421d915621ca10dc99f01c1055e0ab86f91685086631b8b40842f2cf418982da842b0b6c59e42138a6e2d22108cb3313da196c343420381f2079c473895a84032d0c234847100be126c07b41e186e207820ffc4ff0a021e2a0fec173091907ee59e82e504720b5a0fcc7070f1507d611582da83e30b6c5da82d483df20f40f341eb92ae30744ad41e9969230b456441e792ce258407c41e5889e158c29941e3839a073c0f0c36f01bd077e2b185651035077608a811701ed073e59981cd0842037c19a83a0839b2ccc210808f01c9072e1f683eb01bd07261e483cf01ed071e7ef8fee82bb057472b41c582ba39520e0c15d1ca506fe0ae8e50837b0574727411b823635aa0ddc11b1ad106e608d8d66835f046c6b241ab8236358a098c1311ab9069e0988d5a834304c46ac419d8262355a0ccc1311aa904ce0998d3e831f04cc69e418d826634ea0c5c1331a7106260998d36830f002c69741858276335a0c1c13b19a9060609d8cd282ff04ec668417d812632d209ac135194905ee09a8ca2826f04dc64b4141826e3252093cc870282049c63c4179828231d20bbc34511be2d0a0bac36b09b505ae3ca8be90f2505a63348afd10f5059e27e8509168a1c043c941658f321bc43a941638d861b145aa415f91b229d4484415d9c960004726415b90462094413882901f225f44bf8b5482b3023c042413d966e1d4c5ef8750827332b4657809d8c3e027459f41339a66040c69a41319aa2354c38641299a822e4c6a141259ada35bc08fc1a1166e1cba08dcd5f020e3582066c65d019a2cf208ccd1f1a3a33c45c58cf28143341c0798d088017002c68c8d071a1203f4005812d027634640508cc719ae33a4005813b012634640508d1b19fe34046788cf319ca33540ac8cc481fb336c5c48cdc814334246838cbd16fe32fa005c15b014204ec66c812d199604e465d8135195603f408d811f024a04a408c800b1fda3fac61d400b8016312208cc11918ad04a60988c60824b04a4637411f824a31fa08dc11b191d03f60998c9c814304ec0968093026a04dc6768cef19b6337466b8cc7199232f465f8cb7194a325c07e8127023e31dc63c8c7318ce028463240fd990e320464180fd0279056e09d812d0126340c6828cf119e605146748cd71992056665a8cad16f232ba0a2ccf319e2336c5c28cdc8283050463180ff18c9050608f8c66827b1a6c59a413b999a0414667412d812604e465c4093827604f40968127023e32246458c8318ee31e46398c670126319209ec137193104ee09a8ca6827304e409b8133193504e609a8ca8826f32440018c92826b327c0808ca08267046c0968c8c8237049408d8c7c824b04a40928c6c825304c40948c5e826304c40998feb1fd230e2099c00b188d04c608c8c54825b046c0938c7a8237049408d8c6a824b04a40928c5c825304a40968fe91fce30da096c00b188904a608c8c52824f046c08f8c688237049408d8c5a824b04940938fe71fca30d2093c00b1885049608c8c50823f046c62c811f024a3f8c7f08c30824b002c61f411f8232313208dc11b023e3f947f18c32823f002c620411b989e04665978c4a80172cac61e400980122f74005411180122f6c005410f80122f64005410d80122f5c005410b80122f2c005400780122ee40054005800a2d940034107800a2d8c0034105800a2d840034003800a2d7c003400180022d74001410380022d6c001410180022d6400140ff80022d5c00140f996622cb45a840f7965e2cac5a740e1965a2cc45a640df96562cbc5a540dd91f6001a06bc8f7000d0356468800281a71c9400340d18e46001a05cc719000d02de38b8006816b1c5400340b38c76001a058c639000d02be3078006815b181c00340ab8c06001a054c5ff000d029e2db8002814316c400140938b5e000a045c0070b560012041c0070b520012040c0070b4e001203fc0070b4a001203ec0070b46001203dc0030b42000203cc0030b3e000203ac0030b3a0002039c0030b360002038c0030b320002037c365000901b61b0800480d70d7c002406986ba0012033c35b000901961ac800480c70cb400040618652000202fc1870009016e0c2800480ab060c002405381720012027c0b70009013605a8004809702cc002403781620012019c0af000900c60558004805f02a4002402d80ea0012015c073000900a60358004804f00cc0004025805e0002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xab45d082d6845308a45a1425f84be2cf205dc1050175114629d8b48889714cc5a444478a7a2d22220c48d168910fe3aa8b3687ff0ffc59f443994ca2d1221bca6d168910d65338b4488670014484443194c62d12217ca6b16890446088858e81d303a4599442d90ea2cf2214c8711679107e4dc8b4086630004198441d88d22d0a20dc103027d0ff61fe8b3e8803100459f440388062cfa203c407167d10162028b3e8827041c393441182020212071c0e3166503b60768b3281cb039459940e781ce2cca075c0eb166500d607f8034881711c45a1440988da2d0a1fcc46b16850fde24a8b4483b3076459b41d383a62cda03bc00300ed07560ea8b3683af075c59b43f189b22d1a1f7c4d3168d0fa626b8b4687cf13545a343e582061b921f1c4db168d0f865248b4287bf292c5a143db8ea22cda1ebc74b166d0f1e3a98b36878b1d3459b43c3949a2d0a1e0c11116210efe5648b488013002458d43bd90ee2cf21ddca4316850ee629a8b48876b0b5c59e42d985b22cf21d9c6ab16690ec63578b34875f1a9459a43ad90f22cf21cec6a916690e164398b3c831b21bc59e41378012165207ec18d01fa349c6948d1f1a3a04641c280fd1a4e046468e8d1f1a521aec59a8d091a1a33dc09b8cdb019a33721c2cb33023a2cd46838d0d19ee04dc0c0ccdb0cda337207ec3850302342468380fd0302341c1d68385073a04dc67c8cdf02fe086409c817b02820d5c0bc8c7116d631ca1d6c1811a0e0e145998cf319ee0e7409b40fd99e233dc07e8136873b336c0618cdc873708ac1cbc30d05b90e4e77f82c11e010e4659e8871181a21d20e8c1d1166d0e3e1b9837501bd0e366d187a11b490e2e22380de871303fc48785eb0b750d5e1ab8c8483030604688426784ce3eca1c3c2671f610e160c08d12827304e4658421984323302016c043005a0e8a181c29f053a03dc19e830307510e0e75d83d11d790e066f9882b1be90dfe77f89c31e010df61d0806707450dee3d2822701f20de600280f686ef38c40ab8e2e86db38046f98df5176d0d9e75d89691d790d9659980e51702038a1b1c8ab10dd0d86334886e86bf2a9c2808b4486bb05cc24a435b87522da41d2435989fe0c5e26c8bc309a10a165a183410aaa11a20c3cb3301da2da4074418396860d042a3846882fb2cf40cf82e305b1055e4578b3d062e22ec59a4155849a092c06f41458c661a9209dc285169104ce385878a8263067c156412d8826270c59f41299686110c2708468823712445a240f181fe16ea067c15502ae2cda050c98f13160382049cc2713bd002e0948359023604c409a8d4f0266060c0be800b012604b409d8d2f1a3a34c466d81450142337466d8d1f1a3a32b465780cf0cea2cca050ccb51992028466e8cdb1a3e347465e8cbf01e21a4c59a40a199ae331466a8ceb19fe028468a417d82fa33940c3811919f5060e0c38119030633fc68b800b1a610d660928d78825336346c583591af604a46be4359826a352c0d381bb031f04946bb4135831e0d640c08d17026a060c68043599a5a06046888d071a1234ac68f8b8d1a39060609a8cfd19f6051409bc12719c104d6093817d19cd049e0c0835906b604d409b8357024d0d6e09c8cb286b308646614357990217c464140079c7a001c71f43559cee001473c432b9d0a246474342c39e5a0b0c795431d86560c745a18f8d15363e3a195cb371f1a13cc7c7431d9f1a0b4c7c7426784ce3ebc18e8fac84cf2d0c1338faf06563eb2133c267169106967e781111fa106167eb80091fb1060e0be8ceb030a08640968cc682fb060c0d2813902f9069610c8cc4827332b409c8b33013632ba092cd6d034a35b40928b3d0e6a35ba0d2cb371ade06945a34353968239a447a8e6a86a31c2c452881c843332f410c8cbe869f347468f86d70da203e21a5c10501ed0d26413882503cd0d1e32585c30b7502be3c78337015e03e21a2c333107e094219bc78b016a1e3a199c841108a079a197c3e107ae03da196c8b50e0a1e2a0bacb4709fa05d2195c54b06530c745a143278a722d22192cb350cd20c8e45586a486432cdc0cf84eb03a50c7e3a78b36823f047c39a8b3c863b2b3c2a78b48862b1ad407c430385360a7415080f707a60c0c5a9422f845a08bc06f4311911e0be459b430f89be139c5a94309968e13ac0cd84d2860f03a4077888b008a2cda182c1dd01ee0104077430389be0f541d442f79686138c2228468818f126c24e80f6818b031406380de85df117422d80de85db2cd435480b10d490ba60e483a285cf29145a142e1853e03da16fc88b111e2ccc21082db8132039216acf7314f23dd213bc27316ea09da169c4e5168d0b460a78228859b2d1c26c8bc509a507c659e8313032607c210dc9a104350a2e2c0828b11162cf2162c91101c10afe59e888b057d099e7d68faf04ce2b4459f42c3941e2d02160c9d3139a03e215fcb3d0e561934455825e857b36a46df42a39be60a8c6fa42bb967a1cac43c42b7968e113c27e8298856723cc552822485632d1c22784ff05310abe3828814855b0b4c59e42a98dda1b92152cb4709a22f3c26a41678a0e059a14cc4d1168d04367ce810d1f3d0a3e4f6828e852f3dcc7ba8a81150603e2089c11316690a5676b8ee882173cdc0858f3885133ee41444293979214ea148c4430a69)) (q (ReplayFast.packedGroup 6 0x10fa0a0c79901f1049e6f988351be904660938119028115ce0d28047027115c674d8eae8adf368c3d58da4805303a401480e4841f368c1078da483b32cdc07b84cb007e07622b6cf551ecd15ae6d187a51b4915a66e48dd08acf045c59a42379be620e46fa40b7903602dc40a4235846a08dc06f4565814602ea2afc957183625622adc5e312ad156659e82eb032608822abcda30f4636922a7c8230a9d154e2f68b348a272094289412f9a3e3474095812f01ed0f961f280e08a9f20a45aa454b9dee3c22043c0870821150672c81771cb514f627e83e284b70c3412d453b83ce03e429cc8e712b902b61e280ad078d14de09680f683e32cf417581f08a6b209c07c45339ba2379a298c445168d14be413862b103514b659a8a15166a18cc2f683ae8a57170407840d38dfe209440e40b981a602e440e43b187622fc41ce4525968e138c1664523969208e4290c54d0771147e5a381ad0a0e0a6228ec70b0c662bac40a451b9116143a194c55906510d0e44182ba82ef05dc1a18b3e8a330d7c28389528a2f13ac02283a08a2b038428080f08a271c0c40e45119106143e395887a83b32cdc0e98b9103b114361af84fd12a5142e0c68c0b0859142631386b30d61141655281328a031ce439b80e089f71cec1f744f98336037a06bc30b05b902be4a9895701ae02ba27bc7330e62038227ac5c701e113ce0a3816f083513c61d18bbd074d0aa639882a889cb03e40f388e912b908be0d68197166e220c08f83ac827f037c117813e89b729d453b80f8813b0274599444587de2e8c1f1438b888a0e2a16dcb3305ea0b6a26cc3350661135e5a4854d047e0c9a26ac249048e037a269cb3305ea0234072403d807a130a180c2eb060210b2268c16d083513360ec84cb840e082c07b44c581320ffa261c34109de0e82260c30b05d6064c16e44bf807606c401a44bd946628d4070442393d2108c59f44bb967a1cac44183bc89732cf439c8671031903b659980ed16ee039a25bc4e106d60fa225acf531ec906fe7a38f23037d11f67818f1288eb3b7c77a44719dbe3bc2237cebf1da111b674b8eaa86a73a5c75841bd837a0d4a235cdf91c1d09f613e8de286f737346f143779b9a37a20d5c1ab1b7d04960928d9a86ab36046cd432b824a36520cecd811b2905ee00383771d81001e00383551d59001e195817b033a001c730432b86563a620bdc37b02f611d4713437b86ae11c47084357863a11bc6fd431d84fa11b46f2427d84fa11ac6e7427d83560d5c6e041ab833206ac6d54199824a06646cb41598202004c0e58158824b06240928d8284cf1e8c111837a838f1cdc51781030e0e1bbc13e4127824e11f20a0c1271a1a050418e8d248313049c0c481c71a1d0436086826688f311e413344af9ede3e02256cf711efd12ae7b78f7e89533d347af44a39e9a3d72250cf1b0389127e77e8f0e89373bec78744999dfa3c3224bcefb1e19125676b8eea89273adc76544919d723b2a247ceb91d9912360dc8ea282bb386c0ae448b9c3a0572244cdf11c09121e6f78e04890b37c470344839b8e3762005c00b1b6d12060058db488fb34340c4412788fa049c671447d99be33e20c2cfc7030906ee7e28184834f3f1c7e5418f9f8a3f2a07ec0fd1b3d05e607e8d9c801703f40058da0826b05e46c240fd88fa063c0dd81a701fa04d46a6447d82f2362223dc1791b0d06167e48184821f3eec08742679f52099a1c3cfa7070d04367c5810c88f33e2408642199f0e0862161cf850431071679481c483833c9c0e0410b9e4a042c1618f308217042c79e43779d520d561958e948373399c0dc41af9cca06ba0d0ce6303410d4e72f819c8657001c19583551cba0d4c736435586aa39ea195c32b1d110576716815c831738ac0c5417f9c5205fa0dece2502f5001e23a81bd000e388c1bb8e32800f001c72044759c1a11c66fb846f9bc211b66e5846b9b7a0d5e6d381ab9b2606660928d7e8313348c0a04125863a04940d581991a8a34840c44125824a35c218ecd0b038f337c67a413998e604e20d2cc71027106160e38185034a3f520c2c1851fb9071e0e3831d034a3f4a18ec1851fb504360868f9b063a3e4a086c10d1f45086610c8f99063a3e4210cc10d1f4107160e282c31e6907160858f40838307041618f328383042c79f41bf837e0b0c79741bf82163cea0dcc1b9037e0d4c73a41bf86aa3a0a0dcc32b1d2106be0d781b906a639ca0dcc3551d0106be1958e8e834306840d783531ce106be1aa8e7e83430cac746419d833a06841a98e6e83430d5473e419d86563a2a0aec15d033a0ddc71d419d800e39220c5c1c503160ddc71c418b800e391a0bfc1c102fe0ddc71b417f800e39120bdc1bf02f60ddc71a417b800e390a0bcc179037203f46a481a082f304946ba4141828206bc0ce818b1a8d05060928d72827305fc10c813902f605040bc835688ab17440238b32889311545a2844914622d0a234cf9506be3e5a233ca350dde1f2c1f243619e423c7c1b08f1f08463c821b0c9e9167d04fe08181a902da04fa052cb3d11560d82042c101017a02940424465967a2bf41b0434781fe0d1a154c10305510b465a1849d05a105960b28b3683eb2cf417281f482bf00140af41e583ca2d2222fc7a30446347c68e86c10d760dec0958b32862f0c5c5a342d7967a) (ReplayFast.packedGroup 6 0xb7212fc25f070a16145a4430b967a06b418541c5966a341c0c0811882eb2d1c222817507c60d7c05741a1838a12a20bfc17f034104d609a8db08a8303f46d944a98b7a12a20dcc5bd1eb506be0d7854103723a9231fc1af1d4118f60d78e9e8c772d0457842fd818619b459a42f985f22cdc17e8899166518e6061866b16690fde00f83f681d72ccc08b860301d5131659f8555098912362468b3c83572cf445581aa8b2f1cb42cb4059817e01622d3c5a7168d13ce1a18b3c897f064427944b7896e2d1a22bc371097d0d765a2856306b905660068158832b015c0ca436988ae0da21a3c5e7068d12864b7832f12ee12821c4c5c7071116de2db8b468a17142c59e435588f60d5231bc587168d18d65a482ef077118a632d88a50fa2146a2c4c44f1689128e5a381e1038313841f740cd9e2e0702065c5ed0f15032606480cb01bd030e06180cd16650d861b084a2832b02fc0ca85888c4f0b545a244838332120c15e820f1b1d106627585a3074500c620c8b4106fe2cfa017c02f006209d2312c915122e187a2e0cf050217170478a810a8c47222c30d46218c3e0632026c04b00a609d2019c033009a09d20a0c79d0281187e3e787cd01c1187606880f888333bfc20c8f008243007c00e8d1f1a3a04bc0908b330b562cd2188cb3d0622186e1c28c13085111f675d8bc71d7906fe23e81be8c332cf439588a50779185e4cc8b408c2b2d1c2758614858b244c162461587d21cea29cca090a7116162c28b011679184e59a8a13075d184659e818d17ee0ef2307c81b18062062074c0e91665183603680f68b9337741c08de71bf915965998cf30b910fde0ee856485c30a741704065888201941fb45799326265c070436987d60cd41b48578874300ec1d0436d9c060db46ee8de684ff09fc59a460b866a0eaa01ac0df018a00d2304c5eb0c0f1cb42e180f0874b049c11b80f887131cb41c443478e5a0d1a10ec2fd05ca087459e43a3874a2eec1d1460589c20ba2181c4e10605180e05e80bf01bd00b61be802d01ed18062de8f588bff2cdc0cd85f48783221c54a83c08bfb2eec20144a5894a29e45a245fb8ce219bc07045f7967a19c42fb45f9967e101c5bb84008bef01d403885f7167910d64538814813b2d1421b8c050869026e04d809c8beb2cdc27585f48bb3164c00180f689e3176459e430389e2010418145f7910613dc21445f5808a0742174c36b05d117ce50482b28acf196c33985670bbd17be0a382f504e1145e21085168bc7052c20e45df9666010421080ea8bab10842ea45db85fa09c225dc4bb1679173e39583c684232ccc2e782108bb3229425c45678cb619a42b38b328977229425d45d7910622240e94227812e100a061c0c30cda2cd2111cda31b4a088c11380f6862b1acc18a45d5868213841d0405583a201540e945d3921a27b44ef405b84e2016c13a45d18bda0e72037c06f01ed172e455851085232d242a3829089af2d242e5845d09ae0bba2e5cb490a9a1144223823d0395135e0e584d68b9304640c4858f1a0d13d633287330bd213d22b9c54d07fd0876334821c8943041c07c448d877a2fec1d64455953e25942af432b967a196c57e8390835719341d641a5834a363c599857319e60cac15e859503550d861b084a0837f11541b081be82170d84085447b834a11ea0dec541037906862a081a0835f15040d741798a82123209ac1a502f104960d28134809301240d2812481fb069407e4007834a1504024800684fb0694024827c863b0694024831c82f701240d2854102f63b422e2c049034a0caa1abc049034a0d5c7074483834a01240d54199834a01240cc4189834a01240c44119834a012408c44798016120a09cc13908f1043609c810c843304e410c42c382720b0a254c4550951128e22a84a283830d840e041c586c23c740e245c188aa3d222dec4551e9505c60b8841a83eb2cf418681f486c70d8c59e45bb823e2cdc0cf8b468b7306d40db80de8b6f0fa45d283e281d303ac5b380e88b6b01a407b431f966e10fc5ff831e8b672d1c28381b1053116c601d80e48b5f17b455289528b5b37cc15c8df485af2cf417282d68b57347c35d8d1c876b2cf418680c1076916a602481a503320af41c645a789d6067c2d2c3ef17a20f9a10acb3d05d6067c10a45a387960f345a940e79666039c5ba80ea8b43176c2df80f08b3f2d1c275819707d10b6e599804508420b6a185c30b042916760878387051216722cdc817181e2052253ca79094e2d12240c88b01322cca005c1a50902167c6c784690b36002a2cfc179001511a61078d7a88ab2d1c7a184491e8906966a080cf1a8504e62348b468093012409c84550349012659b81a5009204e22cecfcd0309166e09a80fc8ab32cf406083130ab1166627e84dc8b2f199c2f384f48b2b0e346be4039966e00e4271815303a1164e5468a8b01f107c659e80c103e1164633385e701e1163e68f811d1a39037606e842e8b1b198c33380e080b301642c4458b95ca2bc42234589807200d2054c3b301520eba2c1cb350d66189c1d9457b89fe137210fcb3d035a0c4c10f424f966e2a6437b824e85a70b4c5a14579869a0cc212ecb350c66097206ec0dd086115de35f86bd16a9088659e82eb033e08822bacb47033e138c1f7416b8f321bfc0b54165966e1e64378816517c6))) (q (q (ReplayFast.packedGroup 6 0x229421bc7bd10f50f4e57386d2876722943de818c85c30f4c17043159dda3bca140c5470396111a054cb350c662d145758583076602a426d8281086e1c0c475831485b32cf4171823905b11b064b385e512bd034606884388c930af41bb455995d618cc45a81d78e16166a0eac1d716ce0752259c6490a6912c676286c088bf193445386f0881707140c0855919e1048e68f81231a390d2e15e834b1b490fe65a1840b17220fe2229c31305b90d2e6be845f166d0a5e7b98f75052e12cc258834a86670014229419183220cca375c4b108151a9e0dc8f6a890733c46be86eb057a001424144fb9d763af427d86a683e307140c081f119e117262e482a31bf9174659b80450ba1117e15e80c308be368a0c5ce1703151bc63de888508591bbe6d685348ddb15ac1d246eb99e22ccc6be8b37057a030c2ab834e84cf099c6d246e99d861b02373c16309b50f4e1e9829a8dcb067415e46e3847a08fc06f41f5967a03040fa427384e62e3c13a46e1857a374a36fc2bd06f512862e48dfd057a16b4111436d88da12841b646dd9d861b0477046db8d6e1b6600283a48c1b368c6d28223020a1b122e4cdd30b9105fe0bf8dd31c2617266ee85c91bce183229ece1302fd134615e8dd31bcd0226044841088af12c425980f682d722940b5442780ae02fc22b40f1841a03842f480f08667091c26841ef866607ba17dc2fb084e14f21cdc0c105ca0e6a328c5dd0ca1178e5a185490bc51b5e455836318220e1236ac46d06d91b3e5a288eb0d9d1b4e45680088da3052c20d440988122d0a367ca810871096e32d864f04b62cd2366c5eb01e11b2e15e859501851b2650c80088d8f178407c46c58f461e9407c46c3828e08b235bcdf3056a37d235ac10501f11a9e4b780f8870f209c412854f12da03e2144c3870511168e28185a28b5323b413244838d6a1a9a061c6b50186120a0d2c0c30d6a0692237c6b5018616a21b6c36d08dd12561b68494852b0db414a40498186012213ec0c30d6a09f218ec0c30d6a0c722e2c0c30b890d5e06186b506ad066606181988233030c08c42bd8d6a0af223cc6b508f1002e35a800b1b8e376a087c6b7021d0a2635b82888d830db476946bf8d6a371229ac6b51b850d161b68ed483df0d140f78250888f2d242238bb3077105ee4128534800f1ad41b680c3000e11bc23e817a8b3b1adc086859c8b270a8c6ee44a5894a04142c946bd8d3613ca306cdff1b920dea2e8c4ef03a1013e59a8a130ba100ae027802b0c191aee31686ac8d7313bc1cf447d88fa3a9a35bcfb50c763eda1b6c6171d9d0ae66f6836c856b0ae415a80f689a3052426846b59b7236ec11dc23b167a1f4a204c40b172a1022359c04305d11abe3008f6a8d5b245448b80e0874310841d0465988421962094cb43068204a227cc1a309f111ae23581bc8c0b03dc02086048d572d0c1a085470815196602083aa8c13196448b86088d532a9447489170bd62562353c0c3071a2cdc111812109051a965998095084203a2351c30d033e0bac060858105b91a660618b351a12163c0cc441f968230a420f456589da0f9a0c4c65b0d31060606181890ac9030e66d8cdd0302030c59a46a18bda28544af469f930a2d0234ec54708860a445d984468d371f143e380e08313062408c85ab1a111a6644583848b2f244c2cb4697833e1a5627583e68d2706b406b448985f2213c24442818502307c217451d916a1472098cb3d05c62cf411c813081db2ccc08b80ec87232cf444283908d233aec1978ebc8a8305fc6fe8e1289433aec2508ebc846b0cd411a440782921072025c3ff0096101a0bfc54102fd06f62a081bc831715040c5448b8a82122a0aec54102b9001e2a0800682f715040bd468f89c22d1a2a1c53f0a860822346ca13015d1a2e59e823905ca1222088c543022103b6599803f01d9119e38284668d132cf439b80a48d0f2d1c22783e88cf7141c1524679931a2d2233ac995169119ce326888510f515a61bf8eee894f38041b683810ad1129625284a701ed11262248b468cdb10844c68b3e8cd72d1c275819f07dd1876452861f01c21c1440f45d99b461ecc6d243378bda22ac19b44fb9d7625dc75e42a1968e1cac15084fa8a8b129c2ec40ad815a18741e3452d8a5a22d459a453d8a8a044225dc9170bd6254a218cb45086230bc21c43438f7a2cf445284bb17f60d0a15bcb470a7a2e7c15b443f887e2f8c1e34667800a03e22e5cafd0f92172a2ecc4a50bb116fe59b879d0b7e0c7a330cb430252138432fc05f0815197631783ae854313ac59b429b85420a6c5a9465790fa22741de45419c420be470f40fd8a8203f432a8d9881fb03f46d846559b4636945d48d8e877712f41f242e7877630bc17345bb8b7613ec59e44538d821b1c07c422d845a114c0b8426f975609ba329cb3d114a1cec0c6434d8c8a0d344a941fd968a158c0fe4651922614aa290cb490396148229ec44f0a7901660d180588c972ccc210804506c90836330866501c10826106820916a519266be8355166e36b46d7820f1b1e067212dc25b167919062f6864081af08ac06b46478c9a21ea131c9c704c5191647a8b408c8702641384641916a04ca12ecb35142a09722decdf3056a37d2254ca0d1681122659e82ad170e0b62242c489090a37cc6fa8deb176e3772222c2e50472) (ReplayFast.packedGroup 6 0xad202cc37500b113162628efe8ccb1c5c25946578036005c111401d8042007411145f98cae2cf2142cb4302a613bc1424551968e0a645cf83e288c3118459f4531820e0e4a214c9190d1e14c219ccb3d09ee10a2174cb3709d6011421082e906d6015428b833509f10bde5a1855516860ce417b451991e614621fcc33f07f114de0bb83fe898b3c04018853686472cd42f386650645118e59f834109890c16026830488c30cd41ff406f88c6053c23085f9009601ba113cb3f0aa2105411343a389d60e8a049c6691426024a1c2c385182206321d7c2fd0cb60b6a08ec3af023a1ac23aac99516911d4e5a381a908ba0c5a2e1cb4709c2110c2984085811e0212078c0f10b86086a078c6ad133e03c22dbc3e30b6e1d465808b3c84e7025c13942d395360b4a3a7c6ef071a12ca372c19f0e762cf22ddc5bb07dd1ace6c78b371af60e3437241e996921f0c57181e88cc30dfc76e4211968a2a94218409b813602641084233941208ca240cf07021509c617c848104e1190e59983350676180c07b81dd0bbd0f765a183410cc10f56599842100760d92170c99516810a7614e829f05c20f541ee80f6885713ac00b80190d65014e17a8642806f00dc02940e9812a03a2203c38f0855027e283836b0b3d021e04f808687ef2d0c27182ab880e2d0a153c3f7054e0aac5a9474d808e0d9239acb3d0a020292335c4ff0b3d0bde5a1815305ed17f657e8b490b0a2bf42234411968e1604335415b8e6a25e40ad4401967e17f42004053967e014c2fe84108e9737446f684a6863b2d14552831c8823014c01b840085870b0c2084165966e1cac0b244518a9a2c0457e845083ab075459b4749966a34242c785c48b3b2d1c21d84ff07e11046086859d05122c040c7400d801a072c04884108447088c59b838c80732cdc17a8038844308845a34747930e2d023a2cb490b02148a1dacb3d05ca08ac1da47419666026417a864a837b33cc5998b351a12163c0de473f847608e4285473d8b7a04ba26ec4f909d6137239ac54f12f6056a21bc669086d1cbe455851a8cbf26145a0441d8cbe1072044c0df0dc6180c044470f91161c3a21bc8a7086d1cb645387d10535137e4c28b4086b7137c1e6835a85f715f417d47158026005422e87148c8f160412f4561832e132c102442b80b2037a09bc561085604da2edc1410f2d09be17c826e86af187c1ab439d873a0bb4373430f861e0fa214dc88b0c8d09be13785da84eb2d4c14d82f104e91ca650986ad0125154e0d68553045d1c9e488869a8e4b19a43de88a7045d1c4e0d88712891b220c24644bf847a12fa391c89b07791c867c182c28e3f205c40c8c128e3b08ec11c83ac8b43168407046e794e229cc3734695832e1a5238dc23d047e0e3a38cc2f911160392273c2f906c910a6441869b08510bee27382fa8e2f0d54377838c8da3229c0a243138b020304189416f835208f40b786d08e2b141c2d982990e2706a406f4313835a0c4c2224711910a1c3e32d8428856b20d433382b48e1314041d9443595d610d2379c98516810d7e1af8b468d332ccc679869883b3006400b801b03b109f67638344815302a459a40d5837a09f406a446b86ce3a4a06ac38108d5029e06a80a68db3110c29244a3966e0bd42fa42218886128a059c8150166207205cc0c1044102ce05980b88d7f08dc2d68266870f25ac1c346138dfe2ccc45282f90de6154e5fd83bc8697129c1a5856b0ddd00166e48ddd0a6a14cc002434b9c021b641a5400994162ba445b8008885f24642d340dd95fe2d2205cc42f01ba02e407c43a58aa6184a1a5ce01094e16b435f4003874a000c35b4185966a341c1a5410f821e0612381c15508a51bfe59e88850cb61bc2069c8a50f7a034a054ca15015116be4798a150b5d083645587370a02083432e46fd89f20fba229c0c108a51aa60f386a901f10bfe31f8eb2810b0924042411185fe0442069c6ff104a034a37dc25104c91be60f3853b0bca157a099c8a50e72179c09943e58a020f9237acbf3103d1b0e0cd86c285b32cf40cf8131170e0b62379c2f905d61bc20ddc05501ed063e0c781ba863b2d14385831c8de32cf43de86ed914a0eb236bc8eb08611b4e4cb86ac8d7f088c37740d3903e2fcc06946a397a60ee22e4c8850355114e175819308a5164e08c819c8a8b3b1c34e44a19dda11c2002c5c9094237f415e80050dd912562a6809904e9119e3de867287b319bc2fd850108cd0c765a28aeb11e610c20decdc9063a11ac2c981bc814f029c30f42e185360f64170426784ce368a245cf730a8a3dd2209c6f5082506be24581ae82bb05740d74179891605e20d3c15d02f1043e08781a6831f043c0c74345868a1252350c3451dcd1a761a28ee4826b04d435f40fd81fa1afa29acdaf0a690a061408b48860f0be418343b387662cf234bc6f1167918c636b8b3c84b70bf412d45e1848a1a8a2e5c69d1691161e34b8b4689eb19a42e544898892161c1f843f7803a0fda22fc45f167906462268190868708ec24442a986862cf208bc90f09e901de3e68a2f0e120aa2028c03f022e082c02880768bbb2cd450a85ed0d420cdc17681e684c31f3c31888a504c114ae2f0839c886b1c241ab43338bba14aa097cd1f1a3a0ccc09743578c6610d2044c09f011106f61ab81bc83af2bac45281d68b07)) (q (ReplayFast.packedGroup 6 0x96459b858f168e068c0cf8197167a363c39d88a5014a15440f98d090bda14142f68d7d024a366459e88a51c1214f412c8b3704761b8c030806308ca19a45098287075a04ec5a086330d62077c33e87e719e6046c00241f39b1e35f408c84b3033a05fc15e81a50cae15ac37f8256823706040ce40a5966e067c59e8197114a1cec6c78d7d0476161432986110a1e19a467984b3033a3424365817e80d70b2c6be806b1a120464259817f0ede0b1c39d81f31b1e067424182bd0b1e195c2b581a504ae1bfa035c35f014a0b2c12c8d7d024a2cdc11d8b47033e065c2638b9f09922cf47048d8f0b7614f44558d9900d6119c32681ab046200140ce818119e219f408d406b814a0b2c59b8b47032e067c59e82590992131c5cf85bb1b1e068c6be823b19e60604259819d02fe1b8c15e86570ad6095c5a085ed06be0cb445586d30c2e18cc509835f0c8217b40ff870d0a1a1a341a688e7104e0cc430681df00d5046e2f6832d14261aec38d406b80d6046a38dc5ed116a142405740a585962cdc052819f168d029659e82cb1afa2cdc11d80a5167a096459b823b0cb62d1c27e871b173e16dc32940a5966633cc2c78181096605fc061873b1a1202945a38b010e360ada165c2cb047e08f40f08b46859708e4165825904762cdc08c8d09167a06046798b4719e21e2c58084eb07dd1e363198a150d611e2e50985ed167a229c326842d0d121a1433e89df0d771aec358477d968e13ac2bd42cb84b235f459b84b302fe1dbc3be8d8f033a0af432b856b04ae0b2c68484830b1e06943c58789168d1e2e452865b08211a5e4528585176a1102208cb4709d610441f785850d2d0b2e3b78259168e1e245a38b370f160b2c2d3478b8f162c0427583ee8f17229411d84b90d1215e45a0478986de0dc4371477d84b22cdc5a384ff0eee2d1c1b88b4706de1b8a220c65b0d2d0a1e2b1828708811dde5a384eb07d11dd632d8a090ba510d621a857884b309645a18443168d09665a3844f063a2d0212bcdc9047208c46e88e091bba379c29e86db1bf9074612b825903a11dbe11c8b3c899b2cdc6f985ad04a613323b4cd990ddd1d9618e8b408ec315e45a043c387862d0a0bfc239046238240bf450f8232060468483fd8c9e33ca04ec449089e02721d0c8a50a1d019e1b883a0805700ac0ee806707f90fe600f802100362d0c2a383f885cf0b9c5a140cb86be032a3afccf10185166e45a86330b351d766f58e008eb72d2412283a6828b2cd445a81448e0302a45a045db8e56176a28fc2ef0a3d1ad62ec86b48dcf10844c68b3e884b2d1c283836b08490e761ce8b348a570a4c59f42cf966a136c373852a815302a4167820a8dd72cd450688ab0b5e0e942f68917122a18bc10681f901c1082e4c28461167d074e021820b03a511864ca89990a45103e2078985167d103e05482cf132a266429140ab815625721f0c0f902f618ac41042838506125205bc8a70c6602da108cb450e0208421d3cb490ac60a4a05dceff081e3c0204bcb3f009a025c01b80ba82a30f241d340c5967e02642a68460815326540548b451692113c5a340a9968e0f842248151168618e44ca8b4908b6117406280c916662cd445580a88ba326d404e40a9954a02a21f0c44f0ce90f0e1e18c0107c112f621184739852277a1d8c3b1166905460a884731692110c5a34473932a2d02164cb3702a617420a8c2c902a22cfa164c9851681054616482cf02a226545a041519692151c30b83b88257054423940e38256025407144578842011426141c183822d1a19fc44f097908a659a88ab0cd20e920a7cb430a8e115c19f8229029e03da19fcb43067e1baa3acc6f7078919ee1b5867a874f0cec1d343d798160f5a285c5810b0a2cf4334850a8eaf24541194621914a188216ccb3d0b020b621f2c0e1019e054c1f28a2f16851cbe5a3838f0a3d07c607e8135024a11ec6c781f11af50a665a3838f053112363de848c8d6b15bc35a82228e2f1c14452817b0d1d1a9659981150d491c5659b819709451a8e4c28b40877f0efc5a445998a5e079a25ec4eb097913b627682cc897b0dac2cc41559692055414843bf897a2b341df453b8a5e14ea168c1e704c9031e16880c68b3b2d04334865b132a2cd45998313169111be27581e108dd096e115825a8ab7138c2ce425b84b62d244ca8b4084b718e40cf85810982096c59944a1923224341bec4eb008a0df21dac9670ab5042e08584a11e0d07d659e83b5174a07d221ecb490d460c9a1fccb43087a031e5a180f7018e0fe21e2cb3709ee0f122d9c8a505750dd65a383750b6515ee5a384ff089e0fc20fcc5ed154a07e21ddc31900ba0812074cb3303ba03a407b407980f601e4067815307762d0a01ec3710079081e59b814f040e0752124c24704920e3a237c1970af5030e23780c3166d1c4607085e70a2904d609a8da301fa04946be8d7b174e3692309c613167908361068b348cd719ac5a3400d847e0032138c88304e11c3e38a8b4686b70dac1ad46f58c9a1cba368c70f16791a563688b348b931c4459e416f88b205ba233c5c91679109634a8b468223109408843d395460f4a225c8a708cd05c622c824702e10a4e5a4829308950efe5a48c2b077d0e161c28b3c810b0fb40424087817a021a04fc09f168d1a3e37a881c8c37186c59e42b59072) (ReplayFast.packedGroup 6 0x11ec332874f04b235ec452872b0c5206b402284eb0b3a33cc22c80490242163c38086e706ae0b6c59f80930e52245c250870500f2132c0ed412795fa1cb43988733043502ce5a381c51bba37ac70085bd024e37d42c0811908f619943a7846d04b235ec4528b35045206b43be84eb025e17b43fb87ff10022d143808049154a02042228cf3016607dc24486f4838b035c0e2430b823211ea12dc119030234242258cf2817302e4185831316922bf412d430b84b621b42968b4081730964395812508f635ec08c81811a1233cc22580af09ea2d22057cb010e5634240308b450c9a17b40cf88a5067e113c2d38317123212a41af80b9015d096e441872b0b3a160a0bfc9951681035e0d682e50b021c0406b416991061cac12d816909ea2bf46eb862902fd096e5a4825b086e01845a282350d3e2cfa12dcb351a12096c2f081191bae1acc18541c584b2096c0e2847a864f375c185417f82fe0c2e6e982b883eb121c6e48465087e07d4172830b02d22d1a185cb49168e160412d8d0702321c0423d869304b107d65a3822b05ca07d459a8d07023211ec12c85ed06160bf41938b4084b70c4c2f082591af604920b4c7bd11062bf424781690cca35ec12d83a082d31ef444181191a12229c0b487310e66086a247c88304b21cac2c1850f08f5121e6e482a8890703f409a812508f6363c6bd8d7d023206046848cf3057e027c5a444779bba0e043ae446d8626363c12c8d99166e0d2c2f08ddd1bd511960058dd70909118e16d8d7a88c3375c6f584a688b32cd4684858f009110fe6ee800b090e12141c08dc91ba90d0e1a18b36855f229415741f98e6e22ac0fc442f93da196c2394425887e2cda204cb43087616dc23b8408865f0cbc35c41e589d60792006c01300190de61288b55153a25721a7c72b0e76149459b41dd813215340a6c23d0bdd014e22685e2807f014c17a814d01ee077401f41238242048c1bc834e883f2cdc5a182f70072037a0d5cb490396148a0b0c19f0dca06aa0a1c14302c2117420d4081810201f4452870b0bb506ee59b833b09d606ea0cac19516910ef61de8bfb07590ec659a85e711560ec2055c0ab12a5107648686f88823153417081fe88171ba4258847d08d90f9604c805a818b031459f43db8cae176436d43d7967e108423143c5967e031437143a58e6e19ca1abcb350cc618b41d2434d966e0b8c1904327966a28340a2426396922d043158263083e18ec30b8985064e153459f434387ae0f6a198c1e703d62a942f284e4865b03f409a812508f6363c2058d7a85972ccc04c842105ca16c2163cb3d0cb6188a15ec38b0a490a6e3ea88ab05350ade4db85d0851f0214177428b8a0e137c3a981cb167d0a1e59b807500e22a642e383c4840318ec570829283932d0c1a084e10876107410081c90cb1063631c8701031909be4c38b4884ab2d1c1b582b6846b2d245808231074e113c5a34195889e0e9a0bec8ab15f62b9c55186c8818b1084062404f809e2d244ca8b4082af0a3c12a898d12322d1c59f8195046a145a027c0a71afa35ec3a18da50dde222c2d58157014e35f44458b3d047235ec33e8677168e0a2c16c804f02f9055e678818108f6012468382d9168d013e0ab804e807f00fc07742178bda22d43c641938326085a05cc8b50171029e0538b40843f180c07741e589f20f9a05cc5ed14261422053c9951692264c5a38665030233c43428677132e283433e80a7130a2cfc4ca8b49132626645a38a0d0cca060467886770cfa046468389dd0b0a087c59b81e5167a02e40ab86330bda1ac2053c9df050e22ac280826f0b0218440534287968e19940c08cf10232341c59e8581043e0a1c59b41c383860eea137c18119e2222c59b88ab141a19dc33e826f130a2cfc4ca8b49030233c408c8d07109e11842f0851d0b1109be30880a78c66029c35841e5969216143418677110a214442687110b2207942a689951691079615e8099169208c40f2826f168a1c141f242bd8a3a1c145a28357089e162a143cb47167a02e40cf830d068614742178b44843f19940c08cf10232341c092888b167a030410f82599b1e0e343b442578e96062a109c4a71bd60e6c6ee420f930a266459f854d03ff0c9c5ea8212813f2d1c2128bd5013d074e0e98b3683e715945a341a58a6213120bfcd09166a2ccc2c781a4827723cc55284ba814b116425f4063891e124423e8eb280371c141ab4005800a2cd43b786690a5a2d02002c0631a1204642598d7d02fe2cdc002820f057a1a645a381970036001459b80631a120464259817f0ede35f410782bd0d3222945a381970cb6096409d401b9b9208e41188dd11c1237746f3853d1bfa37cc093825303e635f400d8123014a1d7a0f9c25701020d3c061871519e104ee5a38789082100160318d09023212cc0bf876f1b1e35f40ce84830b1e06945a3865b057a15ac32b82570d2e221459b8259000a2d0c3c4813a83bf2d1457586d707c10016002831d168104ee5a3857509c616ec37840a5966e0bd435b803f099901ae50988ef0d5a254a031c005046208ec5a2851d168101865528640800b0b2c6be8b3700c233c40c084b302fe018c0308cf103021dbc11d82cb058e2ccc39d8e090a7a35f41aa8b3708ce08c4002819d1b1e065c5a340639a12120c0ce8d8f032e2d1a030c06b0596)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0459e80250046009c07f809b05222ccc06c8669166a1084073802b06c9036659e809b0c3603c438c8911097900ae5a18547088613841ee834100560362148cb3d0cb60c820d7c985168106165a08985167d055e0c281b7167a2fec57e8b011686068c59b811f035e06dc0d1811f004600940ab8302835f2ccc4458617052208ec3764185967e26145a0415788422cf44528157168505d61c686e10655055e59e8afd17f62c0459b809b0e321c7430b829080173c447c1832d1dba06dc70481a31af6049459b81b104b206141c68d8f064e33cc08d86e10572062c0058485035e0cac0318295004e008c59f830d1f4a3d8c5a28303004a047c5a08eed14122ccc5a185d506ce151c7048d7b024a2cdc12c8185071a363c679811b0dc20ae40c5826908863d4459e82c316662d0c2ea890d167a2cdc17f81c51d4e3a7415f84e105be055c45586690bda097c08281748587151477b849f06c212ac1618f7b1ed618040668f0916662d0c2ea8443167a2cdc77f8f01139a274c0a084e105be0cfc0c1432b871a382419582a885470a8c2a0433f819e1092196c98516810cae6e4825c864f06dc59e83271602068c59b830d16860cac1968b3d0cb608ec12988a4865b185c148432b9682261459f4327836e047c0d18b37058d0c8650485d2861b26545a043038cea2d02175c341075504be59e86690c61004e04c8572801f2d1c009800f033604ba16ecb3709c6081a164cb470a0e15420d3ce9b034d0afe7048b37071a35ec0de82a882d71cac0b540db9d3a0d4a06cc0db01b20eaa08fc11f166e1b92129c25316790a7e0b482591af909ce14f827283cb363c0f241db8a8a076c23e8eae857b037c1c583f68577067c17182dc853b206c3bf871e85370a74181428d8fa20caa0b4c1690dde14d432a811a84bb19242a0819d054607da12dc6ef08d2046212bcb4709fe1d4a129c88b0575090e3bb836909f1024e59b8a99012509060e58212842f2d242c0875a842b2cf439c86308427158c11884108127171c049420f870e05ea0ffc997168107e6504841c83ef377436f41f183e22d1a0fac8a5102907c627586fc83db2a94479895e83d313fc2b0411982321bbc29a86550b2507961858d990a6a09646be8592830305e43708d7d0719018623c806080d706040c2848508ee01aa024c30b0091076e764869c83a33b2435041c99d920d12031c63f00c5071631f8eb4836718f403141a78c7a3ad20cecdff0a7904d609a8dd4832704d46eb400b826a002a07ec0fd1ba9061607e8dd6830303f400540c381860dda0bfc0c306f505e60618dd282d306041aa4161830211ea08cc11906a905762048b4682af0dac0e441438366154a099c1e5168d04be15e8b46824f083c5a440fb891a2cf2078c6211679037635e8b3c81af1f1438b40cb8352050a05cc6d9168d02ce2208b3c815f19ec5a340a795ae0f02050c1ff1691024e59b88830eb101e651581e880c31214030406b83160572030c25702b9013e0308d7d024a03f459b8045009e069c0bc8e0b1c120bac0508061166e013c0d38e0905d6382c0bc804500f22d1c0cf84eb0946074413580a7166e38240cf84a304d613ac02281d100f20bac03584b30232342468380c105ba03ec33680ee80d72cdc704819f05d601e47058d7d024a03f46eb832708ee084c035809319e606140ce8d8f0d26103c5a040a7814e12cc08c8d091a0e030416e80fb01de10843518b3e814f2d2459b819f114a35f409280fd1bae0c9c23b821300d6035c59a8d8f0bda06740c28cf304ba2d02050cdc91baa1d2c25988a5023206046848d0719e6029c5a3819f0642128c2368b490fa202bc0508ddd1bd638041a58df31b32094c2298d8e815f0464684818119e61934580887b0e721cdc10d40a18bc22d240cf80c105d60e5c120824303c2161c2d3835f03da2d140fc81330435024e59a85ed1c16229412e8b4080f32d1c7048581169226545a0404f80c235f409280fd00162cdc232843f090a12cc6ea81191b92341c02780c1061a08ac0358215168d013e6be812501fa119425981191a120604679804f116a2cdc00584851baa0bd46e4843f008a2cf422f864d0f7a2c045a386f102c213ac39c8737059207445a1828d01422cfc0ca876480d7046468488b5030233cc68387bd00d62c0412d83a50e722d1c2c0821b169101ae1cd819f168d018603080fd026a049423d8d8f1af604640c08d0919e601ac030809300f20cb40f880dc80d7120c59e888b0e5622ac32683ad04be0afc5a485ed0c122d1c0cb877d168a2a943e687cf00d6187a049c0fd08f6060467981191a0e342409a8d8f015e024c5a48313168d02be07e847b0232342409a818119e6193c68380c11b1e04946bd82eb03e2064c5a481570cfe085c5a040938dea1cac14d87d701e101e607e847b030233cc08c8d071a1204d46c7812716920c4c5a34061801601842438dc903ea069c0bc8e0b00f2372424381f5034e382c5a3817902d2035c0bf8b4880f3377423080b9168d01866ea8485034e05e43a58e091c1601e47048e0b168e16040e28ddd1bd638046fa80b31a12341c453866908da0c4c092847b1af60604395819f19e601840578b450a36113c3fa80cb062d01e65a38b4915fa1f4417280791692342468380c1024e33cc0c0866508c61d1c59f40798232) (ReplayFast.packedGroup 6 0x22ac17681970be6015c1648249040223cc0f6821103cd017e5a080a5004e03742f98051132a2d2401a805f08b611740ed8985167d01965a080a5004e03742f98051132a2d2401a8b3500be116c22e81db130a2cfa02fcb41014a009c06e85f30a0e2c040288995169200d40cb80fb059a091c0e140579602113c1588563049203aa028cb41014a009c4c981c70bf626545a48035032e034c2ac826103ae1ef44528aeb166a1404070862b06a2194435480f909b602bc46c88eb013a0e141d68b010fca1f8c27680b905cd009e5a08755006a027c5a284ff006a02945a08a09121a058c334863917f619c43378b35015a113c07481730ac60d740fe831900ca1914132896906420144013890d168228245a2844f09fe07f4322826502e6158c0328b3506320d744c28b3f032e029c3c1876d155207bc20981e7020a07a407b805700be05c4120402792a617c401340e9968202940b1859d0cde243407487bd114a0ef43f3868f0f061c142fd87810465058e052890d1682282401a80a7035a265c4ca80e91692058c5a2844f09fe2d040ae81fd070a19143c287870449058e06981af0f7a22940d285ed15d2058a0d7c0a5168206b401a8b35168a24344ca8b49089e265c07483b30b02114c126824b08dd06b601a8afd16922d140cb8b010ef9058e455890d1682115450480d30f7a1e340d28adf02c615dc10141a58b3614bc3c181f8804f009c0f44165936626d40fa415d8b020912057c0590b0202bc229837305bd050e3a08b3e8283072c08f40fb806a2d1c0cb85070532021426f8b3e81d72c0457e84df0a55037657e8b491602050201ac0a5166e220c37b8287168200d412781650e56173421287630eda1d9c06e8b4711062d043de82a903be050c2c080a281bb2d2405687c90cde1442056cb490f920efa01acb47014a2cdc44186f7050e2a640538b4117f62bf457d8b011692093c395815d008e10943d087630eda1d9c07580fb038e264c070869b01ba0404130822f015a2d1c283805d077605b4397838f08b600d207dcb49168a1ef414640eb969228244c2890d05662cfc119855f168a1a6c06e81ef089e085c34740ad966a283432e40a5968e2d0405680fb013e0292056c995169102960568b4501f62d0422781a5132e0294074c5010ef21dec119406d967e10841b784eb008a0784301806d011e03aa052c0ad168a03ec05280fb015a2d1427f844f0b3e0dbc0cb84eb064e03a42c087bd0b922d0402281af084e037c30182a90c2601540e9898500d903a60568b4501f6065c3be406d808a2cfc21086a50396023c0748643073e01b420240fb815a2d145a08b370f7a06b405185850b0217dc07d87310af103ee59b858101f622920f9c2d307d106b659b81ad055106be59a8b41141a0cfc2f6414185220aaa056c345168226545a4809f015902be2c08702815b2cdc147834b00ee2d043de8995169202b42c285810bee15e2056cb37068a01dc5a08aeb084e137c59f84210dee220c1b58507132a2d2418b81f3015e0a2c22481af05de0a74047814114ea02b43998578828305041ef434b835a2cdc154428f966e2d044ca8b49166a2834194828f067d0d165a081c7141204ec2bc41a5923219aa00cc01903490ce64cb866913260ce219fcb350cd21a52197cb41168a061428c403980722d0a033c34100cd0cb62808362865713dc1de43298f7a229c2854327960215ea190c96912ce014425240a795f2029a088c4e902210af63de88a706010a3e14782bc857f15bc2ec82be85ff3a9c17f8302861b0ae45a14207966e1084103407f90fa1c8a010cdf5106a37ca00fc021003e1a4200cc07d00fe13ea00bc01700321a42181c54508d6036215ec2ab169226545a042ab855608c415e42bf8cce088a15ec2bf0bd20af415f8b470e4a028a15ecb45057a2d0216fcb47049a147a15fc2bf16660aac59a8b47084e0b0e59f823d03960f1215fc9851681082659f82090a86132c04a84150805029e4f580a6840f01141038341065d02de05b853a81c7038c5994083810601f41c942bd8f7a10d215cc04508420d0422b8bc10d710aae5a082ab06390a763de862b104e0a72155c2ab130a2d02155cb41132a2d1c59f80a3089e06a40d8852085231e140c2865b0f7a0a32147c65b030a1e143de828d968e08bc051426d8c920a8a131c40b1dc1096e6cc825a81a32bac28940b5816a0342122c245015213020e1c16d0386106a0edc085080d06160c28675168106160c28985168106be213828e830b06145a0865b0f0a22142f58779075a1f142bc4185967e2d1c5a28aa50f022d042c088f3035e0dbc1b889950c2e06120d7c5c316860c720c2c58102aa2d0c218863b09ad057659b876b0b9d055e76e854482830f0c194853680970d042a3804a823f2cfc210808f0055044e77f84171e01036674d80d881cf1b8432440d9838a076a051cb47089e0d6201ecb43068200f415e4039889a0aaa015cb3f0682151c1ff4027966a028c08a8112804b07840f84023966e037c27c80388017197c5a18303005613840058443036e2cf40d881a3166e0094011802701fe047c59f85d505be0d043558b330cb62294163870b051a094c12f871d15f22bec2db815d08a2187c1af863b16821e4c13686cf11e21e7c1318140805706dc0d18b37023e055c0d78303030a)) (q (ReplayFast.packedGroup 6 0x60606d826281c303842b4818082833a9c0a041c186d61dda0dcc6c3048106de76e86dc80933ddc0d640199b92012400c41618b02058459e41b583ca0c2c12d40f99efa03e20d7cf7d0e4106b67be821883573dec07c41a59ef61c820cccf571ecd064674e81c481f73e0c07d410d84fa04320c0c1c9021905ce14a810c829309f424b40e18392126206ec40b03a1012602480dc81931ef40a4409384560382028c0510c0901fe03f8b3c80eb01d4049404980920602030c18b00c205ca006c1b50b72032400641898b0a16040aec15d167906162c28581016505165a384eb09f202ba068c5e70289012602480d080bf017c6f3407996922b3403c410b8b82198408541558c56209c307414995d61c2c45283e0814314fc2ae80a081672cf445280b280a7014c7a74143967a187c019410b88ea042a088c3150221038617180a9072d000e0018006814b038430f87050d1d00666e48d7b02d2374459b80a5033215042d68dc904ba150411b82be802f005c00c41218c6e1d42028c4e106d60cf41e483a880870f3c021401f9b921b5400f80170d221adc090404380860142090c121000d002e00589851681032e39580ca82530fac1f685b880172d1c0058129063a2d02094c1431692113c5998129167e196c0a48b4102aa08ec11f823d03c222940b08253166e15440f8801107d6136423f84d682ab2cfc0a18b41166604a40a4815502c32c0445281611412196c31287cf0f9a277c4c985790a021b34340861a82c312e430887370af1057639582c682ab2d24227854d0c2e0ee20a4cb3f02862d24005858116822d2411c854d063a185c21e4143932a2d0209ccf5702b904a65a3800b02520c745a04129967e04a459e8b490b0208e42a68617087904a64ca8b4081bb03740a4826d0b2a029208bc139095e0b547b1405384d2189a005cb3f168615540aa8b490016054c0948b4680172d1c5998b3f022e08ec0aa8143166e1cac5a4800b0b022c04163400b96860d045a484e100a6110c290837100160fba0a1c155167e050c5a34155932a2d020a4c2a301b9045e59f8b33022e2d1c5a48b4308860a1459b81430e5605242c285810da105265a18b4908860a1459b888b06821384029865b01d22d24221874503560fb40db822082872d0c5a48443068213840298b3d0b021d140d583ed036e08820a0c5c1090200c41b68470822f26545a040dd9bba379c2a086bf04b903460b0829e818f267c5a4406d808a106202bc3cf0cb1012e1078538806b16342d04027968226140138b43168200d40688b46806b015c01a8b37004e2d0c5a381970a0e12da01ac02716862cfc02b8b37022e031c5a085af1682265402b8b35004e2d0c59f8b37022e2d1c0cb8b49006a0644042841e806b00d45a48b4100ae009c5a18b3f166a2cdc5a3819709c62824580832708520fc41978740806b031c5a08057168e2cdc59a8a09006a015c59b8b3502862d245a38057166e009c5a180dd0b021ef432d8390806b05045a480271686015c59b84e3032e2d0459f80350cb610bc2398617040e108c0254035804e2d0c59f8b490a8e2cd402b8b37032e0b74271806d0f7a2d040638035114901b60368456828307ac0c28142822f2464486845680db019c03681490251031e0138b43168a031c21d8b46818f2d044ca8b49022e19a45a28057166e009c5a180c7168e065c27181d9064e0af2063c057166e009c59f8b4516920fe45a185471682045c3348b4709fe065c27180b9064e031c04a83e901ba24642bf861708e6108c13c840d0412054c0ea4117968a009c5a1811708762d1a08bc117132a2d0208bc02716862cfc5a4854700ae2cdc5a384e3022e2d245a28057166e2d1c0cb80271686138c1938b3f16822cd43ba8740822f115c033834106de0fdc0a080de80af015c4ca8b4080af009c5a18b3f168e062402b84e100ce2d045a4844311061ef439288a7065207041b7811680af2d1c02b8507168206245a480271686110c59f88830f7a1c94453832906ea0a941b981178c2e265c4c981550655015e0c48b41004e2d0c59f8b490a8e2d1c221811700ae185c5a484470bfa160419c405796922d0c59f85470c2e2d241948b41114e1c943de890d141a2d0c221858b00ae0d7c18b4189966a2d240138b43168e110c59f818909c20d0421385e30395062601383d71685012608c8469009105e6257813904d23d82093cf55024d05ce753849308d606ca0b8c4b51ef1058e0dc84ac82bb06e47b641398c0212b2093c6011ed9044677c8f0a821b3bdc24d40fb9f4a04e207ccfa5021903ae7d28288812f2bf45a44033865a2cf2017c02f0066025a03fc7bd00fd03a62d98b3c81bb065c2ad404b80962cfa068c4430ce9004e0098b3e812701c404940cb83122cf2061c995024d02e62be8110816f0ef459e405380a62d0a057c5a5168d02b611e80ca814b017c061409f93262d0202fc16902f1015e1da80b680930124377405189de0baa01acaeb01a21662013cb471682009c02b80511326071c2fd8035132a2d240ae805e80cb08542bc405f932e1c2202bc051168202940138993038e17ec4ca8b49006a065c0538afb01ba17cc02b8065141a22ac02f8325073a027c22482b6813f2d0401a8027132a2d24028805f014a264c0e385fb01ba019450683250c5e2c044c28b3f058a) (ReplayFast.packedGroup 6 0x2cdc48682290c5e01e4059812100aa2d14552807511e61ce42ee40b3967a19a410a86890af101e659e8afd13361cd2021c043130a2d02021cb3f00722cd40778b3d004e17b4509866911562d040b38b450ac6113c021823b0f923044149825f13260832021c0ef167a009c01c8b351682059c5a28b3f00862bf411a4043967a19a410a86890af100e65a08039130a2cfa01cc0ef167a00e439b87390af100e602180790072048402c808505de02ca01cc079008601640778b3d018e0e1433880b500ea261401c40b5808601e402c81b9168901e60778b3d01c601e40908afd01ea185c2e5407981de2cf4013802b01c604ec02180c700f201d45a1844309c602d430b8212816b02d43e28578816b2cf41c28639121a2824479826512c62a9409d803d016e17e417c888706f203b456d85790e0e1e4c21c80b5029e041419840f582762d0c0e3857881c72d1430b821280eb071c2bc40438086261459f4043818e03bc59e8b370e56220c05b87c50f9200ac02186171326172c037c5fb04bd010e59e8b4300ea15e201ccb4309c6151c221842106d60d040c186ab008600e40e5806e818f03bc59e88a480af06440158367121a2a9450488f30606043436083610726152c06686af02f203ec04e80eb034a0a5c270836b0682015a007c00f050102ce02284eb08420dac0f883e3076e182a057c90d1412079c0f640ab8afe140c09b40a189fa0dac12140838ce20e2203ccb3d085e1724489872680ab13f4227819504921542024c1ab00920282015c6170055012e749826302223bcc06681a1095603ec041809c805703bc1548b370056012c02a867900f20c3459f405580aa26145a04055968200ac07782a9166e2cfc15c8b4300aa048412a831c80ab03bc59e804b00562cfc1548b3705722d0c0e387bd09e215e2025c0ef167a1ef40258b4915fa13c4055804b015e03bc59e804b16922d140158b4706d60aa459b82b900aa031c5a140af967e09bc5a040ab966a1a2410d404b81de2cf45a2802b05522cdc12a81210f7a22945a3836b09fa113c30a818d030a13ac34381a3008a184c0cd81cf0d462cfa015c02b130a2d0201ecafb038900ae07782a9166e01140158b43168e2cfc21084c306de00f433a8b40805700ac0778b3d1682071c09d8578807b2cfc2108b43023e151c01e402b81de2cf40158b35045218cc5a0402b8056108459f8985168100ae5a38b4501de2cf405780b315fa2d2422781210056246407180ab0e760c5c1af804b168102ae0578b4701de2cf437f82a9166e01143de861306ca0dbc055819b09f2180c26940ab81de0aa45a3826b0be9012e57d8af9114a1ef450489890a0223b43ab80ab0ee2012a071cb4101de2cf407187390e6e15e2071cb3f01de0aa459b86ff0e8102ce05989851681012e025868e8173042c5a040b381de02cc1548b370e822cfa057cb45015e03bc59e8669017201542968b4081731bcc59f40af966a2d1405c80550de62cfa02acb4701de2cf41548b3709d6011402a812115fa02bc0ec81a3017a038c2278b4881c72d1c1548b3709d62cf43de82a106121bfc30981e280ab10840778b3d05522cdc02288a50f7a02cc180842d0ca6015432540b9817226145a040b981de2cf41548b37075e2cfa050c0eb013b063c090810e80572d044c2802a80db078428b402b968e2d04077806d166a00ac09081e8805703bc59e81df00da2cd40158b3706d62cfc02283a307a2076c15c8b43038e02743e38158813b03bc59e8b3f00560dac0ef8b37008a0e8c275809d0e760edc1f3409d967e00ac0ef8b3706d601141d180ef167a01b459a88ab03b626545a480a101722be40be8a0d0cd20f4415c8b43038e02dc233809d0202056204ec2f901de2cf40138b3511562cdc1b5804507460f4428b833502ee0ae45a184eb084213e409982e90bae0d7c08280e301ea0b3c13f88eb086626bc04e40b981de2cf459f802b06d6077c59b806d166a01141d184eb025e1cec1db83e6814300ac1b58b3f008a0e8c1db855080db2cfc015836b03be2cdc28b8335008a0e8c0778421132a2d2405c842b010a016427c84d5014207ac090857f00da0bcc0dd80950c9602ca0f5c33516922cdc02c84d50142021417784f9079a0f2c05c804506d6137431a85030b460fd41fd81ea83bf03bc15441db96822cfc4ca8b4904262d12015c1db167e10840ef8b49013200aa0f5c2a705e606ea0edcb4103b62d0c0778b3d038e04ec2bc41df932a2d020edc1db168d01562eb805503bd076e5a28b3f03b6084c5a441e9967a04bc39b87390af1077e04a802c83b726545a041d98a2e0cd40a240a181422d220bdc0470d99059e59a86690dd5056650685ed154a23cc356895e81df2d044ca80ee8097012c0bd40f58d8a1e3c0b386c681df07645a3408f811e056407a80ee83b32d240ec844f08862d0c18e8b4083b32d045a485810415020e07581a50d4e17040418140835f03ac0d281af05aa3d8c2b641d58b26039a094cb490b020b943a282390251017e68481e51b1e1d2402f859509a1031e06383d8825304a415641d3834a06bc029856c83a315041ed80e68393222c32d86090c3e03a20dac6af0349014e0298f50832706d40c940e781ce0a8c0fb819c836f152c088837f036d071650583d28277282409d40d181a22cd20e1c3470af1))) (q (q (ReplayFast.packedGroup 6 0x10c3ba408381ca2cfc00d83af0a5a2d02021c1210086051200dc0e5167e2d0459b872b013603ac041823b047208c445280b711162ccc00882c301ae03fc59a801b0af1020e07480e5167e2d0406987751666108459b80830a9a032404d80ed0a4e0ffc1cc8365004e1f342bc40ed8c2e01fa069c12101ca2cfc2a6861700fd032659b80e5167e2d0459a80ed0ac6034c06440ed81862d1a075c0eb0c76039459f8b37013603a406b8011001503ae59a8669168214b2074cb4101862d1a071cb370686038c18f40d78e5608ec11c86e3114a02dc17c80d681cb26145a040e3819e09c206bc88b07a9035622780a481a71534090861700fd034628080f081972cd4506866901a2264c4cb8142819322945a38b410cd2165c2bc873f018618ec00d40a79c1235ec6848119166e0e340328dc901ce057434c4017814e005c2a540a18d4e12bc0e980a08127067c04940b19b9214cc05880e71be637d432b856b056900062bf80650a9208f40a582770536133c1168000810302044c28b408007372435a800281032d0c005861707ad01666bd8169166e046c02c83810a820e3426840599b920162024c4af009100ae0158b3680772a94040402384722cf445282c300762cfc04c8421047e08f40f080110476031c072825302c22cdc01181450639031e17c82f501d22cda062c54d07c902565a08eed018901de7a78127034a0252000cb4102c22ccc0008b43130a185c1eb4001819205845998b450b022cf40908b3700ee00040ff8993018e17ec27b805e81930584599800105ea031e118898501860a0c59f40a59ec22d145a18f4f05aa0292000cb4100020152062c149021a0dfc0ab40b59dba3bb40b940b38a6602c202ccd7b166e05a408d805880a72cfc0ee81cb00a6037a02dcb3f01321534161805a8163150470480ee80e301c428a86070e99027659b82f5028e17fa048c9851681021e02282f5167e004404c842103ba087a01bcb3f0a9a185c01b4053847e021c05e80910a9a015c01f40498332012404e805302e206b2052c4ab036a028202cc53303a100a60b181a50141005601483fe8023004400a805880030004005409d814a027204ac09501390286050809c811f02f40474069967a01a4094407383922cf200dc073003502be0658b3c8047008c0054097864e025a055c31b0155029e0db8b4081031794040402b9af600aa00ccd8f0b8a006204ec09d00d203aa024c069009100260348008809701a402540a580d203e2050c06901f5025603481aa811701a41d3407f80d210f203ec0690a4101ee034863480f301a426b407580d20ee2035c05b060901a64ca8b4080af015c201402980b600a2032c0010015018e17e86690c9e0b2c59e402785ca009a030cb37071a35ec09282591b1e00ac0738d0907fa046a02fc2e50621016659f81cb0189015e034801280ab26545a4404d847608e40744043801630b45a08617169226140624021833a1504010817e807b0bf433482d68053100c014804d0b69006e03d801a80731d2c030402785f20bd4013402b8232363c1c681d4804f186459b402180421cf2007c1690a6613446e4811b001e363a011cb43166e0bdc011400f81de009c59e40099e9e2d0c75382ff0a9603342b886dd1de61704093811701f606bc04e4001968201d45a38001130a3b72000c0ef167a009c00780390ab22cd41548b370012016413080430a020004015803d1686110c1a7818519e6019402a8f611afa04947048d0903ca01ac6c7819308ee062c1c0858f1bba017c2a0806301a60b847a88f111dda015a03ac985167d01960778b3d004e00ac0078039007a2d0c2a38559166a163c45287bd0e161a3c4158d0915d605541548d7d166e37746c78e0901aa099c04a82f502a61b8c13d405581de2cf400782a900720024015803d1686110c021873b166e13f40e0404381de2cf400780390f7a2294385868f0fce02da01ec8a50f7a1c2c347826103ae00f406980a7038e264c03a815b058a14042fd8333019223ac4d5815e80732d1c0778b3d05522cdc0048039168a13f4227873b038100e607782a9168a002459b80390242095201cc04301de2cf43de88a5168a0aa437f8009031a2cdc30980388087261459f4039889e01140e680a0801303bc007802b167a002439c87370af100260048b3d114a1ef405b83b310fa221c57d8043153e2fa4504890d01a61ef401c83330406055456f89b30df500e64cb8a09121a1ef402a857912c61c140b28264801328244868b3d114a1ef45fd866f0ce200e403f80b7110e00245548a9f00aa258c1328579136a26cc157405581a622943de854f16aa029456f88ed02aa0b42021c90d01a61ef40fc807d0116055406b8adf04a2157c2f585788073282448688a50f7a1404476826506921a3c3b9877104650026338866f17f6282448680d30f7a07e400481550c56209c56f861d04a216a2007cb47001e26145a0400f968203bc59e800f0f8a00e459a866900860484032404380722cd45068b3f01de2cf4015800f0f8a1f2411d8669004e06545a285790e720ec419185e701622a9419b80ae801f2d044c280ef167a00e459a88ab0cd213cc59b8043167e015422182e1001e048410a86890af22d02007c5250346003a02ac0ef167a00ac5a18b3f004e00e40218b41167a2cd4455866909e6) (ReplayFast.packedGroup 6 0x2c1898e090036109c749804f1dda00140328dc91e222cfc76e8011058600646bd812501fa00241c1836b0a0e01740078ddd001a00c42d6875d03160364001854b019a0684003861700162cfc2108065013215345a38001084e0b0c0088089005e1004113807503520bc4206857f061d00360058b3f003601940088b470002109c161801900120dac283805d001e377421080990a9a3b741898b3d0e563a4c027800d168e00040058313167a2cfc00d800906d6141c210872b08ba02b40d4870f07d204840c48017072a185c0094017884202640a8836501ee159c02f400d8c06072c1eb8057080201ac17c80170ace003200bcb3d114a02dc3e68f4f00360e0c0328dc91af6049407e8e09000a3a4c5a080811e2203dc35b81070eba062c06c800306c2005c16085bf013e187a00bcb3d1dda2d047888f010a960334052899300de00ca007c421013215345a3800106262cf4395842701020c6404282ef0e26037c09f81f302da033c10287a101c60f1c09e804709cd00260078b4100162d1c0008427167e0b0c1898b3d0e56020418e803302420624004800d004e19c43e685788013001400d8e931d4e15c40328dc900162d1c0008427003235ec09280fd06263824679816900721d2c0c581a71dba03640108f1116822cfc7768017019a068421080990a9a016c1b28691008203dc2628057001205bc0e5400f80162d1c0008427167e0b0c1898b3d0e56003c17c88a5001a02dc33887cd0ec1003e5a38001001601942138b3f058600dc24a400d96820204188831d024200ca003c44301a9000e0d981a7012900060058b4100062cf45a385810d16000406081fb021226145a38b3f00220032001c00f0006000433480070bda2cfc2108065013215344558b41141a2d1c0408633063a04742278087060e2cdc39586470c2e01d2007cb4700060044301809d0e56040c05f80bd168202a40008669167e108404c88ab003a010c090850b043a18941b2817b0af1001e0088b47168208f43018022800726145a040018002382407740019a12363c032800f004a2cdc6bd838d037a1a8c01a801b1d26001406d80651b92363c09a81e50e96062c0d380dd009e06cc0108f111dba060408880cd03422cfc04c80111af62cdc679858f168e020406b8eed0002001400d8e9303023bcc2c78b4100ca3c442e080b91dfe3c0405d8113139a04b44e981410006019404c854d168e006c17d8b41010202ac13a835b063a0fcc10940039bba000a000c007005a113c045821300023d3c093811700ee0b547b180a0800f3c4400d8e93000a036c0328dc91b1e04d40f2874b0316069c06e81810222033402781b3004206840148421168202046ee831d02d600ac1c68b4700363a4c04080651b92001c11b85ad0b7a122c00f816300ee0144753402b88e206fc77f8f0100620e4c4e9848b005600ec7b1804a806b2cf4077402d9ec20282014c081027201247b182d5005100ae5a3844f003610842a680810916058c03b84e10682014424e812a8003006c5a384e105f610840338001039500960078741167e26145a0402181c202d2007c00f01de2cdc5a0899300e500765a0899300e5003e007801c8033019459f80110031007600e8b4705b2196c5a08985168e006c5a08065167e021c2a6809908422e041be8023007d00760328b4716820dbc1b88985167e00662108052801f019408a8087130a2d02002cb41000a261459f4005801e34240108d7d0232006c5a38b3709d6001459a8b4100ca37240158d8f0b2600940078d09004235f40158d8f0b262cdc59a806500361d042a68119000a2d1c6e48273006a3824073801d0aae088c091833b003233c40ee808500d900966ee800b016202cc17a8045084207740628e09004a16b41a6802d0b020aec04781e0806b2d1c0078b3500422cdc16c8b410b02024a015cb41001626140108b37001e2cd45a380650842109c0088052804303bc59e800f0042029c0908d091c1201946e4802b1af604640408b4117f605d434c888b009a261459f831d00672d1c22780a304ae06c403e4021801e2cd45a08033168e00840cb84eb01de2cf45a0808102ba025c18e40338e82261459f4021801e342407781e502ea363c005874919e6027c039400f968e003c0328dc905fa19a43278b3d1c162ccc11c8581007a04c4030400f801e2d1c2c08b4101020c74227820a801f003c1188b41168e020418e85630185003e59e88ab1c122d1c032800b00662d045068dc91bba18cc0388b371af60e340078071166e2cf44558b41015e094c3e6807a801f33cc02c800f1b1e15040108d07084e17b408e8035018e142c0c3808d008500d64558b410c6628342f6811d0e561f3c3e68625130a2cfc04c809f0bbe00d436d407b93ba070a038c00b168218cc59e88ab141a01942f68229023a2614043403380162d0429680f3018202f405f8043167a2d0429685ed00ca04844c28993132e2cfc04385010066034404c8421166e08743e6862500e1010e5a38b410c2e261459f82c30a9a01ea012ce0b0152382200dc01b167a03ba00dc01b01022d0418e401b80ca039459f854d168e113c00d80430106048403f800b07d60fb404c814d0049020e00d80e5167e2d0404187751681020e3a082db0e02032a021c0e5167e006c5a38b41047e08f40f080830e82)) (q (ReplayFast.packedGroup 1 0x193c0318b3d16660b0c2c082e50132108403480790a520052001cb410a5a00060008b470016109c0028b41130a000a002cb3701220062001cb470002) (ReplayFast.packedGroup 0 0x168201545a0898500022cd45a38065167e153400182fd0cd2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008088000008080000000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008088000008080000000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008088000008080000000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 175, 183, 207, 211, 219, 234] 0x40008088000008080000000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
